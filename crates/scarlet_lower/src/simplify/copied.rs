//! A copy of a function's body, in the place of a call of it.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::back::Uses;
use super::tree::{Block, End, Line};
use super::{Cx, Each, R};
use crate::lower::Lowered;
use crate::program::InternalLinkError;
use crate::specialise::Key;
use crate::typed_ir::RTy;
use crate::{Atom, Callee, Cases, CoreBind, CoreExpr, JoinId, Level, Load, LocalId, Within};

/// What a body is copied with.
pub(super) struct Call<'c> {
    pub args: &'c [LocalId],
    /// What the closure that is called holds.
    pub captures: &'c [LocalId],
    /// The type of what it gives.
    pub ty: RTy,
    /// The functions that the call is also in ([`Within`]).
    pub within: &'c [Level<Arc<Key>>],
    /// The function that is called, when its frame still counts as one.
    pub counts: Option<Level<Arc<Key>>>,
    /// What the body calls as itself, when it may.
    pub itself: Option<Callee>,
}

/// What is known of the copy.
#[derive(Default)]
pub(super) struct Copied {
    /// How many ways through it give a value.
    pub ways: u32,
    /// How deep the body of each join nests.
    pub heights: Vec<(JoinId, u32)>,
    /// Those that a branch goes to.
    pub branched_to: Vec<JoinId>,
}

/// Copy `of`, whose result the caller returns, or that goes on with `to`.
pub(super) fn copy(
    cx: &mut Cx<'_>,
    uses: &mut Uses,
    of: &Lowered,
    call: Call<'_>,
    to: Option<JoinId>,
) -> R<(Block, Copied)> {
    // A call that nothing is behind gave its frame to what it called.
    let goes_on = to.is_some();
    let around = call.counts.iter().chain(call.within);
    let mut copy = Copy {
        cx,
        of: &of.within,
        around: around.filter(|_| goes_on).cloned().collect(),
        within: call.within,
        itself: call.itself,
        uses,
        captures: call.captures,
        ty: call.ty,
        to,
        vars: BTreeMap::new(),
        names: Each::new(),
        joins: BTreeMap::new(),
        copied: Copied::default(),
    };
    copy.instance(of.core.ret_ty, call.ty)?;
    for (param, arg) in of.core.params.iter().zip(call.args) {
        let ty = copy.cx.ty(*arg)?;
        copy.instance(param.ty, ty)?;
    }
    let mut lines = Vec::new();
    for (param, arg) in of.core.params.iter().zip(call.args) {
        let ty = copy.ty(param.ty)?;
        if copy.cx.stands_for(*arg, ty)? {
            copy.names.set(param.id, Some(*arg));
        } else {
            let bind = copy.bind(*param)?;
            copy.uses.gain(*arg, 1);
            let rhs = Atom::Local(*arg);
            lines.push(Line::Let { bind, rhs });
        }
    }
    let (block, _) = copy.block(&of.core.body, lines)?;
    Ok((block, copy.copied))
}

struct Copy<'c, 's> {
    cx: &'c mut Cx<'s>,
    of: &'c Within<Arc<Key>>,
    /// What each line of it is in here too.
    around: Vec<Level<Arc<Key>>>,
    /// What the call is.
    within: &'c [Level<Arc<Key>>],
    itself: Option<Callee>,
    uses: &'c mut Uses,
    captures: &'c [LocalId],
    ty: RTy,
    to: Option<JoinId>,
    /// What the type variables of the function are here.
    vars: BTreeMap<u32, RTy>,
    /// What each of its locals is here.
    names: Each<Option<LocalId>>,
    joins: BTreeMap<JoinId, JoinId>,
    copied: Copied,
}

impl Copy<'_, '_> {
    /// Note that a value of type `general` there is one of type `ty` here.
    fn instance(&mut self, general: RTy, ty: RTy) -> R<()> {
        let pool = self.cx.around.pool;
        let found = pool.instance(general, ty, &mut self.vars);
        Ok(found.map_err(InternalLinkError::from)?)
    }

    /// What a value of type `general` there is here, as far as a variable says.
    fn ty(&self, general: RTy) -> R<RTy> {
        let var = self.cx.around.pool.var(general);
        let var = var.map_err(InternalLinkError::from)?;
        let found = var.and_then(|v| self.vars.get(&v));
        Ok(found.copied().unwrap_or(general))
    }

    fn name(&self, l: LocalId) -> R<LocalId> {
        let name = self.names.get(l).copied().flatten();
        Ok(name.ok_or(InternalLinkError::UntypedLocal(l))?)
    }

    fn read(&mut self, l: LocalId) -> R<LocalId> {
        let name = self.name(l)?;
        self.uses.gain(name, 1);
        Ok(name)
    }

    fn reads(&mut self, all: &[LocalId]) -> R<Vec<LocalId>> {
        all.iter().map(|l| self.read(*l)).collect()
    }

    fn bind(&mut self, bind: CoreBind) -> R<CoreBind> {
        let ty = self.ty(bind.ty)?;
        let own = self.cx.fresh(ty)?;
        self.names.set(bind.id, Some(own.id));
        let was = self.of.get(&bind.id).into_iter().flatten();
        self.is_within(own.id, was.chain(&self.around).cloned().collect());
        Ok(own)
    }

    fn is_within(&mut self, l: LocalId, all: Vec<Level<Arc<Key>>>) {
        if !all.is_empty() {
            self.cx.within.insert(l, all);
        }
    }

    fn join(&self, j: JoinId) -> R<JoinId> {
        let to = self.joins.get(&j).copied();
        Ok(to.ok_or(InternalLinkError::UnboundJoin(j))?)
    }

    /// A copy of `e` behind `lines`, and how deep it nests.
    fn block(&mut self, mut e: &CoreExpr, mut lines: Vec<Line>) -> R<(Block, u32)> {
        let mut height = 0u32;
        let end = loop {
            match e {
                CoreExpr::Let { bind, rhs, body } => {
                    let line = self.line(*bind, rhs)?;
                    lines.push(line);
                    e = body;
                }
                CoreExpr::Join {
                    id,
                    params,
                    cont,
                    body,
                } => {
                    let own = self.cx.fresh_join()?;
                    self.joins.insert(*id, own);
                    let (body, inner) = self.block(body, Vec::new())?;
                    self.copied.heights.push((own, inner));
                    height = height.max(inner.saturating_add(1));
                    let params = params.iter().map(|p| self.bind(*p)).collect::<R<_>>()?;
                    lines.push(Line::Join {
                        id: own,
                        params,
                        body: Box::new(body),
                    });
                    e = cont;
                }
                CoreExpr::SetGlobal { .. } => {
                    return Err(InternalLinkError::ToplevelCopied.into());
                }
                CoreExpr::Drop { rc, .. } | CoreExpr::Open { rc, .. } => match *rc {},
                CoreExpr::Ret(value) => break self.gives(&Atom::Local(*value), &mut lines)?,
                CoreExpr::LetParts { .. } | CoreExpr::RetParts(_) => {
                    return Err(InternalLinkError::PartsTooSoon.into());
                }
                CoreExpr::TailCall { callee, args } => match self.to {
                    None => {
                        break self.tail_call(*callee, args)?;
                    }
                    Some(_) => {
                        let (callee, args) = (*callee, args.clone());
                        break self.gives(&Atom::Call { callee, args }, &mut lines)?;
                    }
                },
                CoreExpr::Jump { to, args } => {
                    let args = self.reads(args)?;
                    let to = self.join(*to)?;
                    break End::Jump { to, args };
                }
                CoreExpr::If { cond, then, els } => {
                    let cond = self.read(*cond)?;
                    let then = self.next_arm(then, &mut height)?;
                    let els = self.arm(els, &mut height)?;
                    break End::If { cond, then, els };
                }
                CoreExpr::Probe {
                    op,
                    args,
                    binds,
                    hit,
                    miss,
                } => {
                    let args = self.reads(args)?;
                    let binds = binds.iter().map(|b| b.map(|b| self.bind(b)).transpose());
                    let binds = binds.collect::<R<_>>()?;
                    break End::Probe {
                        op: *op,
                        args,
                        binds,
                        hit: self.next_arm(hit, &mut height)?,
                        miss: self.arm(miss, &mut height)?,
                    };
                }
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default,
                } => {
                    let scrut = self.read(*scrut)?;
                    let cases = self.cases(cases, &mut height)?;
                    let default = default.as_deref().map(|e| self.arm(e, &mut height));
                    break End::Switch {
                        scrut,
                        cases,
                        default: default.transpose()?,
                    };
                }
                CoreExpr::NoArm => break End::NoArm,
            }
        };
        Ok((Block { lines, end }, height))
    }

    fn tail_call(&mut self, callee: Callee, args: &[LocalId]) -> R<End> {
        let args = self.reads(args)?;
        let callee = match callee {
            Callee::Known(f) => Callee::Known(f),
            Callee::Local(l) => Callee::Local(self.read(l)?),
            Callee::Self_ => self.itself.ok_or(InternalLinkError::SelfCopied)?,
        };
        Ok(End::TailCall { callee, args })
    }

    fn line(&mut self, bind: CoreBind, rhs: &Atom) -> R<Line> {
        let rhs = match rhs {
            Atom::Load(Load::Capture(i)) => {
                let at = usize::try_from(i.0).ok();
                let of = at.and_then(|at| self.captures.get(at)).copied();
                let of = of.ok_or(InternalLinkError::NoCapture(*i))?;
                let ty = self.cx.ty(of)?;
                self.instance(bind.ty, ty)?;
                Atom::Local(of)
            }
            rhs => self.renamed(rhs)?,
        };
        let bind = self.bind(bind)?;
        self.uses.reads(&bind, &rhs);
        Ok(Line::Let { bind, rhs })
    }

    /// `atom` as it is here.
    fn renamed(&self, atom: &Atom) -> R<Atom> {
        let mut atom = atom.clone();
        let its_own = match &mut atom {
            Atom::Load(load) => *load == Load::SelfClosure,
            Atom::Call { callee, .. } if *callee == Callee::Self_ => match self.itself {
                Some(itself) => {
                    *callee = itself;
                    false
                }
                None => true,
            },
            Atom::Call { .. }
            | Atom::Local(_)
            | Atom::Const(_)
            | Atom::Nil
            | Atom::Bool(_)
            | Atom::Ctor { .. }
            | Atom::Update { .. }
            | Atom::PrimOp { .. }
            | Atom::Intrinsic { .. }
            | Atom::Closure { .. } => false,
        };
        if its_own {
            return Err(InternalLinkError::SelfCopied.into());
        }
        let mut named = Ok(());
        atom.rename(|l| match self.name(l) {
            Ok(name) => name,
            Err(why) => {
                named = Err(why);
                l
            }
        });
        named.map(|()| atom)
    }

    /// What ends a body that gives `atom`, behind `lines`.
    fn gives(&mut self, atom: &Atom, lines: &mut Vec<Line>) -> R<End> {
        let rhs = self.renamed(atom)?;
        let value = match rhs {
            Atom::Local(value) if self.cx.stands_for(value, self.ty)? => value,
            rhs => {
                let bind = self.cx.fresh(self.ty)?;
                self.is_within(bind.id, self.within.to_vec());
                self.uses.reads(&bind, &rhs);
                lines.push(Line::Let { bind, rhs });
                bind.id
            }
        };
        self.uses.gain(value, 1);
        self.copied.ways = self.copied.ways.saturating_add(1);
        Ok(match self.to {
            Some(to) => End::Jump {
                to,
                args: vec![value],
            },
            None => End::Ret(value),
        })
    }

    /// A copy of an arm that a branch runs on into.
    fn next_arm(&mut self, arm: &CoreExpr, height: &mut u32) -> R<Box<Block>> {
        let (block, inner) = self.block(arm, Vec::new())?;
        *height = inner.saturating_add(1).max(*height);
        Ok(Box::new(block))
    }

    /// A copy of an arm that a branch goes to.
    fn arm(&mut self, arm: &CoreExpr, height: &mut u32) -> R<Box<Block>> {
        let block = self.next_arm(arm, height)?;
        if let (End::Jump { to, .. }, []) = (&block.end, block.lines.as_slice()) {
            self.copied.branched_to.push(*to);
        }
        Ok(block)
    }

    fn cases(&mut self, cases: &Cases, height: &mut u32) -> R<Cases<Block>> {
        let mut failed = None;
        let mut arm = |e: &CoreExpr| match self.arm(e, height) {
            Ok(block) => *block,
            Err(why) => {
                failed = Some(why);
                Block::nothing()
            }
        };
        let cases = cases.map(&mut arm);
        match failed {
            Some(why) => Err(why),
            None => Ok(cases),
        }
    }
}
