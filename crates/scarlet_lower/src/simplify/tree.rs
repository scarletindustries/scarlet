//! A function's body as the simplifier walks it. A spine is a list here and not a chain
//! of boxes, so a walk takes nothing apart and puts nothing together, whichever way it
//! goes.

use std::convert::Infallible;

use super::{Each, R};
use crate::program::InternalLinkError;
use crate::{Atom, Callee, Cases, CoreBind, CoreExpr, GlobalSlot, JoinId, LocalId, ProbeOp};

/// The boxes of a chain that was taken apart, for the chain that is put together again.
#[derive(Default)]
pub(super) struct Boxes {
    // The boxes themselves are kept, to be filled again and not made again.
    #[allow(clippy::vec_box)]
    empty: Vec<Box<CoreExpr>>,
}

impl Boxes {
    fn open(&mut self, mut full: Box<CoreExpr>) -> CoreExpr {
        let e = std::mem::replace(&mut *full, CoreExpr::NoArm);
        self.empty.push(full);
        e
    }

    fn fill(&mut self, e: CoreExpr) -> Box<CoreExpr> {
        match self.empty.pop() {
            Some(mut empty) => {
                *empty = e;
                empty
            }
            None => Box::new(e),
        }
    }
}

/// How many jumps each join has, how many values it takes, and the boxes.
#[derive(Default)]
pub(super) struct Apart {
    pub(super) jumps: Each<u32>,
    takes: Each<Option<usize>>,
    pub(super) boxes: Boxes,
}

impl Apart {
    /// Note a jump to `to` with `n` values, which has to be as many as it takes.
    fn jump(&mut self, to: JoinId, n: usize) -> R<()> {
        match self.takes.get(to).copied().flatten() {
            Some(takes) if takes == n => {}
            Some(_) => return Err(InternalLinkError::JumpArgs(to).into()),
            None => return Err(InternalLinkError::UnboundJoin(to).into()),
        }
        self.jumps.gain(to, 1);
        Ok(())
    }
}

/// A spine: what is done in order, and what it ends in.
pub(super) struct Block {
    pub(super) lines: Vec<Line>,
    pub(super) end: End,
}

pub(super) enum Line {
    Let {
        bind: CoreBind,
        rhs: Atom,
    },
    SetGlobal {
        slot: GlobalSlot,
        value: LocalId,
    },
    /// It goes on with the lines behind it.
    Join {
        id: JoinId,
        params: Vec<CoreBind>,
        body: Box<Block>,
    },
}

pub(super) enum End {
    Ret(LocalId),
    TailCall {
        callee: Callee,
        args: Vec<LocalId>,
    },
    Jump {
        to: JoinId,
        args: Vec<LocalId>,
    },
    If {
        cond: LocalId,
        then: Box<Block>,
        els: Box<Block>,
    },
    Probe {
        op: ProbeOp,
        args: Vec<LocalId>,
        binds: Vec<Option<CoreBind>>,
        hit: Box<Block>,
        miss: Box<Block>,
    },
    Switch {
        scrut: LocalId,
        cases: Cases<Block>,
        default: Option<Box<Block>>,
    },
    NoArm,
}

impl Block {
    pub(super) fn of(mut e: CoreExpr, apart: &mut Apart) -> R<Block> {
        let mut lines = Vec::new();
        let end = loop {
            e = match e {
                CoreExpr::Let { bind, rhs, body } => {
                    lines.push(Line::Let { bind, rhs });
                    apart.boxes.open(body)
                }
                CoreExpr::SetGlobal { slot, value, body } => {
                    lines.push(Line::SetGlobal { slot, value });
                    apart.boxes.open(body)
                }
                CoreExpr::Join {
                    id,
                    params,
                    cont,
                    body,
                } => {
                    apart.takes.set(id, Some(params.len()));
                    let body = Block::boxed(body, apart)?;
                    lines.push(Line::Join { id, params, body });
                    apart.boxes.open(cont)
                }
                CoreExpr::Drop { local, .. } | CoreExpr::Open { cell: local, .. } => {
                    return Err(InternalLinkError::DropsGiven(local).into());
                }
                CoreExpr::Ret(value) => break End::Ret(value),
                CoreExpr::TailCall { callee, args } => break End::TailCall { callee, args },
                CoreExpr::Jump { to, args } => {
                    apart.jump(to, args.len())?;
                    break End::Jump { to, args };
                }
                CoreExpr::If { cond, then, els } => {
                    let then = Block::boxed(then, apart)?;
                    let els = Block::boxed(els, apart)?;
                    break End::If { cond, then, els };
                }
                CoreExpr::Probe {
                    op,
                    args,
                    binds,
                    hit,
                    miss,
                } => {
                    break End::Probe {
                        op,
                        args,
                        binds,
                        hit: Block::boxed(hit, apart)?,
                        miss: Block::boxed(miss, apart)?,
                    };
                }
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default,
                } => {
                    let cases = cases.try_map(|arm| Block::of(arm, apart))?;
                    let default = default.map(|e| Block::boxed(e, apart)).transpose()?;
                    break End::Switch {
                        scrut,
                        cases,
                        default,
                    };
                }
                CoreExpr::NoArm => break End::NoArm,
            };
        };
        Ok(Block { lines, end })
    }

    fn boxed(e: Box<CoreExpr>, apart: &mut Apart) -> R<Box<Block>> {
        Ok(Box::new(Block::of(apart.boxes.open(e), apart)?))
    }

    pub(super) fn expr(self, boxes: &mut Boxes) -> CoreExpr {
        let mut out = self.end.expr(boxes);
        for line in self.lines.into_iter().rev() {
            let body = boxes.fill(out);
            out = match line {
                Line::Let { bind, rhs } => CoreExpr::Let { bind, rhs, body },
                Line::SetGlobal { slot, value } => CoreExpr::SetGlobal { slot, value, body },
                Line::Join {
                    id,
                    params,
                    body: inner,
                } => CoreExpr::Join {
                    id,
                    params,
                    cont: body,
                    body: inner.boxed_expr(boxes),
                },
            };
        }
        out
    }

    fn boxed_expr(self, boxes: &mut Boxes) -> Box<CoreExpr> {
        let e = self.expr(boxes);
        boxes.fill(e)
    }

    /// Nothing, in the place of a block that was taken.
    pub(super) fn nothing() -> Block {
        Block {
            lines: Vec::new(),
            end: End::NoArm,
        }
    }

    pub(super) fn take(&mut self) -> Block {
        std::mem::replace(self, Block::nothing())
    }
}

impl End {
    fn expr(self, boxes: &mut Boxes) -> CoreExpr {
        match self {
            End::Ret(value) => CoreExpr::Ret(value),
            End::TailCall { callee, args } => CoreExpr::TailCall { callee, args },
            End::Jump { to, args } => CoreExpr::Jump { to, args },
            End::If { cond, then, els } => CoreExpr::If {
                cond,
                then: then.boxed_expr(boxes),
                els: els.boxed_expr(boxes),
            },
            End::Probe {
                op,
                args,
                binds,
                hit,
                miss,
            } => CoreExpr::Probe {
                op,
                args,
                binds,
                hit: hit.boxed_expr(boxes),
                miss: miss.boxed_expr(boxes),
            },
            End::Switch {
                scrut,
                cases,
                default,
            } => {
                let Ok(cases) = cases.try_map(|arm| Ok::<_, Infallible>(arm.expr(boxes)));
                CoreExpr::Switch {
                    scrut,
                    cases,
                    default: default.map(|e| e.boxed_expr(boxes)),
                }
            }
            End::NoArm => CoreExpr::NoArm,
        }
    }
}
