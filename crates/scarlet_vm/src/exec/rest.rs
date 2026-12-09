//! Everything a run holds but its registers, and what reaches none of those:
//! the built-ins, and the work of every instruction that is more than a few
//! lines.
//!
//! The interpreter's loop reaches it through one reference ([`Rest`]).

use std::borrow::Cow;
use std::ops::Range;

use num_bigint::{BigInt, Sign};
use num_traits::ToPrimitive;
use scarlet_ir::core_ir::{ConstId, FuncIdx, HttpTypes, IoErrors, JsonTypes};
use scarlet_ir::intrinsic::Intrinsic;
use scarlet_ir::tivec::Idx;
use smallvec::SmallVec;

use crate::Stop;
use crate::array::{self, End, Root, Seq, Stored, flat};
use crate::bigint::{self, Int};
use crate::binary::{self, Bits, Opened, Uint};
use crate::code::{
    Arg, BitsOp, Built, Checked, CtorOf, Dead, Elements, Entry, Lists, Pc, PlaceList, Reg, Start,
};
use crate::concat::concat;
use crate::digits::{Base, Digits};
use crate::float;
use crate::frame::{WINDOW, Window};
use crate::frozen::Lit;
use crate::heap::{Cell, DeadCell, Fault, Heap, Kind, Shape};
use crate::host::{Host, IoError};
use crate::http;
use crate::int;
use crate::join::{join, put_behind};
use crate::json;
use crate::map;
use crate::ops::{Arith, Compare, NumOp};
use crate::replace::replace;
use crate::show;
use crate::stop::{BadProgram, Broken, Missing, fault};
use crate::text::{self, Cuts, Sole, Text};
use crate::value::{Value, View};

mod net;

// The fields keep this order, with the heap last, so that a change to the
// heap's size cannot move the others. An offset past what a load can hold takes
// an instruction more at each use.
#[repr(C)]
pub(super) struct Rest<'c, 'h> {
    pub(super) code: &'c Checked,
    /// The code's, which a switch finds here with one load fewer.
    pub(super) tables: &'c [Pc],
    /// And the code's, for a call of a value.
    pub(super) starts: &'c [Start],
    pub(super) host: &'h mut dyn Host,
    pub(super) globals: Vec<Value>,
    /// `os.env` as a map, made the first time it is asked for. The
    /// environment cannot change while the program runs, so every call after
    /// shares this one.
    pub(super) env: Option<Cell>,
    /// How many times each block of a counted load has run, by the number
    /// its `Count` instruction holds. It is empty for an ordinary load,
    /// which has no such instruction.
    pub(super) ran: Vec<u64>,
    pub(super) heap: Heap,
}

/// The most pieces of a string that are put on the stack before there is an array of them.
const FEW_PIECES: usize = 8;

/// The most elements that one call of `array__push_copies` adds. `array.sca` calls it
/// again for the rest.
const COPIES: usize = 1024;

/// The values in the registers an instruction names, which it only looks at.
#[derive(Clone, Copy)]
struct Operands<'a> {
    frame: &'a [Value; WINDOW],
    regs: &'a [Reg],
}

impl Operands<'_> {
    fn get(self, k: usize) -> Value {
        let reg = self.regs.get(k).map(|r| usize::from(r.0));
        let v = reg.and_then(|r| self.frame.get(r));
        v.copied().unwrap_or(Value::NIL)
    }

    fn iter(self) -> impl Iterator<Item = Value> {
        (0..self.regs.len()).map(move |k| self.get(k))
    }
}

impl<'c> Rest<'c, '_> {
    // The loop asks for these where it uses them. Kept through it they would take a machine
    // register from what each instruction uses.
    #[inline(always)]
    pub(super) fn lists(&self) -> &'c Lists<Reg> {
        &self.code.lists
    }

    /// What built-in `i` gives for the values in `regs`, which it only reads.
    /// The loader checked how many there are (`code::built`). The result
    /// holds its own reference.
    // Those that loops call are functions of their own, so that what the others need of the stack is
    // not asked for by them. This only finds their values and jumps.
    #[inline(never)]
    pub(super) fn builtin(
        &mut self,
        i: Intrinsic,
        frame: &[Value; WINDOW],
        regs: &[Reg],
    ) -> Result<Value, Stop> {
        let args = Operands { frame, regs };
        match i {
            Intrinsic::StringSplit => self.string_split(args.get(0), args.get(1)),
            Intrinsic::StringLength => self.string_length(args.get(0)),
            Intrinsic::StringContains => self.string_contains(args.get(0), args.get(1)),
            Intrinsic::StringTrim => self.string_trim(args.get(0)),
            Intrinsic::StringReplace => self.string_replace(args.get(0), args.get(1), args.get(2)),
            Intrinsic::ArrayLength => self.array_length(args.get(0)),
            Intrinsic::IntFromString => self.int_from_string(args.get(0)),
            Intrinsic::IntToString => self.int_to_string(args.get(0)),
            Intrinsic::IntBitwiseAnd => self.int_and(args.get(0), args.get(1)),
            Intrinsic::IntBitwiseOr => self.int_or(args.get(0), args.get(1)),
            Intrinsic::IntBitwiseXor => self.int_xor(args.get(0), args.get(1)),
            Intrinsic::IntBitwiseNot => self.int_not(args.get(0)),
            Intrinsic::FloatFloor => self.whole(args.get(0), f64::floor),
            Intrinsic::FloatCeil => self.whole(args.get(0), f64::ceil),
            Intrinsic::FloatRound => self.whole(args.get(0), f64::round),
            Intrinsic::FloatTruncate => self.whole(args.get(0), f64::trunc),
            Intrinsic::BinaryFromString => self.binary_of(args.get(0)),
            Intrinsic::BinaryToString => self.binary_to_string(args.get(0)),
            Intrinsic::BinaryBitSize => self.bit_size(args.get(0)),
            Intrinsic::BinaryByteSize => self.byte_size(args.get(0)),
            Intrinsic::BinarySliceBits => {
                self.binary_slice_bits(args.get(0), args.get(1), args.get(2))
            }
            Intrinsic::MapHas => self.map_has(args.get(0), args.get(1)),
            Intrinsic::MapSize => self.map_size(args.get(0)),
            other => self.other_builtin(other, frame, regs),
        }
    }

    // Adjacent delimiters give empty pieces, and an empty `on` gives
    // one piece per Unicode scalar value (`string.sca`).
    #[inline(never)]
    fn string_split(&mut self, v: Value, on: Value) -> Result<Value, Stop> {
        let mut cuts = Cuts::new();
        match (text::of(&self.heap, v), text::of(&self.heap, on)) {
            (Some(s), Some(on)) => s.split(on, &mut cuts).map_err(fault)?,
            (s, _) => return Err(not_a_string(if s.is_none() { v } else { on })),
        }
        self.pieces(v, &cuts)
    }

    #[inline(never)]
    fn string_length(&mut self, v: Value) -> Result<Value, Stop> {
        match text::of(&self.heap, v).map(Text::scalars) {
            Some(n) => bigint::int(&mut self.heap, n).map_err(fault),
            None => Err(not_a_string(v)),
        }
    }

    #[inline(never)]
    fn string_contains(&mut self, v: Value, part: Value) -> Result<Value, Stop> {
        match (text::of(&self.heap, v), text::of(&self.heap, part)) {
            (Some(s), Some(part)) => Ok(Value::bool(s.contains(part))),
            (s, _) => Err(not_a_string(if s.is_none() { v } else { part })),
        }
    }

    #[inline(never)]
    fn string_trim(&mut self, v: Value) -> Result<Value, Stop> {
        match text::of(&self.heap, v).map(Text::trimmed) {
            Some(Ok(kept)) => text::piece(&mut self.heap, v, kept).map_err(fault),
            Some(Err(_)) => Err(Stop::broken(Broken::NotUtf8)),
            None => Err(not_a_string(v)),
        }
    }

    #[inline(never)]
    fn string_replace(&mut self, v: Value, pattern: Value, new: Value) -> Result<Value, Stop> {
        replace(&mut self.heap, v, pattern, new)
    }

    #[inline(never)]
    fn array_length(&mut self, v: Value) -> Result<Value, Stop> {
        match array::seq(&self.heap, v) {
            Some(seq) => {
                let n = seq.len(&self.heap);
                bigint::int(&mut self.heap, n).map_err(fault)
            }
            None => Err(not_an_array(v).into()),
        }
    }

    #[inline(never)]
    fn int_from_string(&mut self, v: Value) -> Result<Value, Stop> {
        match int::parse(&mut self.heap, v)? {
            Some(n) => match self.ok(n) {
                Ok(ok) => Ok(ok),
                Err(stop) => Err(self.give_back([n], stop)),
            },
            None => self.err_nil(),
        }
    }

    #[inline(never)]
    fn int_to_string(&mut self, v: Value) -> Result<Value, Stop> {
        Ok(Value::cell(int::string(&mut self.heap, v)?))
    }

    // These treat an Int as an endless row of two's-complement bits
    // (`int.sca`). Two small Ints give a small answer, since these never widen.
    #[inline(never)]
    fn int_and(&mut self, a: Value, b: Value) -> Result<Value, Stop> {
        match (a.small_int(), b.small_int()) {
            (Some(a), Some(b)) => bigint::int(&mut self.heap, a & b).map_err(fault),
            (Some(_) | None, Some(_) | None) => self.big_bits(a, b, |a, b| a & b),
        }
    }

    #[inline(never)]
    fn int_or(&mut self, a: Value, b: Value) -> Result<Value, Stop> {
        match (a.small_int(), b.small_int()) {
            (Some(a), Some(b)) => bigint::int(&mut self.heap, a | b).map_err(fault),
            (Some(_) | None, Some(_) | None) => self.big_bits(a, b, |a, b| a | b),
        }
    }

    #[inline(never)]
    fn int_xor(&mut self, a: Value, b: Value) -> Result<Value, Stop> {
        match (a.small_int(), b.small_int()) {
            (Some(a), Some(b)) => bigint::int(&mut self.heap, a ^ b).map_err(fault),
            (Some(_) | None, Some(_) | None) => self.big_bits(a, b, |a, b| a ^ b),
        }
    }

    #[cold]
    #[inline(never)]
    fn big_bits(
        &mut self,
        a: Value,
        b: Value,
        op: fn(BigInt, BigInt) -> BigInt,
    ) -> Result<Value, Stop> {
        let n = op(self.int_of(a)?.big(), self.int_of(b)?.big());
        bigint::value(&mut self.heap, n).map_err(fault)
    }

    #[inline(never)]
    fn int_not(&mut self, v: Value) -> Result<Value, Stop> {
        match self.int_of(v)? {
            Int::Small(n) => bigint::int(&mut self.heap, !n).map_err(fault),
            Int::Big(n) => bigint::value(&mut self.heap, !n).map_err(fault),
        }
    }

    /// The Float `v` as a whole number, as `round` has it.
    #[inline(never)]
    fn whole(&mut self, v: Value, round: fn(f64) -> f64) -> Result<Value, Stop> {
        let whole = round(float::read(v)?);
        float::to_int(&mut self.heap, whole).map_err(fault)
    }

    #[inline(never)]
    fn binary_to_string(&mut self, v: Value) -> Result<Value, Stop> {
        match binary::to_string(&mut self.heap, v)? {
            Some(text) => self.ok(Value::cell(text)),
            None => self.err_nil(),
        }
    }

    #[inline(never)]
    fn bit_size(&mut self, v: Value) -> Result<Value, Stop> {
        let n = self.binary(v)?.len;
        bigint::int(&mut self.heap, n).map_err(fault)
    }

    #[inline(never)]
    fn byte_size(&mut self, v: Value) -> Result<Value, Stop> {
        let n = self.binary(v)?.len.div_ceil(8);
        bigint::int(&mut self.heap, n).map_err(fault)
    }

    // A negative bound, or one past the end, is `Err(Nil)`, never a
    // short read (`binary.sca`).
    #[inline(never)]
    fn binary_slice_bits(&mut self, v: Value, at: Value, take: Value) -> Result<Value, Stop> {
        let Some(b) = binary::bits(&self.heap, v) else {
            return Err(not_binary(v));
        };
        let window = match (at.small_int(), take.small_int()) {
            (Some(at), Some(take)) => {
                let window = u64::try_from(at).ok().zip(u64::try_from(take).ok());
                window.filter(|(at, take)| at.checked_add(*take).is_some_and(|end| end <= b.len))
            }
            // A big Int is past any end.
            (Some(_) | None, Some(_) | None) => {
                self.int_of(at)?;
                self.int_of(take)?;
                None
            }
        };
        match window {
            Some((at, take)) => {
                let cut = binary::slice(&mut self.heap, b, at, take).map_err(fault)?;
                self.ok(Value::cell(cut))
            }
            None => self.err_nil(),
        }
    }

    #[inline(never)]
    fn map_has(&mut self, v: Value, key: Value) -> Result<Value, Stop> {
        let m = self.map(v)?;
        Ok(Value::bool(map::get(&self.heap, m, key).is_some()))
    }

    #[inline(never)]
    fn map_size(&mut self, v: Value) -> Result<Value, Stop> {
        Ok(map::size(&self.heap, self.map(v)?))
    }

    /// [`Self::builtin`] for all the others.
    #[inline(never)]
    fn other_builtin(
        &mut self,
        i: Intrinsic,
        frame: &[Value; WINDOW],
        regs: &[Reg],
    ) -> Result<Value, Stop> {
        let args = Operands { frame, regs };
        let v = args.get(0);
        match i {
            // Read the count before making this call's own answer, so asking
            // does not change what it says.
            Intrinsic::InternalCellsMade => {
                let n = self.heap.made();
                bigint::int(&mut self.heap, n).map_err(fault)
            }
            Intrinsic::InternalStringsAppendedInPlace => {
                let n = self.heap.grown();
                bigint::int(&mut self.heap, n).map_err(fault)
            }
            // The ASCII built-ins read whole bytes only, as the old VM's did.
            // A last byte that is not whole is left out. The search starts at
            // `from`, clamped to the binary. An empty needle is found there.
            Intrinsic::BinaryIndexOf => {
                let hay = self.opened(v)?.whole().bytes();
                let needle = self.opened(args.get(1))?.whole().bytes();
                let from = match self.int_of(args.get(2))? {
                    Int::Small(n) => usize::try_from(n).unwrap_or(0).min(hay.len()),
                    Int::Big(n) if n.sign() == num_bigint::Sign::Minus => 0,
                    Int::Big(_) => hay.len(),
                };
                let found = if needle.is_empty() {
                    Some(from)
                } else {
                    let found = hay.get(from..).and_then(|rest| text::find(rest, &needle));
                    found.map(|at| from.saturating_add(at))
                };
                match found {
                    Some(at) => {
                        let at = bigint::int(&mut self.heap, at).map_err(fault)?;
                        self.some(at)
                    }
                    None => Ok(self.code.abi.none),
                }
            }
            // This takes digits only, with no sign. Empty input or any other
            // byte gives `None`. An Int has no bounds, so no number is too
            // large.
            Intrinsic::BinaryParseInt => {
                let digits = self.opened(v)?.whole().bytes();
                let base = self.radix(args.get(1))?;
                match int::of_digits(&digits, base) {
                    Some(n) => {
                        let n = n.value(&mut self.heap).map_err(fault)?;
                        self.some(n)
                    }
                    None => Ok(self.code.abi.none),
                }
            }
            Intrinsic::BinaryEqIgnoreAsciiCase => {
                let a = self.opened(v)?.whole().bytes();
                let b = self.opened(args.get(1))?.whole().bytes();
                Ok(Value::bool(a.eq_ignore_ascii_case(&b)))
            }
            Intrinsic::BinaryToAsciiLower => {
                Ok(Value::cell(binary::to_ascii_lower(&mut self.heap, v)?))
            }
            // This writes lowercase hex, with a `-` before a negative
            // number's digits.
            Intrinsic::BinaryFromIntAscii => {
                let base = self.radix(args.get(1))?;
                Ok(Value::cell(int::binary(&mut self.heap, v, base)?))
            }
            Intrinsic::StringInspect => {
                let text = self.show(v)?;
                Ok(Value::cell(self.heap.string(&text).map_err(fault)?))
            }
            Intrinsic::StringJoin => self.join(v, Some(args.get(1))),
            Intrinsic::StringConcat => self.join(v, None),
            Intrinsic::BinaryConcat => match self.stored_array(v)? {
                Stored::Empty => Ok(self.code.empty.binary),
                parts @ (Stored::Flat(_) | Stored::Tree(_)) => {
                    binary::concat(&mut self.heap, parts)
                }
            },
            Intrinsic::StringToGraphemes => {
                let mut cuts = Cuts::new();
                text::graphemes(self.utf8(v)?, &mut cuts).map_err(fault)?;
                self.pieces(v, &cuts)
            }
            // A negative count shifts the other way.
            Intrinsic::IntBitwiseShiftLeft | Intrinsic::IntBitwiseShiftRight => {
                let x = self.int_of(v)?.big();
                let count = self.int_of(args.get(1))?.big();
                let left = (i == Intrinsic::IntBitwiseShiftLeft) != (count.sign() == Sign::Minus);
                let n = shift(x, left, &count.magnitude().clone().into())?;
                bigint::value(&mut self.heap, n).map_err(fault)
            }
            Intrinsic::ArrayPushCopies => self.push_copies(frame, regs),
            // A wait too long for a `u64` of milliseconds is still one nobody
            // outlives, so it waits that long instead.
            Intrinsic::ProcessSleep => {
                let ms = match self.int_of(v)? {
                    Int::Small(n) => u64::try_from(n).unwrap_or(0),
                    Int::Big(n) if n.sign() == Sign::Minus => 0,
                    Int::Big(_) => u64::MAX,
                };
                if ms > 0 {
                    self.host.sleep_ms(ms);
                }
                Ok(Value::NIL)
            }
            Intrinsic::TimeMonotonic => {
                let ms = self.host.monotonic_ms();
                bigint::int(&mut self.heap, ms).map_err(fault)
            }
            Intrinsic::TimeEpochMs => {
                let ms = self.host.epoch_ms();
                bigint::int(&mut self.heap, ms).map_err(fault)
            }
            // We never give zeros or anything else in place of bytes the host
            // did not give.
            Intrinsic::CryptoRandomBytes => {
                let n = match self.int_of(v)? {
                    Int::Small(n) => usize::try_from(n).ok(),
                    Int::Big(_) => None,
                };
                let Some(n) = n else {
                    return self.err_nil();
                };
                if n > binary::MAX_BYTES {
                    return Err(Stop::HeapFull);
                }
                let mut bytes = vec![0u8; n];
                if self.host.random_bytes(&mut bytes).is_err() {
                    return self.err_nil();
                }
                let cell = binary::from_bytes(&mut self.heap, &bytes).map_err(fault)?;
                self.ok(Value::cell(cell))
            }
            // The digests and the tag are over bytes. A binary that is not
            // whole bytes has none, instead of the digest of some bytes near
            // it, which another binary would share.
            Intrinsic::CryptoSha1 | Intrinsic::CryptoSha256 | Intrinsic::CryptoSha512 => {
                let Some(m) = self.whole_bytes(v)? else {
                    return self.err_nil();
                };
                let alg = match i {
                    Intrinsic::CryptoSha1 => &aws_lc_rs::digest::SHA1_FOR_LEGACY_USE_ONLY,
                    Intrinsic::CryptoSha256 => &aws_lc_rs::digest::SHA256,
                    _ => &aws_lc_rs::digest::SHA512,
                };
                let digest = aws_lc_rs::digest::digest(alg, &m);
                self.ok_bytes(digest.as_ref())
            }
            Intrinsic::CryptoHmacSha256 => {
                let (Some(key), Some(msg)) = (self.whole_bytes(v)?, self.whole_bytes(args.get(1))?)
                else {
                    return self.err_nil();
                };
                let key = aws_lc_rs::hmac::Key::new(aws_lc_rs::hmac::HMAC_SHA256, &key);
                let tag = aws_lc_rs::hmac::sign(&key, &msg);
                self.ok_bytes(tag.as_ref())
            }
            // This checks for the same bits, in time that depends on the
            // lengths alone. The last byte of each is padded with zeros the
            // same way, so equal lengths and equal bytes mean equal bits.
            Intrinsic::CryptoConstEq => {
                let (a, b) = (self.binary(v)?, self.binary(args.get(1))?);
                let same = a.len == b.len
                    && aws_lc_rs::constant_time::verify_slices_are_equal(
                        &binary::bytes(&self.heap, a),
                        &binary::bytes(&self.heap, b),
                    )
                    .is_ok();
                Ok(Value::bool(same))
            }
            // A key, message or signature of the wrong shape, whole bytes or
            // not, is a signature that does not check out.
            Intrinsic::CryptoP256Verify | Intrinsic::CryptoEd25519Verify => {
                let alg: &'static dyn aws_lc_rs::signature::VerificationAlgorithm = match i {
                    Intrinsic::CryptoP256Verify => &aws_lc_rs::signature::ECDSA_P256_SHA256_ASN1,
                    _ => &aws_lc_rs::signature::ED25519,
                };
                let parts = (
                    self.whole_bytes(v)?,
                    self.whole_bytes(args.get(1))?,
                    self.whole_bytes(args.get(2))?,
                );
                let valid = match parts {
                    (Some(key), Some(message), Some(sig)) => {
                        aws_lc_rs::signature::UnparsedPublicKey::new(alg, key)
                            .verify(&message, &sig)
                            .is_ok()
                    }
                    _ => false,
                };
                Ok(Value::bool(valid))
            }
            Intrinsic::JsonParseBinary => {
                let src = self.binary(v)?;
                let parsed = if src.len % 8 == 0 {
                    json::parse(&binary::bytes(&self.heap, src))
                } else {
                    Err(json::ParseError {
                        offset: (src.len / 8) as usize,
                        reason: json::Reason::NotWholeBytes,
                    })
                };
                let types = self.json_types()?;
                match parsed {
                    Ok((tape, arena)) => {
                        let arena = binary::from_bytes(&mut self.heap, &arena);
                        let arena = Value::cell(arena.map_err(fault)?);
                        let tape = binary::from_bytes(&mut self.heap, &tape);
                        let tape = Value::cell(tape.map_err(fault)?);
                        let root = Value::int(0).unwrap_or(Value::NIL);
                        let doc = self.build(types.doc, [arena, tape, root])?;
                        self.ok(doc)
                    }
                    Err(e) => {
                        let offset = bigint::int(&mut self.heap, e.offset).map_err(fault)?;
                        let reason = e.reason.value(&types.reasons);
                        let error = self.build(types.parse_error, [offset, reason])?;
                        self.err(error)
                    }
                }
            }
            // This gives -1 for a node the tape does not have, which
            // `scarlet/json` checks for.
            Intrinsic::JsonKind | Intrinsic::JsonLen => {
                let d = self.doc(v)?;
                let t = self.tape(&d)?;
                let n = match i {
                    Intrinsic::JsonKind => t.kind(d.idx),
                    _ => t.len(d.idx).and_then(|n| i64::try_from(n).ok()),
                };
                bigint::int(&mut self.heap, n.unwrap_or(-1)).map_err(fault)
            }
            Intrinsic::JsonField | Intrinsic::JsonIndex => {
                let d = self.doc(v)?;
                let key = args.get(1);
                let found = match i {
                    Intrinsic::JsonField => {
                        let name = self.text(key)?.bytes();
                        self.tape(&d)?.field(d.idx, name)
                    }
                    _ => match self.int_of(key)? {
                        Int::Small(n) => usize::try_from(n)
                            .ok()
                            .and_then(|n| self.tape(&d).ok()?.element(d.idx, n)),
                        Int::Big(_) => None,
                    },
                };
                match found {
                    Some(at) => {
                        let doc = self.doc_at(&d, at)?;
                        self.some(doc)
                    }
                    None => Ok(self.code.abi.none),
                }
            }
            Intrinsic::JsonEntries => {
                let d = self.doc(v)?;
                let members = self.tape(&d)?.members(d.idx).unwrap_or_default();
                let mut items = Vec::with_capacity(members.len());
                for (key, at) in members {
                    let key = Value::cell(self.heap.string(&key).map_err(fault)?);
                    let doc = self.doc_at(&d, at)?;
                    items.push(Value::cell(
                        self.heap.holding(Shape::TUPLE, [key, doc]).map_err(fault)?,
                    ));
                }
                array::from_values(&mut self.heap, &items).map_err(fault)
            }
            Intrinsic::JsonElements => {
                let d = self.doc(v)?;
                let ats = self.tape(&d)?.elements(d.idx).unwrap_or_default();
                let mut items = Vec::with_capacity(ats.len());
                for at in ats {
                    items.push(self.doc_at(&d, at)?);
                }
                array::from_values(&mut self.heap, &items).map_err(fault)
            }
            Intrinsic::JsonString => {
                let d = self.doc(v)?;
                let text = self.tape(&d)?.string(d.idx);
                let text = text.filter(|t| std::str::from_utf8(t).is_ok());
                match text.map(Cow::into_owned) {
                    Some(t) => {
                        let s = Value::cell(self.heap.string(&t).map_err(fault)?);
                        self.some(s)
                    }
                    None => Ok(self.code.abi.none),
                }
            }
            Intrinsic::JsonInt => {
                let d = self.doc(v)?;
                match self.tape(&d)?.int(d.idx) {
                    Some(n) => {
                        let n = bigint::of_wide(&mut self.heap, n.into()).map_err(fault)?;
                        self.some(n)
                    }
                    None => Ok(self.code.abi.none),
                }
            }
            Intrinsic::JsonIntText => {
                let d = self.doc(v)?;
                match self.tape(&d)?.int(d.idx) {
                    Some(n) => {
                        let text = Digits::of(n).string(&mut self.heap).map_err(fault)?;
                        self.some(Value::cell(text))
                    }
                    None => Ok(self.code.abi.none),
                }
            }
            Intrinsic::JsonFloat => {
                let d = self.doc(v)?;
                match self.tape(&d)?.float(d.idx) {
                    Some(f) => self.some(Value::float(f)),
                    None => Ok(self.code.abi.none),
                }
            }
            Intrinsic::JsonBool => {
                let d = self.doc(v)?;
                match self.tape(&d)?.bool(d.idx) {
                    Some(b) => self.some(Value::bool(b)),
                    None => Ok(self.code.abi.none),
                }
            }
            Intrinsic::JsonEncode => {
                let text = self.encode_json(v)?;
                Ok(Value::cell(self.heap.string(&text).map_err(fault)?))
            }
            Intrinsic::HttpParseHead | Intrinsic::HttpParseResponseHead => {
                let buf = self.binary(v)?;
                let off = self.offset(args.get(1), buf)?;
                // Take enough to reach past the longest head there could be,
                // and its empty lines.
                const WINDOW: u64 = http::MAX_HEAD as u64 + 16;
                let window = binary::bytes_from(&self.heap, buf, off as u64, WINDOW);
                let window = window.into_owned();
                match i {
                    Intrinsic::HttpParseHead => self.parsed_request(buf, off, &window),
                    _ => self.parsed_response(buf, off, &window),
                }
            }
            Intrinsic::HttpChunkDecode => {
                let buf = self.binary(v)?;
                let off = self.offset(args.get(1), buf)?;
                let max = match self.int_of(args.get(2))? {
                    Int::Small(n) => u64::try_from(n).unwrap_or(0),
                    Int::Big(n) if n.sign() == Sign::Minus => 0,
                    Int::Big(_) => u64::MAX,
                };
                let bytes = binary::bytes_from(&self.heap, buf, off as u64, u64::MAX);
                let bytes = bytes.into_owned();
                self.chunk_body(buf, off, &bytes, max)
            }
            Intrinsic::HttpFraming => {
                let types = self.http_types()?;
                let (mut te, mut cl) = (Vec::new(), Vec::new());
                for (name, value) in self.headers(v)? {
                    let name = self.bytes_of(name)?;
                    if name.eq_ignore_ascii_case(b"transfer-encoding") {
                        te.push(self.bytes_of(value)?);
                    } else if name.eq_ignore_ascii_case(b"content-length") {
                        cl.push(self.bytes_of(value)?);
                    }
                }
                let te: Vec<&[u8]> = te.iter().map(AsRef::as_ref).collect();
                let cl: Vec<&[u8]> = cl.iter().map(AsRef::as_ref).collect();
                match http::framing(&te, &cl) {
                    http::Framing::NoBody => Ok(types.no_body),
                    http::Framing::Chunked => Ok(types.chunked),
                    http::Framing::Length(n) => {
                        let n = bigint::int(&mut self.heap, n).map_err(fault)?;
                        self.build(types.length, [n])
                    }
                    http::Framing::Invalid(r) => self.with_status(types.framing_invalid, r),
                }
            }
            Intrinsic::HttpHeaderGet | Intrinsic::HttpHeaderHas => {
                let name = self.bytes_of(args.get(1))?;
                let mut found = None;
                for (n, value) in self.headers(v)? {
                    if self.bytes_of(n)?.eq_ignore_ascii_case(&name) {
                        found = Some(value);
                        break;
                    }
                }
                match (i, found) {
                    (Intrinsic::HttpHeaderHas, found) => Ok(Value::bool(found.is_some())),
                    (_, Some(value)) => {
                        let value = self.share(value)?;
                        self.some(value)
                    }
                    (_, None) => Ok(self.code.abi.none),
                }
            }
            Intrinsic::HttpHeadersValid => {
                let mut valid = true;
                for (name, value) in self.headers(v)? {
                    let (name, value) = (self.binary(name)?, self.binary(value)?);
                    valid &= name.len % 8 == 0
                        && value.len % 8 == 0
                        && http::is_token(&binary::bytes(&self.heap, name))
                        && http::is_safe_value(&binary::bytes(&self.heap, value));
                }
                Ok(Value::bool(valid))
            }
            Intrinsic::HttpSerializeHead => {
                let reason = self.bytes_of(args.get(1))?;
                let fields = self.headers(args.get(2))?;
                let mut out = Vec::new();
                out.extend_from_slice(b"HTTP/1.1 ");
                int::write(&self.heap, v, &mut out)?;
                out.push(b' ');
                out.extend_from_slice(&reason);
                out.extend_from_slice(b"\r\n");
                for (name, value) in fields {
                    out.extend_from_slice(&self.bytes_of(name)?);
                    out.extend_from_slice(b": ");
                    out.extend_from_slice(&self.bytes_of(value)?);
                    out.extend_from_slice(b"\r\n");
                }
                out.extend_from_slice(b"\r\n");
                let cell = binary::from_bytes(&mut self.heap, &out).map_err(fault)?;
                Ok(Value::cell(cell))
            }
            Intrinsic::IoReadFile => {
                let path = self.text_of(v)?;
                match self.host.read_file(&path) {
                    Ok(bytes) if bytes.len() > binary::MAX_BYTES => Err(Stop::HeapFull),
                    Ok(bytes) => {
                        let cell = binary::from_bytes(&mut self.heap, &bytes).map_err(fault)?;
                        self.ok(Value::cell(cell))
                    }
                    Err(e) => self.io_error(e, &path),
                }
            }
            Intrinsic::IoWriteFile => {
                let path = self.text_of(v)?;
                let data = self.binary(args.get(1))?;
                if data.len % 8 != 0 {
                    let unaligned = self.io_errors()?.unaligned_binary;
                    return self.err(unaligned);
                }
                let bytes = binary::bytes(&self.heap, data);
                match self.host.write_file(&path, &bytes) {
                    Ok(()) => self.ok(Value::NIL),
                    Err(e) => self.io_error(e, &path),
                }
            }
            Intrinsic::OsArgv => {
                let mut items = Vec::with_capacity(self.host.argv().len());
                for a in self.host.argv() {
                    items.push(Value::cell(self.heap.string(a.as_bytes()).map_err(fault)?));
                }
                array::from_values(&mut self.heap, &items).map_err(fault)
            }
            Intrinsic::OsEnv => {
                let env = match self.env {
                    Some(env) => env,
                    None => {
                        let env = self.env_map().map_err(fault)?;
                        self.env = Some(env);
                        env
                    }
                };
                self.heap.share(env)?;
                Ok(Value::cell(env))
            }
            Intrinsic::OsTerminalSize => match self.host.terminal_size() {
                Some((cols, rows)) => {
                    let cols = bigint::int(&mut self.heap, cols).map_err(fault)?;
                    let rows = bigint::int(&mut self.heap, rows).map_err(fault)?;
                    let size = self
                        .heap
                        .holding(Shape::TUPLE, [cols, rows])
                        .map_err(fault)?;
                    self.ok(Value::cell(size))
                }
                None => self.err_nil(),
            },
            // A process's exit code is a byte.
            Intrinsic::OsExit => Err(Stop::Exit(match self.int_of(v)? {
                Int::Small(n) => u8::try_from(n).unwrap_or(u8::MAX),
                Int::Big(_) => u8::MAX,
            })),
            Intrinsic::MapNew => Ok(Value::cell(map::empty(&mut self.heap).map_err(fault)?)),
            Intrinsic::MapKeys | Intrinsic::MapValues | Intrinsic::MapToList => {
                let entries = map::entries(&self.heap, self.map(v)?);
                let mut items = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    let item = match i {
                        Intrinsic::MapKeys => self.share(k)?,
                        Intrinsic::MapValues => self.share(v)?,
                        _ => {
                            let pair = [self.share(k)?, self.share(v)?];
                            Value::cell(self.heap.holding(Shape::TUPLE, pair).map_err(fault)?)
                        }
                    };
                    items.push(item);
                }
                array::from_values(&mut self.heap, &items).map_err(fault)
            }
            // `units * 10^-scale`, rounded once. Rust's parser rounds to the
            // nearest Float, subnormals included, and `Value::float` stops one
            // too large at the largest Float.
            Intrinsic::FloatFromDecimal => {
                let scale = args.get(1);
                if let (Some(units), Some(scale)) = (v.small_int(), scale.small_int())
                    && let Some(f) = float::of_decimal(units, scale)
                {
                    return Ok(Value::float(f));
                }
                let units = self.int_of(v)?.big();
                let scale = self.int_of(scale)?.big();
                #[expect(
                    clippy::arithmetic_side_effects,
                    reason = "an Int grows instead of overflowing"
                )]
                let exponent = -scale;
                let text = format!("{units}e{exponent}");
                let f = text
                    .parse::<f64>()
                    .map_err(|_| Stop::broken(Broken::NotAFloat { text }))?;
                Ok(Value::float(f))
            }
            Intrinsic::FloatToString => {
                let text = float::text(float::read(v)?);
                Ok(Value::cell(self.heap.string(&text).map_err(fault)?))
            }
            Intrinsic::AddressParse
            | Intrinsic::NetResolve
            | Intrinsic::NetResolveUntil
            | Intrinsic::NetListen
            | Intrinsic::NetAccept
            | Intrinsic::NetConnect
            | Intrinsic::NetConnectUntil
            | Intrinsic::NetLocalAddr
            | Intrinsic::NetClose
            | Intrinsic::SocketRead
            | Intrinsic::SocketReadUntil
            | Intrinsic::SocketWrite
            | Intrinsic::SocketWriteParts
            | Intrinsic::SocketClose
            | Intrinsic::TlsHandshake
            | Intrinsic::TlsHandshakeUntil
            | Intrinsic::TlsRead
            | Intrinsic::TlsReadUntil
            | Intrinsic::TlsWrite
            | Intrinsic::TlsClose => self.net_builtin(i, args),
            other => Err(Stop::missing(Missing::Intrinsic(other))),
        }
    }

    /// A binary operation, with its arguments in the `PrimOp`'s order. A width
    /// or position below zero counts as 0, and a segment wider than the binary
    /// it takes from takes all of it, as in the old VM.
    // Each is a function of its own but what a pattern does for each Int it reads, so that
    // what they need of the stack is not asked for by those.
    #[inline(always)]
    pub(super) fn bits_op(
        &mut self,
        op: BitsOp,
        frame: &[Value; WINDOW],
        regs: &[Reg],
    ) -> Result<Value, Stop> {
        let args = Operands { frame, regs };
        match op {
            BitsOp::FromInt => self.bits_of_int(args.get(0), args.get(1)),
            BitsOp::AppendInt => self.append_int(args),
            BitsOp::Take => self.take_bits(args),
            BitsOp::FromString => self.binary_of(args.get(0)),
            BitsOp::Concat | BitsOp::Append => self.join_bits(args),
            BitsOp::BitSize => {
                let n = self.binary(args.get(0))?.len;
                bigint::int(&mut self.heap, n).map_err(fault)
            }
            BitsOp::View => self.view_bits(args),
            BitsOp::MatchPrefix => self.has_bits(args),
            BitsOp::ReadUtf8 => self.read_utf8(args),
            BitsOp::ReadInt => {
                match binary::small_uint(&self.heap, args.get(0), args.get(1), args.get(2)) {
                    Some(n) => Ok(n),
                    None => self.read_int(args),
                }
            }
        }
    }

    #[inline(never)]
    pub(super) fn bits_of_int(&mut self, n: Value, width: Value) -> Result<Value, Stop> {
        let n = self.int_of(n)?;
        let width = self.width(width)?;
        if width > binary::MAX_BITS {
            return Err(Stop::HeapFull);
        }
        let cell = match n {
            Int::Small(n) => binary::of_int(&mut self.heap, n, width),
            Int::Big(n) if width <= 64 => {
                binary::of_int(&mut self.heap, bigint::low_word(&n), width)
            }
            Int::Big(n) => {
                let bytes = binary::from_int(&n, width);
                binary::make(&mut self.heap, &bytes, width)
            }
        };
        Ok(Value::cell(cell.map_err(fault)?))
    }

    /// A new binary of the first of `args` and the bits of the Int behind it.
    #[inline(never)]
    fn append_int(&mut self, args: Operands<'_>) -> Result<Value, Stop> {
        let more = self.bits_of_int(args.get(1), args.get(2))?;
        let joined = self.append(args.get(0), more);
        self.release(more)?;
        joined
    }

    #[inline(never)]
    fn take_bits(&mut self, args: Operands<'_>) -> Result<Value, Stop> {
        let b = self.binary(args.get(0))?;
        let take = self.width(args.get(1))?.min(b.len);
        let cell = binary::slice(&mut self.heap, b, 0, take);
        Ok(Value::cell(cell.map_err(fault)?))
    }

    /// The bytes of the string `v`, as a binary.
    fn binary_of(&mut self, v: Value) -> Result<Value, Stop> {
        Ok(Value::cell(binary::of_string(&mut self.heap, v)?))
    }

    /// The binaries `a` and `b` as a new one.
    pub(super) fn append(&mut self, a: Value, b: Value) -> Result<Value, Stop> {
        let parts = [self.binary(a)?, self.binary(b)?];
        let cell = binary::join(&mut self.heap, &parts);
        Ok(Value::cell(cell.map_err(fault)?))
    }

    #[inline(never)]
    fn join_bits(&mut self, args: Operands<'_>) -> Result<Value, Stop> {
        let parts: SmallVec<[Bits; 8]> = args
            .iter()
            .map(|v| self.binary(v))
            .collect::<Result<_, Stop>>()?;
        let cell = binary::join(&mut self.heap, &parts);
        Ok(Value::cell(cell.map_err(fault)?))
    }

    /// Put all but the first of the binaries in `regs` behind `sole`, when that is in a box and
    /// there is room, and say whether they are there.
    pub(super) fn extend_bits(
        &mut self,
        frame: &[Value; WINDOW],
        sole: binary::Sole,
        regs: &[Reg],
    ) -> Result<bool, Stop> {
        let more = values(frame, regs).skip(1);
        sole.extend(&mut self.heap, more).map_err(fault)
    }

    #[inline(never)]
    fn view_bits(&mut self, args: Operands<'_>) -> Result<Value, Stop> {
        let b = self.binary(args.get(0))?;
        let (at, len) = (self.width(args.get(1))?, self.width(args.get(2))?);
        inside(at, len, b.len)?;
        let cell = binary::slice(&mut self.heap, b, at, len);
        Ok(Value::cell(cell.map_err(fault)?))
    }

    #[inline(never)]
    fn has_bits(&self, args: Operands<'_>) -> Result<Value, Stop> {
        let b = self.opened(args.get(0))?;
        let at = self.width(args.get(1))?;
        let prefix = self.opened(args.get(2))?;
        Ok(Value::bool(binary::has_at(b, at, prefix)))
    }

    #[inline(never)]
    fn read_utf8(&mut self, args: Operands<'_>) -> Result<Value, Stop> {
        let b = self.opened(args.get(0))?;
        let at = self.width(args.get(1))?;
        let (cp, took) = binary::read_utf8(b, at).unwrap_or((0, 0));
        let cp = Value::int(i64::from(cp));
        let took = i64::try_from(took).ok().and_then(Value::int);
        let pair = [cp, took];
        let [Some(cp), Some(took)] = pair else {
            return Err(Stop::broken(Broken::CodePointTooBig));
        };
        let cell = self.heap.holding(Shape::TUPLE, [cp, took]);
        Ok(Value::cell(cell.map_err(fault)?))
    }

    #[inline(never)]
    fn read_int(&mut self, args: Operands<'_>) -> Result<Value, Stop> {
        let b = self.opened(args.get(0))?;
        let (at, width) = (self.width(args.get(1))?, self.width(args.get(2))?);
        inside(at, width, b.len())?;
        let n = match binary::read_uint(b, at, width) {
            Uint::Word(n) => bigint::of_wide(&mut self.heap, n.into()),
            Uint::Big(n) => bigint::value(&mut self.heap, n),
        };
        n.map_err(fault)
    }

    /// Byte `index` of the binary `v`, or -1 when it has no such whole byte.
    pub(super) fn byte_at(&self, v: Value, index: Value) -> Result<Value, Stop> {
        let b = self.opened(v)?;
        let found = match self.int_of(index)? {
            Int::Small(i) => u64::try_from(i).ok().and_then(|i| b.whole_byte(i)),
            Int::Big(_) => None,
        };
        Ok(found.map_or(Value::MINUS_ONE, Value::byte))
    }

    /// The binary `v`, to read.
    #[inline]
    fn opened(&self, v: Value) -> Result<Opened<'_>, Stop> {
        binary::open(&self.heap, v).ok_or_else(|| not_binary(v))
    }

    /// The binary `v` holds.
    fn binary(&self, v: Value) -> Result<Bits, Stop> {
        binary::bits(&self.heap, v).ok_or_else(|| not_binary(v))
    }

    /// The Int `v` as a width or position in bits. It is 0 below zero, as in
    /// the old VM, and past the end of any binary when it does not fit in 64
    /// bits.
    fn width(&self, v: Value) -> Result<u64, Stop> {
        Ok(match v.small_int() {
            Some(n) => u64::try_from(n).unwrap_or(0),
            None => match self.int_of(v)? {
                Int::Small(n) => u64::try_from(n).unwrap_or(0),
                Int::Big(n) if n.sign() == num_bigint::Sign::Minus => 0,
                Int::Big(_) => u64::MAX,
            },
        })
    }

    /// The string `v`.
    #[inline]
    fn text(&self, v: Value) -> Result<Text<'_>, Stop> {
        text::of(&self.heap, v).ok_or_else(|| not_a_string(v))
    }

    /// The string `v`, as Rust has one. Every string the VM makes is UTF-8.
    fn utf8(&self, v: Value) -> Result<&str, Stop> {
        std::str::from_utf8(self.text(v)?.bytes()).map_err(|_| Stop::broken(Broken::NotUtf8))
    }

    /// [`Self::utf8`] for what the host is given.
    fn utf8_of(&self, v: Value) -> Result<String, Stop> {
        self.utf8(v).map(String::from)
    }

    /// The bytes of the string `v`.
    #[inline(never)]
    fn text_of(&self, v: Value) -> Result<Vec<u8>, Stop> {
        self.text(v).map(Text::to_vec)
    }

    /// A new array of the pieces `cuts` of the string `v`.
    #[inline(always)]
    fn pieces(&mut self, v: Value, cuts: &[Range<usize>]) -> Result<Value, Stop> {
        let mut few = [Value::NIL; FEW_PIECES];
        match few.get_mut(..cuts.len()) {
            Some(items) => self.cut(v, cuts, items),
            None => self.many_pieces(v, cuts),
        }
    }

    #[inline(never)]
    fn many_pieces(&mut self, v: Value, cuts: &[Range<usize>]) -> Result<Value, Stop> {
        let mut items: SmallVec<[Value; 16]> = SmallVec::new();
        if items.try_reserve_exact(cuts.len()).is_err() {
            return Err(fault(Fault::Full));
        }
        items.resize(cuts.len(), Value::NIL);
        self.cut(v, cuts, &mut items)
    }

    /// The same, with room for the pieces in `items`.
    #[inline(always)]
    fn cut(&mut self, v: Value, cuts: &[Range<usize>], items: &mut [Value]) -> Result<Value, Stop> {
        let mut made = 0usize;
        for (at, item) in cuts.iter().zip(items.iter_mut()) {
            match text::piece(&mut self.heap, v, at.clone()) {
                Ok(piece) => *item = piece,
                Err(why) => {
                    let made = items.iter().copied().take(made);
                    return Err(self.give_back(made, fault(why)));
                }
            }
            made = made.wrapping_add(1);
        }
        array::from_values(&mut self.heap, items).map_err(fault)
    }

    /// The strings of the array `v`, with `between` between every two.
    #[inline(always)]
    fn join(&mut self, v: Value, between: Option<Value>) -> Result<Value, Stop> {
        match self.stored_array(v)? {
            Stored::Empty => Ok(self.code.empty.string),
            parts @ (Stored::Flat(_) | Stored::Tree(_)) => concat(&mut self.heap, parts, between),
        }
    }

    /// The base a `scarlet/binary.Radix` stands for.
    fn radix(&self, v: Value) -> Result<Base, Stop> {
        match self.code.abi.radix {
            Some(radix) if v.bits() == radix.dec.bits() => Ok(Base::Dec),
            Some(radix) if v.bits() == radix.hex.bits() => Ok(Base::Hex),
            _ => Err(Stop::broken(Broken::NotRadix(v.view()))),
        }
    }

    /// A new cell for `ctor`, holding the references of `fields`.
    #[inline]
    fn build<const N: usize>(
        &mut self,
        ctor: CtorOf<N>,
        fields: [Value; N],
    ) -> Result<Value, Stop> {
        let cell = self.heap.holding(Shape::ctor(ctor.ctor()), fields);
        Ok(Value::cell(cell.map_err(fault)?))
    }

    /// `Some(v)`, holding `v`'s reference.
    fn some(&mut self, v: Value) -> Result<Value, Stop> {
        self.build(self.code.abi.some, [v])
    }

    /// `Ok(v)`, holding `v`'s reference.
    fn ok(&mut self, v: Value) -> Result<Value, Stop> {
        self.build(self.code.abi.ok, [v])
    }

    /// `Err(v)`, holding `v`'s reference.
    fn err(&mut self, v: Value) -> Result<Value, Stop> {
        self.build(self.code.abi.err, [v])
    }

    fn err_nil(&mut self) -> Result<Value, Stop> {
        self.build(self.code.abi.err, [Value::NIL])
    }

    /// The environment as a map. When a name is listed twice, the first
    /// wins, as it does for the OS's own `getenv`.
    fn env_map(&mut self) -> Result<Cell, Fault> {
        let heap = &mut self.heap;
        let mut env = map::empty(heap)?;
        for (name, value) in self.host.env() {
            let k = heap.string(name.as_bytes())?;
            if map::get(heap, env, Value::cell(k)).is_some() {
                heap.release(k)?;
                continue;
            }
            let v = heap.string(value.as_bytes())?;
            let next = map::set(heap, env, Value::cell(k), Value::cell(v))?;
            heap.release(env)?;
            env = next;
        }
        Ok(env)
    }

    fn io_errors(&self) -> Result<IoErrors<Built>, Stop> {
        self.code.abi.io.ok_or(Stop::broken(Broken::NoIoTypes))
    }

    /// `Err` of the `IoError` `e` stands for, about `path`.
    fn io_error(&mut self, e: IoError, path: &[u8]) -> Result<Value, Stop> {
        let io = self.io_errors()?;
        let about_path = match e {
            IoError::NotFound => io.not_found,
            IoError::PermissionDenied => io.permission_denied,
            IoError::AlreadyExists => io.already_exists,
            IoError::NotADirectory => io.not_a_directory,
            IoError::IsADirectory => io.is_a_directory,
            IoError::ReadOnlyFilesystem => io.read_only_filesystem,
            IoError::FilesystemLoop => io.filesystem_loop,
            IoError::FileTooLarge => io.file_too_large,
            IoError::StorageFull => return self.err(io.storage_full),
            IoError::QuotaExceeded => return self.err(io.quota_exceeded),
            IoError::Errno(code) => {
                let code = bigint::int(&mut self.heap, code).map_err(fault)?;
                let error = self.build(io.errno, [code])?;
                return self.err(error);
            }
        };
        let path = Value::cell(self.heap.string(path).map_err(fault)?);
        let error = self.build(about_path, [path])?;
        self.err(error)
    }

    fn json_types(&self) -> Result<JsonTypes<Built>, Stop> {
        self.code.abi.json.ok_or(Stop::broken(Broken::NoJsonTypes))
    }

    /// The parts of the `Doc` `v`. Only `json.parse` makes one, so anything
    /// else is a program the compiler should not have let through.
    fn doc(&self, v: Value) -> Result<Doc, Stop> {
        let types = self.json_types()?;
        let not_a_doc = || Stop::broken(Broken::NotADoc(v.view()));
        let cell = v.as_cell().ok_or_else(not_a_doc)?;
        if self.heap.ctor_of(cell) != Some(types.doc.ctor()) {
            return Err(not_a_doc());
        }
        let field = |i| self.heap.field(cell, i).ok_or_else(not_a_doc);
        let (arena, tape) = (field(0)?, field(1)?);
        // An index no tape has becomes a node past any tape, so every read of
        // it is `None`.
        let idx = match self.int_of(field(2)?)? {
            Int::Small(n) => usize::try_from(n).unwrap_or(usize::MAX),
            Int::Big(_) => usize::MAX,
        };
        Ok(Doc { arena, tape, idx })
    }

    fn tape(&self, d: &Doc) -> Result<json::Tape<'_>, Stop> {
        Ok(json::Tape {
            heap: &self.heap,
            tape: self.binary(d.tape)?,
            arena: self.binary(d.arena)?,
        })
    }

    /// A `Doc` over the same document as `d`, at node `idx`.
    fn doc_at(&mut self, d: &Doc, idx: usize) -> Result<Value, Stop> {
        let types = self.json_types()?;
        let idx = bigint::int(&mut self.heap, idx).map_err(fault)?;
        let (arena, tape) = (self.share(d.arena)?, self.share(d.tape)?);
        self.build(types.doc, [arena, tape, idx])
    }

    /// The `scarlet/json.Json` tree `root`, as JSON text. The walk keeps a
    /// list of what is still to write instead of recursing, so a very deeply
    /// nested tree encodes without overflowing the stack.
    fn encode_json(&self, root: Value) -> Result<Vec<u8>, Stop> {
        enum Step {
            Value(Value),
            Key(Value),
            Text(&'static [u8]),
        }
        let types = self.json_types()?;
        let mut out = Vec::new();
        let mut todo = vec![Step::Value(root)];
        while let Some(step) = todo.pop() {
            let v = match step {
                Step::Text(t) => {
                    out.extend_from_slice(t);
                    continue;
                }
                Step::Key(k) => {
                    json::write_string(&mut out, &String::from_utf8_lossy(self.text(k)?.bytes()));
                    continue;
                }
                Step::Value(v) => v,
            };
            let not_json = || Stop::broken(Broken::NotJson(v.view()));
            if v.bits() == types.null.bits() {
                out.extend_from_slice(b"null");
                continue;
            }
            let cell = v.as_cell().ok_or_else(not_json)?;
            let variant = self.heap.ctor_of(cell).ok_or_else(not_json)?;
            let inner = self.heap.field(cell, 0).ok_or_else(not_json)?;
            if variant == types.boolean.ctor() {
                let yes = matches!(inner.view(), View::Bool(true));
                out.extend_from_slice(if yes { b"true" } else { b"false" });
            } else if variant == types.integer.ctor() {
                int::write(&self.heap, inner, &mut out)?;
            } else if variant == types.real.ctor() {
                json::write_float(&mut out, float::read(inner)?);
            } else if variant == types.str.ctor() {
                json::write_string(
                    &mut out,
                    &String::from_utf8_lossy(self.text(inner)?.bytes()),
                );
            } else if variant == types.number.ctor() {
                // Text that is not a JSON number becomes `null`, instead of
                // bytes that stop the whole document parsing at the far end.
                let digits = self.text(inner)?.bytes();
                if json::is_number(digits) {
                    out.extend_from_slice(digits);
                } else {
                    out.extend_from_slice(b"null");
                }
            } else if variant == types.list.ctor() || variant == types.object.ctor() {
                let items = self.stored(inner)?.ok_or_else(not_json)?;
                let object = variant == types.object.ctor();
                out.push(if object { b'{' } else { b'[' });
                todo.push(Step::Text(if object { b"}" } else { b"]" }));
                // Pushed last to first, so they come off in order, each
                // after the comma before it.
                for (i, item) in items.into_iter().enumerate().rev() {
                    if object {
                        let pair = item.as_cell().filter(|&c| self.heap.is(c, Kind::Tuple));
                        let pair = pair.ok_or_else(not_json)?;
                        let (Some(k), Some(value)) =
                            (self.heap.field(pair, 0), self.heap.field(pair, 1))
                        else {
                            return Err(not_json());
                        };
                        todo.push(Step::Value(value));
                        todo.push(Step::Text(b":"));
                        todo.push(Step::Key(k));
                    } else {
                        todo.push(Step::Value(item));
                    }
                    if i > 0 {
                        todo.push(Step::Text(b","));
                    }
                }
            } else {
                return Err(not_json());
            }
        }
        Ok(out)
    }

    fn http_types(&self) -> Result<HttpTypes<Built>, Stop> {
        self.code.abi.http.ok_or(Stop::broken(Broken::NoHttpTypes))
    }

    /// The bytes of the binary `v`, the last one padded with zero bits.
    fn bytes_of(&self, v: Value) -> Result<Cow<'_, [u8]>, Stop> {
        Ok(self.opened(v)?.bytes())
    }

    /// The byte offset `v` into `buf`, clamped to the buffer as `h1`'s
    /// offsets are.
    fn offset(&self, v: Value, buf: Bits) -> Result<usize, Stop> {
        let whole = usize::try_from(buf.len / 8).unwrap_or(usize::MAX);
        Ok(match self.int_of(v)? {
            Int::Small(n) => usize::try_from(n).unwrap_or(0).min(whole),
            Int::Big(n) if n.sign() == Sign::Minus => 0,
            Int::Big(_) => whole,
        })
    }

    /// The name and value of each `Header` in the `Headers` array `v`.
    fn headers(&self, v: Value) -> Result<Vec<(Value, Value)>, Stop> {
        let types = self.http_types()?;
        let not_headers = || Stop::broken(Broken::NotHeaders(v.view()));
        let items = self.stored(v)?.ok_or_else(not_headers)?;
        let mut out = Vec::with_capacity(items.len());
        for h in items {
            let cell = h.as_cell().ok_or_else(not_headers)?;
            if self.heap.ctor_of(cell) != Some(types.header.ctor()) {
                return Err(not_headers());
            }
            let (Some(name), Some(value)) = (self.heap.field(cell, 0), self.heap.field(cell, 1))
            else {
                return Err(not_headers());
            };
            out.push((name, value));
        }
        Ok(out)
    }

    /// Bytes `range` of the head at byte `off` of `buf`, as a slice of it.
    fn view(
        &mut self,
        buf: Bits,
        off: usize,
        range: &std::ops::Range<usize>,
    ) -> Result<Value, Stop> {
        // A position past what a word counts in bits is past any binary.
        let bits = |n: Option<usize>| n.and_then(binary::bit_len).ok_or(Stop::HeapFull);
        let from = bits(off.checked_add(range.start))?;
        let len = bits(Some(range.len()))?;
        let cell = binary::slice(&mut self.heap, buf, from, len).map_err(fault)?;
        Ok(Value::cell(cell))
    }

    /// A header block's fields, as `Headers` of slices of `buf`.
    fn fields(&mut self, buf: Bits, off: usize, block: &http::Block) -> Result<Value, Stop> {
        let types = self.http_types()?;
        let mut items = Vec::with_capacity(block.fields.len());
        for f in &block.fields {
            let name = self.view(buf, off, &f.name)?;
            let value = self.view(buf, off, &f.value)?;
            items.push(self.build(types.header, [name, value])?);
        }
        array::from_values(&mut self.heap, &items).map_err(fault)
    }

    /// The `HeadFlags` a block's tokens make.
    fn head_flags(&mut self, flags: http::HeadFlags) -> Result<Value, Stop> {
        let types = self.http_types()?;
        let conn = match flags.conn {
            http::ConnTokens::Neither => types.conn_neither,
            http::ConnTokens::Close => types.conn_close,
            http::ConnTokens::KeepAlive => types.conn_keep_alive,
            http::ConnTokens::Both => types.conn_both,
        };
        let fields = [conn, Value::bool(flags.expect_100_continue)];
        self.build(types.head_flags, fields)
    }

    /// `ctor(status)`, which is a refusal carrying the HTTP status it
    /// answers with.
    fn with_status(&mut self, ctor: CtorOf<1>, r: http::Reject) -> Result<Value, Stop> {
        let status = Value::int(r as i64).unwrap_or(Value::NIL);
        self.build(ctor, [status])
    }

    /// The offset `off + n` into `buf`, as an Int.
    fn consumed(&mut self, off: usize, n: usize) -> Result<Value, Stop> {
        // Both are offsets into one buffer, so their sum is exact.
        bigint::int(&mut self.heap, off.saturating_add(n)).map_err(fault)
    }

    /// `h1.Parsed`, for the request head at byte `off` of `buf`, whose bytes
    /// from there are `window`.
    fn parsed_request(&mut self, buf: Bits, off: usize, window: &[u8]) -> Result<Value, Stop> {
        let types = self.http_types()?;
        match http::request(window) {
            http::Request::NeedMore => Ok(types.parsed_need_more),
            http::Request::Bad(r) => self.with_status(types.parsed_bad, r),
            http::Request::Done {
                method,
                target,
                http11,
                head,
            } => {
                let method = self.view(buf, off, &method)?;
                let target = self.view(buf, off, &target)?;
                let version = if http11 { types.http11 } else { types.http10 };
                let headers = self.fields(buf, off, &head)?;
                let flags = self.head_flags(head.flags)?;
                let consumed = self.consumed(off, head.end)?;
                let fields = [method, target, version, headers, flags, consumed];
                self.build(types.parsed_done, fields)
            }
        }
    }

    /// `h1.ParsedResponse`, as [`Self::parsed_request`].
    fn parsed_response(&mut self, buf: Bits, off: usize, window: &[u8]) -> Result<Value, Stop> {
        let types = self.http_types()?;
        let bad = |why: http::BadResponse| match why {
            http::BadResponse::StatusLine => types.bad_status_line,
            http::BadResponse::Version => types.bad_version,
            http::BadResponse::Field => types.bad_field,
            http::BadResponse::TooLarge => types.head_too_large,
        };
        match http::response(window) {
            http::Response::NeedMore => Ok(types.response_need_more),
            http::Response::Bad(why) => {
                let why = bad(why);
                self.build(types.response_bad, [why])
            }
            http::Response::Done {
                http11,
                code,
                reason,
                head,
            } => {
                let version = if http11 { types.http11 } else { types.http10 };
                let code = Value::int(i64::from(code)).unwrap_or(Value::NIL);
                let reason = self.view(buf, off, &reason)?;
                let headers = self.fields(buf, off, &head)?;
                let flags = self.head_flags(head.flags)?;
                let consumed = self.consumed(off, head.end)?;
                let fields = [version, code, reason, headers, flags, consumed];
                self.build(types.response_done, fields)
            }
        }
    }

    /// `h1.ChunkBody`, for the chunked body at byte `off` of `buf`, whose
    /// bytes from there are `bytes`. The body is copied out once, when all of
    /// it has arrived.
    fn chunk_body(&mut self, buf: Bits, off: usize, bytes: &[u8], max: u64) -> Result<Value, Stop> {
        let types = self.http_types()?;
        match http::chunked(bytes, max) {
            http::Chunked::NeedMore => Ok(types.chunked_need_more),
            http::Chunked::Bad(r) => self.with_status(types.chunked_bad, r),
            http::Chunked::Done { pieces, trailers } => {
                let mut body = Vec::with_capacity(pieces.iter().map(|p| p.len()).sum());
                for p in &pieces {
                    body.extend_from_slice(bytes.get(p.clone()).unwrap_or(&[]));
                }
                let body = binary::from_bytes(&mut self.heap, &body);
                let body = Value::cell(body.map_err(fault)?);
                let trailer_fields = self.fields(buf, off, &trailers)?;
                let consumed = self.consumed(off, trailers.end)?;
                let fields = [body, trailer_fields, consumed];
                self.build(types.chunked_done, fields)
            }
        }
    }

    /// The bytes of the binary `v`, or `None` when it is not whole bytes.
    fn whole_bytes(&self, v: Value) -> Result<Option<Cow<'_, [u8]>>, Stop> {
        let b = self.opened(v)?;
        Ok(b.len().is_multiple_of(8).then(|| b.bytes()))
    }

    /// `Ok` of a new binary holding `bytes`.
    fn ok_bytes(&mut self, bytes: &[u8]) -> Result<Value, Stop> {
        let cell = binary::from_bytes(&mut self.heap, bytes).map_err(fault)?;
        self.ok(Value::cell(cell))
    }

    /// The map `v` is.
    pub(super) fn map(&self, v: Value) -> Result<Cell, BadProgram> {
        v.as_cell()
            .filter(|&cell| self.heap.is(cell, Kind::Map))
            .ok_or_else(|| Broken::NotAMap(v.view()).into())
    }

    /// The array `v` is.
    #[inline(always)]
    pub(super) fn seq(&self, v: Value) -> Result<Seq, BadProgram> {
        array::seq(&self.heap, v).ok_or_else(|| not_an_array(v))
    }

    /// The array `v`, which stores its elements. No array of strings or of binaries is a
    /// range.
    fn stored_array(&self, v: Value) -> Result<Stored, Stop> {
        Ok(self.seq(v)?.stored().ok_or_else(|| not_an_array(v))?)
    }

    /// The elements of the array `v`, with no reference added, or `None` when it is a
    /// range, which stores none.
    fn stored(&self, v: Value) -> Result<Option<Vec<Value>>, Stop> {
        Ok(array::elements(&self.heap, self.seq(v)?))
    }

    /// Element `i` of a range, holding its own reference, or `None` past the end. It is made
    /// from the range's start.
    #[inline(never)]
    fn of_range(&mut self, start: i64, end: i64, i: usize) -> Result<Option<Value>, Stop> {
        if i as u64 >= array::range_len(start, end) {
            return Ok(None);
        }
        // An i128 holds any i64 plus any index, so this is exact.
        let n = i128::from(start).saturating_add(i as i128);
        Ok(Some(bigint::int(&mut self.heap, n).map_err(fault)?))
    }

    /// The array of the Ints from `start` up to `end`. One that is more than a cell, and that
    /// the heap has no room for, is refused before any of it is made.
    #[inline(never)]
    pub(super) fn built(&mut self, start: i64, end: i64) -> Result<Stored, Stop> {
        let len = usize::try_from(array::range_len(start, end)).unwrap_or(usize::MAX);
        if len > flat::MOST {
            let words = array::words_for_range(start, end);
            self.heap.reserve(words).map_err(fault)?;
        }
        let mut items = Vec::new();
        if items.try_reserve_exact(len).is_err() {
            return Err(Stop::HeapFull);
        }
        for n in start..end {
            match bigint::int(&mut self.heap, n) {
                Ok(n) => items.push(n),
                Err(why) => return Err(self.give_back(items, fault(why))),
            }
        }
        array::stored(&mut self.heap, &items).map_err(fault)
    }

    /// The array in the first register and then the value in the second one, as many times
    /// as the third says but no more than [`COPIES`]. A count below 0 is none.
    // Handed the registers, as `builtin` is. Handed the three values, it would have
    // `builtin` keep more at hand, which costs every call of any other built-in 2 to 4
    // machine instructions.
    #[inline(never)]
    fn push_copies(&mut self, frame: &[Value; WINDOW], regs: &[Reg]) -> Result<Value, Stop> {
        let args = Operands { frame, regs };
        let [xs, x, n] = [0, 1, 2].map(|k| args.get(k));
        let n = match self.int_of(n)? {
            Int::Small(n) => usize::try_from(n).unwrap_or(0).min(COPIES),
            Int::Big(n) if n.sign() == Sign::Minus => 0,
            Int::Big(_) => COPIES,
        };
        let a = match self.seq(xs)? {
            Seq::Empty => Stored::Empty,
            Seq::Flat(flat) => {
                self.heap.share(flat.cell())?;
                Stored::Flat(flat)
            }
            Seq::Tree(cell) => {
                self.heap.share(cell)?;
                Stored::Tree(cell)
            }
            Seq::Range { start, end } => self.built(start, end)?,
        };
        if let Err(dead) = self.heap.own_times(x, n) {
            return Err(self.give_back([a.value()], dead.into()));
        }
        array::extend(&mut self.heap, a, &vec![x; n], End::Back).map_err(fault)
    }

    /// Element `index` of the array `a`, holding its own reference, or `None`
    /// when it has none.
    // A range is asked first, because the other two are nearly always found without this.
    #[inline(always)]
    pub(super) fn index(&mut self, a: Value, index: Value) -> Result<Option<Value>, Stop> {
        if let Some((start, end)) = a.as_cell().and_then(|c| array::range_at(&self.heap, c))
            && let Some(i) = index.small_int()
        {
            let at = start.checked_add(i).filter(|at| i >= 0 && *at < end);
            return match (at.and_then(Value::int), usize::try_from(i)) {
                (Some(v), _) => Ok(Some(v)),
                (None, Ok(i)) => self.of_range(start, end, i),
                (None, Err(_)) => Ok(None),
            };
        }
        let s = self.seq(a)?;
        let Some(i) = self.position_in(index)? else {
            return Ok(None);
        };
        let found = match s {
            Seq::Empty => None,
            Seq::Flat(flat) => flat.get(&self.heap, i),
            Seq::Tree(a) => array::get(&self.heap, a, i),
            Seq::Range { start, end } => return self.of_range(start, end, i),
        };
        match found {
            Some(v) => Ok(Some(self.share(v)?)),
            None => Ok(None),
        }
    }

    /// Whether the array `a` has an element `index`.
    #[inline(never)]
    pub(super) fn has_index(&self, a: Value, index: Value) -> Result<bool, BadProgram> {
        let s = self.seq(a)?;
        let at = self.position(index)?;
        Ok(at.is_some_and(|i| (i as u64) < s.len(&self.heap)))
    }

    /// A range's end as an `i64`. A range past 64 bits could not be walked in
    /// any time a program has.
    #[inline(never)]
    fn range_end(&self, v: Value) -> Result<i64, Stop> {
        match v.view() {
            View::Int(n) => Ok(n),
            View::Cell(cell) if self.heap.is(cell, Kind::BigInt) => {
                num_traits::ToPrimitive::to_i64(&self.heap.read_big_int(cell))
                    .ok_or(Stop::missing(Missing::BigRangeEnd))
            }
            v @ (View::Float(_)
            | View::Nil
            | View::Bool(_)
            | View::EmptyArray
            | View::Func(_)
            | View::Cell(_)
            | View::Nullary(_)
            | View::Frozen(_)) => Err(Stop::broken(Broken::RangeEnd(v))),
        }
    }

    /// [`Self::position`], where the Int is nearly always a small one.
    #[inline(always)]
    pub(super) fn position_in(&self, v: Value) -> Result<Option<usize>, BadProgram> {
        match v.small_int() {
            Some(i) => Ok(usize::try_from(i).ok()),
            None => self.position(v),
        }
    }

    /// The Int `v` as a position in an array, or `None` when it is one that no array
    /// has. A range may be longer than any small Int.
    #[inline(never)]
    fn position(&self, v: Value) -> Result<Option<usize>, BadProgram> {
        match v.view() {
            View::Int(i) => Ok(usize::try_from(i).ok()),
            View::Cell(cell) if self.heap.is(cell, Kind::BigInt) => {
                Ok(self.heap.read_big_int(cell).to_usize())
            }
            v @ (View::Float(_)
            | View::Nil
            | View::Bool(_)
            | View::EmptyArray
            | View::Func(_)
            | View::Cell(_)
            | View::Nullary(_)
            | View::Frozen(_)) => Err(Broken::Position(v).into()),
        }
    }

    /// The first element of a range and the range of the others, or `None` when it has
    /// none, which no range does. The element is `Nil` when it is not asked for, which is
    /// what `head` says.
    #[inline(never)]
    pub(super) fn uncons_range(
        &mut self,
        start: i64,
        end: i64,
        head: bool,
    ) -> Result<Option<(Value, Value)>, Stop> {
        if start >= end {
            return Ok(None);
        }
        let len = array::range_len(start, end);
        let left = array::slice_of_range(&mut self.heap, start, 1, len);
        let left = left.map_err(fault)?;
        let first = match head {
            true => match self.of_range(start, end, 0) {
                Ok(first) => first,
                Err(stop) => return Err(self.give_back([left], stop)),
            },
            false => None,
        };
        Ok(Some((first.unwrap_or(Value::NIL), left)))
    }

    /// `stop`, where what holds `values` has not been written yet and never will be.
    #[cold]
    #[inline(never)]
    pub(super) fn give_back(
        &mut self,
        values: impl IntoIterator<Item = Value>,
        stop: Stop,
    ) -> Stop {
        for v in values {
            if let Err(dead) = self.release(v) {
                return dead.into();
            }
        }
        stop
    }

    /// How many elements the array `v` has.
    #[inline(never)]
    pub(super) fn array_len(&mut self, v: Value) -> Result<Value, Stop> {
        let n = self.seq(v)?.len(&self.heap);
        bigint::int(&mut self.heap, n).map_err(fault)
    }

    /// Put the elements of the tree `r` from `from` on in `out`, with no reference added.
    #[inline(always)]
    pub(super) fn run(&self, r: &Root, from: usize, out: &mut [Value]) -> Result<(), BadProgram> {
        let found = array::run(&self.heap, r, from, out);
        if found < out.len() {
            let index = from.saturating_add(found);
            return Err(Broken::NoArrayElement { index }.into());
        }
        Ok(())
    }

    /// Put the Ints from `from` on that are `wanted` in `out`, each with a reference of
    /// its own. They are elements of a range, and so none is past its end.
    #[inline(never)]
    pub(super) fn run_of_range<E: Elements + ?Sized>(
        &mut self,
        from: i64,
        wanted: &E,
        out: &mut [Value],
    ) -> Result<(), Stop> {
        for (i, hit) in wanted.each().enumerate() {
            if hit.hit().is_none() {
                continue;
            }
            let made = bigint::int(&mut self.heap, from.wrapping_add_unsigned(i as u64));
            let made = match made {
                Ok(made) => made,
                Err(why) => return Err(self.give_back(out.iter().copied(), fault(why))),
            };
            if let Some(v) = out.get_mut(i) {
                *v = made;
            }
        }
        Ok(())
    }

    #[inline]
    pub(super) fn is_string(&self, v: Value) -> bool {
        text::is(&self.heap, v)
    }

    /// Whether `v` is a big Int and `n`.
    #[inline(never)]
    pub(super) fn is_big_int(&self, v: Value, n: i64) -> bool {
        match v.as_cell() {
            Some(cell) if self.heap.is(cell, Kind::BigInt) => {
                self.heap.read_big_int(cell) == n.into()
            }
            _ => false,
        }
    }

    /// `v`, when it is an Int and no bigger than a constant can be.
    fn i64_of(&self, v: Value) -> Option<i64> {
        v.small_int().or_else(|| match v.as_cell() {
            Some(cell) if self.heap.is(cell, Kind::BigInt) => {
                i64::try_from(i128::from(self.heap.big_int_word(cell)?)).ok()
            }
            Some(_) | None => None,
        })
    }

    /// The place that `v` has of its own among `places`.
    #[inline(never)]
    pub(super) fn far_case(&self, places: PlaceList, v: Value) -> Option<Pc> {
        let places = places.places(&self.code.lists);
        let n = self.i64_of(v)?;
        let at = places.binary_search_by_key(&n, |(n, _)| *n).ok()?;
        places.get(at).map(|(_, to)| *to)
    }

    /// `a op b` for an operator whose operands are both Ints, both Floats, or,
    /// for `+`, both strings.
    #[inline(never)]
    pub(super) fn num(&mut self, op: NumOp, a: Value, b: Value) -> Result<Value, Stop> {
        if let (View::Float(x), View::Float(y)) = (a.view(), b.view()) {
            return Ok(match op {
                NumOp::Arith(op) => float::op(op, x, y),
                NumOp::Order(op) => Value::bool(float::compare(op, x, y)),
            });
        }
        if op == NumOp::Arith(Arith::Add) && text::is(&self.heap, a) && text::is(&self.heap, b) {
            return join(&mut self.heap, &self.code.types, [a, b].into_iter());
        }
        match op {
            NumOp::Arith(op) => int::op(&mut self.heap, op, a, b),
            NumOp::Order(op) => {
                let holds = int::compare(&self.heap, Compare::Order(op), a, b)?;
                Ok(Value::bool(holds))
            }
        }
    }

    /// `-a`, for an Int or a Float.
    #[inline(never)]
    pub(super) fn neg(&mut self, a: Value) -> Result<Value, Stop> {
        match a.view() {
            View::Float(f) => Ok(Value::float(-f)),
            View::Int(_)
            | View::Nil
            | View::Bool(_)
            | View::EmptyArray
            | View::Func(_)
            | View::Cell(_)
            | View::Nullary(_)
            | View::Frozen(_) => int::neg(&mut self.heap, a),
        }
    }

    pub(super) fn int_of(&self, v: Value) -> Result<Int, BadProgram> {
        int::read(&self.heap, v)
    }

    /// How `println` and `${x}` show a value.
    #[inline(never)]
    pub(super) fn show(&self, v: Value) -> Result<Vec<u8>, Stop> {
        // Enough for most, so that few move as they grow.
        let mut out = Vec::with_capacity(64);
        show::show(&self.heap, self.code, v, &mut out)?;
        Ok(out)
    }

    /// The big Int constant `id`, which is `n`.
    #[inline(never)]
    pub(super) fn big_const(&mut self, id: ConstId, n: i64) -> Result<Value, Stop> {
        if let Some(cell) = self.heap.constant(id) {
            return Ok(Value::cell(cell));
        }
        let v = bigint::int(&mut self.heap, n).map_err(fault)?;
        if let Some(cell) = v.as_cell() {
            self.heap.keep_constant(id, cell).map_err(fault)?;
        }
        Ok(v)
    }

    /// Whether `v`, which is not the word of the string `lit`, is that string all
    /// the same.
    #[inline(never)]
    pub(super) fn is_text(&self, v: Value, lit: Lit) -> Result<bool, BadProgram> {
        // A string is one literal, so a word for another is another string.
        if v.as_frozen().is_some() {
            return Ok(false);
        }
        let text = text::of_literal(self.heap.frozen(), lit);
        let text = text.ok_or_else(|| BadProgram::from(Broken::NoPlace))?;
        Ok(text::of(&self.heap, v) == Some(text))
    }

    /// Write what `v` shows to the output, and a newline after it if
    /// `newline`.
    #[inline(never)]
    pub(super) fn print(&mut self, v: Value, newline: bool) -> Result<(), Stop> {
        let mut text = self.show(v)?;
        if newline {
            text.push(b'\n');
        }
        self.host.print(&text).map_err(|_| Stop::OutputClosed)
    }

    /// A new string of the text `${v}` shows.
    #[inline(always)]
    pub(super) fn text_shown(&mut self, v: Value) -> Result<Value, Stop> {
        let made = match v.view() {
            // As `show` writes them, without its list of what is left to show.
            View::Int(n) => Digits::of(n.into()).string(&mut self.heap),
            View::Float(f) => self.heap.string(&float::text(f)),
            View::Cell(cell) if self.heap.is(cell, Kind::BigInt) => {
                return int::string(&mut self.heap, v).map(Value::cell);
            }
            View::Nil
            | View::Bool(_)
            | View::EmptyArray
            | View::Func(_)
            | View::Cell(_)
            | View::Nullary(_)
            | View::Frozen(_) => {
                let text = self.show(v)?;
                self.heap.string(&text)
            }
        };
        Ok(Value::cell(made.map_err(fault)?))
    }

    /// The parts in `regs` of `frame`, joined in order.
    #[inline(always)]
    pub(super) fn concat(&mut self, frame: &[Value; WINDOW], regs: &[Reg]) -> Result<Value, Stop> {
        join(&mut self.heap, &self.code.types, values(frame, regs))
    }

    /// Put what is in `regs` behind `sole`, when that is in a box and there is room, and say
    /// whether it is there.
    pub(super) fn put_behind(
        &mut self,
        frame: &[Value; WINDOW],
        sole: Sole,
        regs: &[Reg],
    ) -> Result<bool, Stop> {
        let parts = values(frame, regs);
        put_behind(&mut self.heap, &self.code.types, sole, parts)
    }

    /// [`Self::callee`] of a value that is like most: where the function starts, and the value. It is
    /// `None`, and nothing has changed, for any other.
    #[inline(always)]
    pub(super) fn near_callee(
        &mut self,
        mut win: Window<'_>,
        callee: Arg<Reg>,
        argc: u32,
    ) -> Option<(usize, Value)> {
        let f = win.get(callee.reg);
        let Some(cell) = f.as_cell() else {
            let start = self.starts.get(f.as_func()?.index())?;
            return Some((start.pc(argc, false)?, f));
        };
        let func = self.heap.near_closure(cell)?;
        let pc = self.starts.get(func.index())?.pc(argc, true)?;
        if !callee.moved && !self.heap.count_up(cell) {
            return None;
        }
        win.handed(callee);
        Some((pc, f))
    }

    /// The function that the value in `callee` runs, and what a frame for it has in its
    /// closure register: that value, with the register's reference or one more, when the
    /// function keeps the closure it runs as.
    #[inline(never)]
    pub(super) fn callee(
        &mut self,
        mut win: Window<'_>,
        callee: Arg<Reg>,
        argc: usize,
    ) -> Result<(&'c Entry, Value), Stop> {
        let f = win.get(callee.reg);
        let func = match f.view() {
            View::Func(func) => func,
            View::Cell(cell) => match self.heap.closure_func(cell) {
                Some(func) => func,
                None => return Err(Stop::broken(Broken::NotAFunction(f.view()))),
            },
            v @ (View::Float(_)
            | View::Int(_)
            | View::Nil
            | View::Bool(_)
            | View::EmptyArray
            | View::Nullary(_)
            | View::Frozen(_)) => {
                return Err(Stop::broken(Broken::NotAFunction(v)));
            }
        };
        let entry = self.code.funcs.get(func);
        let entry = entry.ok_or_else(|| no_func(func))?;
        if entry.params != argc {
            return Err(wrong_arity(entry, argc));
        }
        let closure = if entry.closure.keeps() {
            win.pass(&mut self.heap, callee)?
        } else {
            if callee.moved {
                win.drop(&mut self.heap, Dead(callee.reg))?;
            }
            Value::NIL
        };
        Ok((entry, closure))
    }

    /// `start..end`.
    #[inline(never)]
    pub(super) fn range(&mut self, start: Value, end: Value) -> Result<Value, Stop> {
        let (start, end) = (self.range_end(start)?, self.range_end(end)?);
        array::range(&mut self.heap, start, end).map_err(fault)
    }

    /// Where `of[start..end]` is, when that range is inside the array.
    #[inline(always)]
    pub(super) fn span(
        &self,
        of: Value,
        start: Value,
        end: Value,
    ) -> Result<Option<Span>, BadProgram> {
        let of = self.seq(of)?;
        let (Some(from), Some(to)) = (self.position(start)?, self.position(end)?) else {
            return Ok(None);
        };
        let inside = from <= to && to as u64 <= of.len(&self.heap);
        Ok(inside.then_some(Span { of, from, to }))
    }

    /// `v` with one more reference, for when it goes somewhere new.
    #[inline]
    pub(super) fn share(&mut self, v: Value) -> Result<Value, DeadCell> {
        self.heap.own(v)
    }

    #[inline]
    pub(super) fn release(&mut self, v: Value) -> Result<(), DeadCell> {
        match v.as_cell() {
            Some(cell) => self.heap.release(cell),
            None => Ok(()),
        }
    }
}

/// The stop for a call that passes `entry` `argc` arguments, which is not how
/// many it takes.
#[cold]
#[inline(never)]
fn wrong_arity(entry: &Entry, argc: usize) -> Stop {
    Stop::broken(Broken::CallArity {
        func: entry.name.clone(),
        got: argc,
        want: entry.params,
    })
}

/// The stop for a function value that names no function of the program's.
#[cold]
#[inline(never)]
fn no_func(func: FuncIdx) -> Stop {
    Stop::missing(Missing::NoFunc(func))
}

/// That a binary of `bits` bits has `len` of them from bit `at`.
#[inline]
fn inside(at: u64, len: u64, bits: u64) -> Result<(), Stop> {
    match at.checked_add(len) {
        Some(end) if end <= bits => Ok(()),
        Some(_) | None => Err(Stop::broken(Broken::ReadPastEnd { at, len, bits })),
    }
}

#[cold]
#[inline(never)]
fn not_a_string(v: Value) -> Stop {
    Stop::broken(Broken::NotString(v.view()))
}

/// The stop for a binary operation on `v`, which is no binary.
#[cold]
#[inline(never)]
fn not_binary(v: Value) -> Stop {
    Stop::broken(Broken::NotBinary(v.view()))
}

/// The stop for an array operation on `v`, which is no array.
#[cold]
#[inline(never)]
pub(super) fn not_an_array(v: Value) -> BadProgram {
    Broken::NotAnArray(v.view()).into()
}

/// The stop for an array's cell that has no elements.
#[cold]
#[inline(never)]
pub(super) fn empty_cell() -> BadProgram {
    Broken::EmptyCell.into()
}

/// `x` shifted `count` bits, left (times 2^count, exactly) or right (divided
/// by 2^count, rounded down). A left shift past what an Int can hold is a
/// full heap. A right shift past every bit leaves 0 or -1, by `x`'s sign.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "an Int grows instead of overflowing, and its size is checked first"
)]
fn shift(
    x: num_bigint::BigInt,
    left: bool,
    count: &num_bigint::BigInt,
) -> Result<num_bigint::BigInt, Stop> {
    if x.sign() == Sign::NoSign {
        return Ok(x);
    }
    let Some(count) = count.to_u64() else {
        return if left {
            Err(Stop::HeapFull)
        } else {
            Ok(if x.sign() == Sign::Minus {
                (-1).into()
            } else {
                0.into()
            })
        };
    };
    if left {
        if x.bits().saturating_add(count) > bigint::MAX_BITS {
            return Err(Stop::HeapFull);
        }
        Ok(x << count)
    } else if count > x.bits() {
        Ok(if x.sign() == Sign::Minus {
            (-1).into()
        } else {
            0.into()
        })
    } else {
        Ok(x >> count)
    }
}

/// What is in `regs` of `frame`.
#[inline(always)]
fn values(frame: &[Value; WINDOW], regs: &[Reg]) -> impl Iterator<Item = Value> + Clone {
    let value = |r: &Reg| frame.get(usize::from(r.0)).copied().unwrap_or(Value::NIL);
    regs.iter().map(value)
}

/// Some elements that an array has: those from `from` up to `to`.
pub(super) struct Span {
    pub(super) of: Seq,
    pub(super) from: usize,
    pub(super) to: usize,
}

/// A `scarlet/json.Doc` taken apart into the binaries it holds, borrowed, and
/// the node it points at.
struct Doc {
    arena: Value,
    tape: Value,
    idx: usize,
}
