//! What becomes of each operand of a primitive operation, a built-in and a probe. This is
//! the one table of that: the pass that states counts and the checker both read it, and the
//! VM's tests hold every instruction to it.

use super::{PrimOp, ProbeOp};
use crate::intrinsic::Intrinsic;

/// What a place does with the value there.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Takes {
    /// Reads it. Nothing that comes of it holds the value.
    Looks,
    /// Reads it, and what comes of it may hold the value, or a window on it, with references
    /// of its own.
    Shares,
    /// Takes a reference over: it stores the value, changes it in place or gives it up.
    Keeps,
}

use Takes::{Keeps, Looks, Shares};

impl PrimOp {
    /// What operand `i` is there for.
    pub fn takes(self, i: usize) -> Takes {
        match self {
            PrimOp::IntAdd
            | PrimOp::IntSub
            | PrimOp::IntMul
            | PrimOp::IntDiv
            | PrimOp::IntRem
            | PrimOp::IntNeg
            | PrimOp::IntEq
            | PrimOp::IntNe
            | PrimOp::IntLt
            | PrimOp::IntLe
            | PrimOp::IntGt
            | PrimOp::IntGe
            | PrimOp::FloatAdd
            | PrimOp::FloatSub
            | PrimOp::FloatMul
            | PrimOp::FloatDiv
            | PrimOp::FloatRem
            | PrimOp::FloatNeg
            | PrimOp::FloatLt
            | PrimOp::FloatLe
            | PrimOp::FloatGt
            | PrimOp::FloatGe
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Not
            | PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Rem
            | PrimOp::Neg
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::MakeRange
            | PrimOp::ArrayLen
            | PrimOp::BinaryFromInt
            | PrimOp::BinaryFromString
            | PrimOp::BinaryBitSize
            | PrimOp::BinaryMatchPrefix
            | PrimOp::BinaryReadUtf8
            | PrimOp::BinaryReadInt => Looks,
            // A part that is read out has a reference of its own, and the value has none
            // more.
            PrimOp::TupleField(_) | PrimOp::Field(_) => Looks,
            // A string shows as itself.
            PrimOp::ToString => Shares,
            PrimOp::BinaryTake | PrimOp::BinaryView => first(i, Shares),
            // The others may go behind the first in its cell.
            PrimOp::StringConcat
            | PrimOp::StringConcatMany
            | PrimOp::BinaryConcatMany
            | PrimOp::BinaryAppendInt => first(i, Keeps),
            PrimOp::MakeTuple
            | PrimOp::MakeArray
            | PrimOp::ArrayPrepend
            | PrimOp::ArrayAppend
            | PrimOp::ArrayConcat => Keeps,
        }
    }
}

impl ProbeOp {
    /// What operand `i` is there for. What keeps one keeps it on a hit. A miss leaves each
    /// as it was.
    pub fn takes(self, i: usize) -> Takes {
        match self {
            ProbeOp::ArrayGet | ProbeOp::MapGet => Looks,
            ProbeOp::ArraySlice | ProbeOp::ArraySwap => first(i, Keeps),
            ProbeOp::ArraySet => match i {
                0 | 2 => Keeps,
                _ => Looks,
            },
            ProbeOp::ArrayUncons | ProbeOp::ArraySplit { .. } => Keeps,
        }
    }
}

impl Intrinsic {
    /// What operand `i` is there for. One that can wait for something looks at each, so it
    /// has changed no count when it is run again.
    pub fn takes(self, i: usize) -> Takes {
        match self {
            Intrinsic::MapSet => Keeps,
            Intrinsic::MapDelete | Intrinsic::BinaryAppend => first(i, Keeps),
            // A piece of a text or of a binary may be a window on it, and may be all of it.
            Intrinsic::StringSplit
            | Intrinsic::StringTrim
            | Intrinsic::StringToGraphemes
            | Intrinsic::StringReplace
            | Intrinsic::BinarySliceBits
            | Intrinsic::HttpParseHead
            | Intrinsic::HttpParseResponseHead
            | Intrinsic::HttpChunkDecode => first(i, Shares),
            // A socket holds the address it was connected to, and the name it was secured for.
            Intrinsic::NetConnect | Intrinsic::NetConnectUntil => first(i, Shares),
            Intrinsic::TlsHandshake | Intrinsic::TlsHandshakeUntil => match i {
                1 => Shares,
                _ => Looks,
            },
            // Of the array it makes, only the new elements are the value. The array that it
            // adds them to is always copied.
            Intrinsic::ArrayPushCopies => match i {
                1 => Shares,
                _ => Looks,
            },
            Intrinsic::Print
            | Intrinsic::Println
            | Intrinsic::StringInspect
            | Intrinsic::InternalStackDepth
            | Intrinsic::InternalCellsMade
            | Intrinsic::InternalStringsAppendedInPlace
            | Intrinsic::InternalLiveSubjects
            | Intrinsic::InternalBlockingThreads
            | Intrinsic::IoReadFile
            | Intrinsic::IoWriteFile
            | Intrinsic::NetListen
            | Intrinsic::NetAccept
            | Intrinsic::NetClose
            | Intrinsic::NetGive
            | Intrinsic::NetLocalAddr
            | Intrinsic::NetResolve
            | Intrinsic::NetResolveUntil
            | Intrinsic::AddressParse
            | Intrinsic::SocketRead
            | Intrinsic::SocketReadUntil
            | Intrinsic::SocketWrite
            | Intrinsic::SocketWriteParts
            | Intrinsic::SocketClose
            | Intrinsic::TlsRead
            | Intrinsic::TlsReadUntil
            | Intrinsic::TlsWrite
            | Intrinsic::TlsClose
            | Intrinsic::StringLength
            | Intrinsic::StringContains
            | Intrinsic::StringJoin
            | Intrinsic::StringConcat
            | Intrinsic::IntToString
            | Intrinsic::IntFromString
            | Intrinsic::IntBitwiseAnd
            | Intrinsic::IntBitwiseOr
            | Intrinsic::IntBitwiseXor
            | Intrinsic::IntBitwiseNot
            | Intrinsic::IntBitwiseShiftLeft
            | Intrinsic::IntBitwiseShiftRight
            | Intrinsic::ArrayLength
            | Intrinsic::BinaryFromString
            | Intrinsic::BinaryToString
            | Intrinsic::BinaryBitSize
            | Intrinsic::BinaryByteSize
            | Intrinsic::BinaryConcat
            | Intrinsic::BinaryIndexOf
            | Intrinsic::BinaryByteAt
            | Intrinsic::BinaryParseInt
            | Intrinsic::BinaryEqIgnoreAsciiCase
            | Intrinsic::BinaryToAsciiLower
            | Intrinsic::BinaryFromIntAscii
            | Intrinsic::HttpFraming
            | Intrinsic::HttpHeaderGet
            | Intrinsic::HttpHeaderHas
            | Intrinsic::HttpHeadersValid
            | Intrinsic::HttpSerializeHead
            | Intrinsic::FloatFloor
            | Intrinsic::FloatCeil
            | Intrinsic::FloatRound
            | Intrinsic::FloatTruncate
            | Intrinsic::FloatFromInt
            | Intrinsic::FloatFromDecimal
            | Intrinsic::FloatToString
            | Intrinsic::ProcessSleep
            | Intrinsic::TimeMonotonic
            | Intrinsic::TimeEpochMs
            | Intrinsic::CryptoRandomBytes
            | Intrinsic::CryptoSha1
            | Intrinsic::CryptoSha256
            | Intrinsic::CryptoSha512
            | Intrinsic::CryptoHmacSha256
            | Intrinsic::CryptoConstEq
            | Intrinsic::CryptoP256Verify
            | Intrinsic::CryptoEd25519Verify
            | Intrinsic::OsArgv
            | Intrinsic::OsEnv
            | Intrinsic::OsTerminalSize
            | Intrinsic::OsExit
            | Intrinsic::MapHas
            | Intrinsic::MapKeys
            | Intrinsic::MapValues
            | Intrinsic::MapSize
            | Intrinsic::MapNew
            | Intrinsic::MapToList
            | Intrinsic::JsonParseBinary
            | Intrinsic::JsonKind
            | Intrinsic::JsonLen
            | Intrinsic::JsonField
            | Intrinsic::JsonIndex
            | Intrinsic::JsonEntries
            | Intrinsic::JsonElements
            | Intrinsic::JsonString
            | Intrinsic::JsonInt
            | Intrinsic::JsonIntText
            | Intrinsic::JsonFloat
            | Intrinsic::JsonBool
            | Intrinsic::JsonEncode => Looks,
            // These are a `ProbeOp` in Core IR, and the VM runs no call of one.
            Intrinsic::ArraySet
            | Intrinsic::ArrayPut
            | Intrinsic::ArraySwap
            | Intrinsic::MapGet => Looks,
            // The VM runs none of these yet, and stops before it does anything.
            Intrinsic::PortSpawn
            | Intrinsic::PortRead
            | Intrinsic::PortReadUntil
            | Intrinsic::PortWrite
            | Intrinsic::PortWriteParts
            | Intrinsic::PortClose
            | Intrinsic::ProcessSpawn
            | Intrinsic::ProcessSpawnUnlinked
            | Intrinsic::ProcessKill
            | Intrinsic::ProcessSelf
            | Intrinsic::ProcessMonitor
            | Intrinsic::ProcessDemonitor
            | Intrinsic::ProcessSupervisor
            | Intrinsic::ProcessWorker
            | Intrinsic::ProcessFactory
            | Intrinsic::ProcessLookupOrStart
            | Intrinsic::ProcessLookup
            | Intrinsic::ProcessSupervised
            | Intrinsic::ProcessParent
            | Intrinsic::ProcessChildren
            | Intrinsic::ProcessCount
            | Intrinsic::ProcessInfo
            | Intrinsic::ProcessWatch
            | Intrinsic::ProcessUnwatch
            | Intrinsic::ProcessWorkerOnEach
            | Intrinsic::ProcessStartIn
            | Intrinsic::ProcessSubject
            | Intrinsic::ProcessSend
            | Intrinsic::ProcessSendUrgent
            | Intrinsic::ProcessReceive
            | Intrinsic::ProcessReceiveUntil
            | Intrinsic::WireEncode
            | Intrinsic::WireDecode => Looks,
        }
    }
}

/// `takes` for the first operand. The rest are looked at.
fn first(i: usize, takes: Takes) -> Takes {
    if i == 0 { takes } else { Looks }
}
