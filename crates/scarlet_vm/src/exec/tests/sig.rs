//! What every primitive operation, built-in and probe does with each of its operands, held
//! against what `scarlet_ir`'s table says.
//!
//! Each is called in a function of its own, as the compiler would write it, with each operand
//! given or not. Behind it the function calls one that stops, so the frame is there to be
//! looked at. An operand that was given is in its register no more, any other is there as it
//! was, and the whole heap is checked: each cell has as many references as its count says.

use std::cell::Cell as Switch;
use std::collections::{BTreeMap, BTreeSet};

use scarlet_ir::core_ir::{
    Atom, Callee, CoreBind, CoreExpr, CoreFn, Counted, LocalId, LoweredFn, Origin, PrimOp, ProbeOp,
    Program, Simplified, Takes, Use,
};
use scarlet_ir::rty::{RTy, Repr};

use super::*;
use crate::host::{
    Deadline, Handle, IoError, IpAddr, NetError, NoRandomness, OutputClosed, Received, SocketAddr,
    TlsError,
};

type Expr = CoreExpr<Counted>;

/// A host that can do everything, or nothing.
pub(super) struct Fake<'f> {
    fails: &'f Switch<bool>,
    /// Set by what a probe's miss prints.
    missed: &'f Switch<bool>,
    handles: u64,
    /// Everything printed.
    pub(super) printed: Vec<u8>,
    argv: Vec<String>,
    env: Vec<(String, String)>,
}

impl<'f> Fake<'f> {
    pub(super) fn new(fails: &'f Switch<bool>, missed: &'f Switch<bool>) -> Fake<'f> {
        Fake {
            fails,
            missed,
            handles: 0,
            printed: Vec::new(),
            argv: vec!["a".to_string()],
            env: vec![("k".to_string(), "v".to_string())],
        }
    }
}

impl Fake<'_> {
    fn or<T, E>(&self, ok: T, err: E) -> Result<T, E> {
        if self.fails.get() { Err(err) } else { Ok(ok) }
    }

    fn handle(&mut self) -> Handle {
        self.handles += 1;
        Handle(self.handles)
    }

    fn peer() -> SocketAddr {
        SocketAddr::new(IpAddr::V4(std::net::Ipv4Addr::LOCALHOST), 80)
    }
}

impl Host for Fake<'_> {
    fn argv(&self) -> &[String] {
        &self.argv
    }
    fn env(&self) -> &[(String, String)] {
        &self.env
    }
    fn print(&mut self, text: &[u8]) -> Result<(), OutputClosed> {
        self.missed.set(text == b"True\n");
        self.printed.extend(text);
        Ok(())
    }
    fn monotonic_ms(&self) -> u128 {
        1 << 70
    }
    fn epoch_ms(&self) -> i128 {
        -(1 << 70)
    }
    fn sleep_ms(&mut self, _: u64) {}
    fn random_bytes(&mut self, _: &mut [u8]) -> Result<(), NoRandomness> {
        self.or((), NoRandomness)
    }
    fn terminal_size(&self) -> Option<(u16, u16)> {
        (!self.fails.get()).then_some((80, 24))
    }
    fn read_file(&mut self, _: &[u8]) -> Result<Vec<u8>, IoError> {
        self.or(b"a file of some bytes".to_vec(), IoError::NotFound)
    }
    fn write_file(&mut self, _: &[u8], _: &[u8]) -> Result<(), IoError> {
        self.or((), IoError::Errno(5))
    }
    fn resolve(&mut self, _: &str, _: Option<Deadline>) -> Result<IpAddr, NetError> {
        self.or(Self::peer().ip(), NetError::TimedOut)
    }
    fn listen(&mut self, _: SocketAddr) -> Result<Handle, NetError> {
        let h = self.handle();
        self.or(h, NetError::AddrInUse)
    }
    fn accept(&mut self, _: Handle) -> Result<Option<(Handle, SocketAddr)>, NetError> {
        let h = self.handle();
        self.or(Some((h, Self::peer())), NetError::Errno(1))
    }
    fn local_addr(&mut self, _: Handle) -> Result<SocketAddr, NetError> {
        self.or(Self::peer(), NetError::NotConnected)
    }
    fn connect(&mut self, _: SocketAddr, _: Option<Deadline>) -> Result<Handle, NetError> {
        let h = self.handle();
        self.or(h, NetError::ConnectionRefused)
    }
    fn read(&mut self, _: Handle, _: usize, _: Option<Deadline>) -> Result<Received, NetError> {
        self.or(Received::Data(vec![7; 20]), NetError::ConnectionReset)
    }
    fn write(&mut self, _: Handle, _: &[&[u8]]) -> Result<(), NetError> {
        self.or((), NetError::BrokenPipe)
    }
    fn close(&mut self, _: Handle) -> Result<(), NetError> {
        self.or((), NetError::NotConnected)
    }
    fn tls_handshake(
        &mut self,
        _: Handle,
        _: &str,
        _: Option<Deadline>,
    ) -> Result<Handle, TlsError> {
        let h = self.handle();
        self.or(h, TlsError::Transport(NetError::TimedOut))
    }
    fn tls_read(&mut self, _: Handle, _: usize, _: Option<Deadline>) -> Result<Received, TlsError> {
        self.or(Received::Closed, TlsError::ProtocolError)
    }
    fn tls_write(&mut self, _: Handle, _: &[u8]) -> Result<(), TlsError> {
        self.or((), TlsError::HandshakeFailed)
    }
    fn tls_close(&mut self, _: Handle) -> Result<(), TlsError> {
        self.or((), TlsError::BadCertificate)
    }
    fn release(&mut self, _: Handle) {}
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum Op {
    Prim(PrimOp),
    Built(Intrinsic),
    /// A probe that has so many places for what it finds.
    Probe(ProbeOp, usize),
}

impl Op {
    fn takes(self, i: usize) -> Takes {
        match self {
            Op::Prim(op) => op.takes(i),
            Op::Built(op) => op.takes(i),
            Op::Probe(op, _) => op.takes(i),
        }
    }

    fn name(self) -> String {
        let name = match self {
            Op::Prim(op) => format!("{op:?}"),
            Op::Built(op) => format!("{op:?}"),
            Op::Probe(op, _) => format!("{op:?}"),
        };
        name.split(['(', ' ']).next().expect("a name").to_string()
    }
}

/// The values that the operands are made of, as Scarlet says them. Each is a new one wherever
/// it is named, and `n` is 7.
const VALUES: &[(&str, &str)] = &[
    ("int", "n"),
    ("zero", "n - 7"),
    ("two", "n - 5"),
    ("less", "n - 8"),
    ("eight", "n + 1"),
    ("many", "n * 12"),
    ("big", "n * 4611686018427387904 * 4611686018427387904 + n"),
    ("minus", "0 - n * 4611686018427387904 * 4611686018427387904"),
    ("float", "float::from_int(n) / 2.0"),
    ("huge", "float::from_int(n * 1000000000000) * 1000000000.0"),
    ("yes", "n == 7"),
    ("string", "\"  some text, of ${n} words  \""),
    ("word", "\"word${n}\""),
    ("seven", "\"${n}\""),
    ("comma", "\",${n - n}\""),
    ("name", "\"host${n}.example\""),
    ("ip", "\"127.0.0.${n}\""),
    (
        "binary",
        "binary::from_string(\"some bytes, ${n} of them\")",
    ),
    ("digits", "binary::from_string(\"${n}123\")"),
    ("bits", "<<n:size(13)>>"),
    (
        "chunk",
        "binary::from_string(\"${n - 2}\\r\\nhello\\r\\n0\\r\\nA: b\\r\\n\\r\\n\")",
    ),
    (
        "request",
        "binary::from_string(\"GET / HTTP/1.1\\r\\nHost: a${n}\\r\\n\\r\\n\")",
    ),
    (
        "response",
        "binary::from_string(\"HTTP/1.1 200 OK\\r\\nA: b${n}\\r\\n\\r\\n\")",
    ),
    ("array", "[\"a${n}\", \"b${n}\", \"c${n}\"]"),
    ("one", "[\"a${n}\"]"),
    ("empty", "array::filter([n], fn(x) x != 7)"),
    ("ints", "[n * 4611686018427387904 * 4611686018427387904, n]"),
    ("range", "0..n"),
    ("tree", "array::map(0..n * 10, fn(i) \"e${i}\")"),
    (
        "binaries",
        "[binary::from_string(\"x${n}\"), <<n:size(16)>>]",
    ),
    (
        "map",
        "map::set(map::set(map::new(), \"k${n}\", \"v${n}\"), \"l${n}\", \"w${n}\")",
    ),
    ("key", "\"k${n}\""),
    ("pair", "(\"p${n}\", \"q${n}\")"),
    ("some", "Some(\"s${n}\")"),
    ("function", "fn(x Int) x + n"),
    (
        "doc",
        "doc(\"{\\\"a\\\": [1, 2.5, true, \\\"t${n}\\\"], \\\"b\\\": ${n}}\")",
    ),
    ("docs", "doc(\"[${n}, 2]\")"),
    ("doct", "doc(\"\\\"text${n}\\\"\")"),
    ("doci", "doc(\"${n}\")"),
    ("docf", "doc(\"${n}.5\")"),
    ("docb", "doc(if n == 7 { \"true\" } else { \"1\" })"),
    (
        "json",
        "json::List([json::Str(\"j${n}\"), json::Integer(n)])",
    ),
    ("source", "binary::from_string(\"[${n}]\")"),
    ("badjson", "binary::from_string(\"[${n}\")"),
    (
        "headers",
        "[headers::Header(binary::from_string(\"Content-Length\"), binary::from_string(\"${n}\"))]",
    ),
    (
        "header",
        "binary::from_string(array::fold(0..n - 6, \"content-length\", fn(s, _) s))",
    ),
    ("address", "addr(n)"),
    ("server", "server(n)"),
    ("socket", "sock(n)"),
    ("tls", "secured(n)"),
    ("dec", "if n == 7 { binary::Dec } else { binary::Hex }"),
    ("hex", "if n == 7 { binary::Hex } else { binary::Dec }"),
];

const SOURCE: &str = "import scarlet/array\n\
    import scarlet/binary\n\
    import scarlet/float\n\
    import scarlet/io\n\
    import scarlet/json\n\
    import scarlet/map\n\
    import scarlet/net\n\
    import scarlet/net/address\n\
    import scarlet/net/socket\n\
    import scarlet/net/tls\n\
    import scarlet/http/h1\n\
    import scarlet/http/headers\n\
    fn doc(text String) json::Doc {\n\
    \tmatch json::parse(text) {\n\t\tOk(d) -> d\n\t\tErr(_) -> doc(text)\n\t}\n}\n\
    fn addr(n Int) address::SocketAddress {\n\
    \tmatch address::parse(\"127.0.0.${n}\") {\n\
    \t\tOk(ip) -> match address::socket_address(ip, 80) {\n\
    \t\t\tOk(a) -> a\n\t\t\tErr(_) -> addr(n)\n\t\t}\n\
    \t\tErr(_) -> addr(n)\n\t}\n}\n\
    fn server(n Int) net::Server {\n\
    \tmatch net::listen_addr(addr(n)) {\n\t\tOk(s) -> s\n\t\tErr(_) -> server(n)\n\t}\n}\n\
    fn sock(n Int) socket::Socket {\n\
    \tmatch net::connect_addr(addr(n)) {\n\t\tOk(s) -> s\n\t\tErr(_) -> sock(n)\n\t}\n}\n\
    fn secured(n Int) tls::TlsSocket {\n\
    \tmatch tls::handshake(sock(n), \"host${n}\") {\n\t\tOk(s) -> s\n\t\tErr(_) -> secured(n)\n\t}\n}\n\
    fn uses(a Bool) Int {\n\
    \tif a { match h1::parse_request(<<>>, 0) {\n\t\t_ -> 1\n\t} } else {\n\
    \t\tmatch io::read_file(\"x\") {\n\t\t\tOk(_) -> 1\n\t\t\tErr(_) -> 2\n\t\t}\n\t}\n}\n";

/// Every operation, with operands for each way it goes.
fn rows() -> Vec<(Op, Vec<Vec<&'static str>>)> {
    use Intrinsic as I;
    use PrimOp as P;
    let mut rows: Vec<(Op, Vec<Vec<&'static str>>)> = Vec::new();
    let mut add = |op: Op, all: &[&[&'static str]]| {
        rows.push((op, all.iter().map(|one| one.to_vec()).collect()));
    };
    let ints: &[&[&str]] = &[
        &["big", "minus"],
        &["int", "two"],
        &["big", "two"],
        &["int", "big"],
    ];
    for op in [
        P::IntAdd,
        P::IntSub,
        P::IntMul,
        P::IntDiv,
        P::IntRem,
        P::IntEq,
        P::IntNe,
        P::IntLt,
        P::IntLe,
        P::IntGt,
        P::IntGe,
        P::Sub,
        P::Mul,
        P::Div,
        P::Rem,
        P::Lt,
        P::Le,
        P::Gt,
        P::Ge,
    ] {
        add(Op::Prim(op), ints);
    }
    add(
        Op::Prim(P::Add),
        &[&["big", "minus"], &["string", "word"], &["float", "huge"]],
    );
    let floats: &[&[&str]] = &[&["float", "huge"]];
    for op in [
        P::FloatAdd,
        P::FloatSub,
        P::FloatMul,
        P::FloatDiv,
        P::FloatRem,
        P::FloatLt,
        P::FloatLe,
        P::FloatGt,
        P::FloatGe,
    ] {
        add(Op::Prim(op), floats);
    }
    for op in [P::IntNeg, P::Neg] {
        add(Op::Prim(op), &[&["big"], &["int"]]);
    }
    add(Op::Prim(P::FloatNeg), &[&["float"]]);
    add(Op::Prim(P::Not), &[&["yes"]]);
    for op in [P::Eq, P::Ne] {
        add(
            Op::Prim(op),
            &[
                &["string", "word"],
                &["array", "array"],
                &["map", "map"],
                &["pair", "some"],
            ],
        );
    }
    add(
        Op::Prim(P::StringConcat),
        &[&["string", "word"], &["word", "string"]],
    );
    add(
        Op::Prim(P::StringConcatMany),
        &[&["string", "big", "word"], &["word", "word"], &["big"]],
    );
    add(
        Op::Prim(P::ToString),
        &[&["string"], &["array"], &["big"], &["map"]],
    );
    add(
        Op::Prim(P::MakeTuple),
        &[
            &[],
            &["string"],
            &["string", "big"],
            &["string", "big", "array"],
            &["word"; 4],
        ],
    );
    add(Op::Prim(P::TupleField(1)), &[&["pair"]]);
    add(Op::Prim(P::Field(0)), &[&["some"], &["socket"]]);
    add(
        Op::Prim(P::MakeArray),
        &[&["string"], &["word", "word", "word", "word"]],
    );
    add(Op::Prim(P::MakeRange), &[&["zero", "int"]]);
    let pushed: &[&[&str]] = &[
        &["word", "array"],
        &["word", "word", "array"],
        &["word", "tree"],
        &["word", "word", "tree"],
        &["word", "empty"],
        &["big", "range"],
    ];
    add(Op::Prim(P::ArrayPrepend), pushed);
    let behind: &[&[&str]] = &[
        &["array", "word"],
        &["array", "word", "word"],
        &["tree", "word"],
        &["tree", "word", "word"],
        &["empty", "word"],
        &["range", "big"],
    ];
    add(Op::Prim(P::ArrayAppend), behind);
    add(
        Op::Prim(P::ArrayConcat),
        &[
            &["array", "array"],
            &["tree", "array"],
            &["array", "tree"],
            &["tree", "tree"],
            &["range", "ints"],
            &["empty", "tree"],
            &["array", "empty"],
        ],
    );
    add(Op::Prim(P::ArrayLen), &[&["array"], &["tree"], &["range"]]);
    add(
        Op::Prim(P::BinaryFromInt),
        &[&["big", "eight"], &["int", "many"]],
    );
    add(
        Op::Prim(P::BinaryTake),
        &[&["binary", "eight"], &["binary", "many"], &["bits", "two"]],
    );
    add(Op::Prim(P::BinaryFromString), &[&["string"]]);
    add(
        Op::Prim(P::BinaryConcatMany),
        &[
            &["binary", "bits"],
            &["binary"],
            &["binary", "bits", "digits"],
            &["bits", "binary"],
        ],
    );
    add(
        Op::Prim(P::BinaryAppendInt),
        &[
            &["binary", "int", "eight"],
            &["binary", "big", "many"],
            &["bits", "int", "two"],
        ],
    );
    add(Op::Prim(P::BinaryBitSize), &[&["binary"], &["bits"]]);
    add(
        Op::Prim(P::BinaryView),
        &[
            &["binary", "zero", "eight"],
            &["binary", "eight", "eight"],
            &["binary", "two", "two"],
        ],
    );
    add(
        Op::Prim(P::BinaryMatchPrefix),
        &[&["binary", "zero", "bits"], &["binary", "eight", "binary"]],
    );
    add(
        Op::Prim(P::BinaryReadUtf8),
        &[&["binary", "zero"], &["binary", "many"]],
    );
    add(
        Op::Prim(P::BinaryReadInt),
        &[&["binary", "zero", "eight"], &["binary", "two", "many"]],
    );

    let mut built = |op: I, all: &[&[&'static str]]| add(Op::Built(op), all);
    built(I::Print, &[&["string"], &["array"]]);
    built(I::Println, &[&["big"], &["map"]]);
    built(I::StringInspect, &[&["string"], &["pair"]]);
    for op in [
        I::InternalStackDepth,
        I::InternalCellsMade,
        I::InternalStringsAppendedInPlace,
        I::TimeMonotonic,
        I::TimeEpochMs,
        I::OsArgv,
        I::OsEnv,
        I::OsTerminalSize,
        I::MapNew,
    ] {
        built(op, &[&[]]);
    }
    built(I::IoReadFile, &[&["name"]]);
    built(I::IoWriteFile, &[&["name", "binary"], &["name", "bits"]]);
    built(I::NetListen, &[&["address"]]);
    for op in [I::NetAccept, I::NetClose, I::NetLocalAddr] {
        built(op, &[&["server"]]);
    }
    built(I::NetConnect, &[&["address"]]);
    built(I::NetConnectUntil, &[&["address", "big"]]);
    built(I::NetResolve, &[&["name"]]);
    built(I::NetResolveUntil, &[&["name", "big"]]);
    built(I::AddressParse, &[&["ip"], &["word"]]);
    built(I::SocketRead, &[&["socket", "big"]]);
    built(I::SocketReadUntil, &[&["socket", "int", "big"]]);
    built(
        I::SocketWrite,
        &[&["socket", "binary"], &["socket", "bits"]],
    );
    built(I::SocketWriteParts, &[&["socket", "binaries"]]);
    built(I::SocketClose, &[&["socket"]]);
    built(I::TlsHandshake, &[&["socket", "name"]]);
    built(I::TlsHandshakeUntil, &[&["socket", "name", "big"]]);
    built(I::TlsRead, &[&["tls", "int"]]);
    built(I::TlsReadUntil, &[&["tls", "int", "big"]]);
    built(I::TlsWrite, &[&["tls", "binary"], &["tls", "bits"]]);
    built(I::TlsClose, &[&["tls"]]);
    built(
        I::StringSplit,
        &[&["string", "comma"], &["string", "word"], &["word", "word"]],
    );
    built(I::StringLength, &[&["string"]]);
    built(
        I::StringContains,
        &[&["string", "comma"], &["word", "seven"]],
    );
    built(I::StringTrim, &[&["string"], &["word"]]);
    built(
        I::StringReplace,
        &[&["string", "seven", "word"], &["word", "comma", "string"]],
    );
    built(I::StringJoin, &[&["array", "comma"], &["one", "comma"]]);
    built(I::StringConcat, &[&["array"], &["one"], &["tree"]]);
    built(I::StringToGraphemes, &[&["string"], &["seven"]]);
    built(I::IntToString, &[&["big"], &["int"]]);
    built(I::IntFromString, &[&["seven"], &["word"]]);
    for op in [I::IntBitwiseAnd, I::IntBitwiseOr, I::IntBitwiseXor] {
        built(op, &[&["big", "minus"], &["int", "two"]]);
    }
    built(I::IntBitwiseNot, &[&["big"], &["int"]]);
    for op in [I::IntBitwiseShiftLeft, I::IntBitwiseShiftRight] {
        built(op, &[&["big", "int"], &["int", "many"]]);
    }
    built(I::ArrayLength, &[&["array"], &["tree"]]);
    built(
        I::ArrayPushCopies,
        &[
            &["array", "word", "two"],
            &["tree", "word", "many"],
            &["array", "word", "zero"],
            &["tree", "word", "zero"],
            &["range", "big", "two"],
            &["empty", "word", "less"],
        ],
    );
    built(I::BinaryFromString, &[&["string"]]);
    built(I::BinaryToString, &[&["binary"], &["bits"]]);
    built(I::BinaryBitSize, &[&["binary"]]);
    built(I::BinaryByteSize, &[&["bits"]]);
    built(
        I::BinarySliceBits,
        &[
            &["binary", "zero", "eight"],
            &["binary", "two", "two"],
            &["bits", "less", "int"],
        ],
    );
    built(I::BinaryAppend, &[&["binary", "bits"], &["bits", "binary"]]);
    built(I::BinaryConcat, &[&["binaries"]]);
    built(
        I::BinaryIndexOf,
        &[&["binary", "bits", "zero"], &["binary", "digits", "big"]],
    );
    built(I::BinaryByteAt, &[&["binary", "two"], &["bits", "many"]]);
    built(I::BinaryParseInt, &[&["digits", "dec"], &["binary", "hex"]]);
    built(
        I::BinaryEqIgnoreAsciiCase,
        &[&["binary", "binary"], &["binary", "bits"]],
    );
    built(I::BinaryToAsciiLower, &[&["binary"]]);
    built(I::BinaryFromIntAscii, &[&["big", "hex"], &["int", "dec"]]);
    built(
        I::HttpParseHead,
        &[
            &["request", "zero"],
            &["binary", "zero"],
            &["request", "many"],
        ],
    );
    built(
        I::HttpParseResponseHead,
        &[&["response", "zero"], &["binary", "zero"]],
    );
    built(I::HttpFraming, &[&["headers"]]);
    built(
        I::HttpChunkDecode,
        &[&["chunk", "zero", "big"], &["binary", "zero", "int"]],
    );
    built(
        I::HttpHeaderGet,
        &[&["headers", "header"], &["headers", "binary"]],
    );
    built(I::HttpHeaderHas, &[&["headers", "header"]]);
    built(I::HttpHeadersValid, &[&["headers"]]);
    built(I::HttpSerializeHead, &[&["big", "binary", "headers"]]);
    for op in [
        I::FloatFloor,
        I::FloatCeil,
        I::FloatRound,
        I::FloatTruncate,
        I::FloatToString,
    ] {
        built(op, &[&["float"], &["huge"]]);
    }
    built(I::FloatFromInt, &[&["big"], &["int"]]);
    built(I::FloatFromDecimal, &[&["big", "int"], &["int", "big"]]);
    built(I::ProcessSleep, &[&["big"], &["int"]]);
    built(I::CryptoRandomBytes, &[&["many"], &["big"]]);
    for op in [I::CryptoSha1, I::CryptoSha256, I::CryptoSha512] {
        built(op, &[&["binary"], &["bits"]]);
    }
    built(
        I::CryptoHmacSha256,
        &[&["binary", "digits"], &["bits", "binary"]],
    );
    built(I::CryptoConstEq, &[&["binary", "binary"]]);
    built(I::CryptoP256Verify, &[&["binary", "digits", "bits"]]);
    built(I::CryptoEd25519Verify, &[&["binary", "digits", "binary"]]);
    for op in [I::MapKeys, I::MapValues, I::MapSize, I::MapToList] {
        built(op, &[&["map"]]);
    }
    built(I::MapHas, &[&["map", "key"], &["map", "word"]]);
    built(
        I::MapSet,
        &[&["map", "key", "string"], &["map", "word", "big"]],
    );
    built(I::MapDelete, &[&["map", "key"], &["map", "word"]]);
    built(I::JsonParseBinary, &[&["source"], &["badjson"], &["bits"]]);
    for op in [I::JsonKind, I::JsonLen, I::JsonEntries, I::JsonElements] {
        built(op, &[&["doc"], &["docs"]]);
    }
    built(I::JsonField, &[&["doc", "word"], &["doc", "comma"]]);
    built(I::JsonIndex, &[&["docs", "zero"], &["docs", "big"]]);
    built(I::JsonString, &[&["doct"], &["doc"]]);
    built(I::JsonInt, &[&["doci"], &["doc"]]);
    built(I::JsonIntText, &[&["doci"], &["doc"]]);
    built(I::JsonFloat, &[&["docf"], &["doc"]]);
    built(I::JsonBool, &[&["docb"], &["doc"]]);
    built(I::JsonEncode, &[&["json"]]);

    let arrays = ["array", "tree", "range", "one", "empty"];
    for xs in arrays {
        add(
            Op::Probe(ProbeOp::ArrayGet, 1),
            &[&[xs, "zero"], &[xs, "big"], &[xs, "many"]],
        );
        add(
            Op::Probe(ProbeOp::ArraySlice, 1),
            &[
                &[xs, "zero", "two"],
                &[xs, "zero", "zero"],
                &[xs, "two", "big"],
            ],
        );
        add(
            Op::Probe(ProbeOp::ArraySet, 1),
            &[
                &[xs, "zero", "big"],
                &[xs, "less", "word"],
                &[xs, "two", "string"],
            ],
        );
        add(
            Op::Probe(ProbeOp::ArraySwap, 1),
            &[
                &[xs, "zero", "two"],
                &[xs, "two", "two"],
                &[xs, "zero", "less"],
                &[xs, "big", "zero"],
            ],
        );
        add(Op::Probe(ProbeOp::ArrayUncons, 2), &[&[xs]]);
        for (len, more, from, binds) in [
            (3, false, 0, 3),
            (2, true, 0, 3),
            (1, true, 1, 1),
            (1, false, 0, 1),
            (0, true, 0, 1),
            (7, false, 5, 2),
        ] {
            add(
                Op::Probe(ProbeOp::ArraySplit { len, more, from }, binds),
                &[&[xs]],
            );
        }
    }
    add(
        Op::Probe(ProbeOp::MapGet, 1),
        &[&["map", "key"], &["map", "word"]],
    );
    rows
}

/// One call of one operation.
struct Case {
    op: Op,
    operands: Vec<&'static str>,
    /// Which of its operands are given.
    given: Vec<bool>,
    /// Which of the places for what a probe finds are there.
    binds: Vec<bool>,
}

struct Types {
    /// A variable, and a type with no cells.
    var: RTy,
    word: RTy,
}

/// The function that does it. Behind it, or on either side of it, the function stops when
/// its last parameter says so.
fn function(case: &Case, types: &Types, stop: FuncIdx) -> CoreFn<Counted> {
    let n = u32::try_from(case.operands.len()).expect("a few");
    let bind = |id, ty| CoreBind::new(LocalId(id), ty);
    let give = |id| Use::give(LocalId(id));
    let mut params: Vec<CoreBind> = (0..n).map(|i| bind(i, types.var)).collect();
    params.push(bind(n, types.word));
    let args: Vec<Use> = (0..n)
        .zip(&case.given)
        .map(|(i, given)| match (case.op.takes(i as usize), given) {
            (Takes::Keeps, true) => give(i),
            (Takes::Keeps, false) => Use::copy(LocalId(i)),
            // A probe only lends those.
            (Takes::Looks | Takes::Shares, true) if !matches!(case.op, Op::Probe(..)) => give(i),
            (Takes::Looks | Takes::Shares, _) => Use::lend(LocalId(i)),
        })
        .collect();
    let left = |given: bool| -> Vec<u32> {
        let held = |i: &u32| {
            let ends = case.given[*i as usize] && args[*i as usize] == give(*i);
            !(given && ends)
        };
        (0..n).filter(held).collect()
    };
    let mut next = n;
    let mut fresh = || {
        next += 1;
        next
    };
    // Hand what was made on to the function that stops, or put it in a tuple with all that
    // the function still holds, for that to be what it holds here.
    let mut ends = |made: &[u32], left: Vec<u32>| -> Expr {
        let args = match made.first() {
            Some(first) => vec![give(*first)],
            None => vec![give(n)],
        };
        let stopped = CoreExpr::Let {
            bind: bind(fresh(), types.var),
            rhs: Atom::Call {
                callee: Callee::Known(stop),
                args,
            },
            body: Box::new(CoreExpr::NoArm),
        };
        let all = fresh();
        let tuple = CoreExpr::Let {
            bind: bind(all, types.var),
            rhs: Atom::PrimOp {
                op: PrimOp::MakeTuple,
                args: made
                    .iter()
                    .chain(&left)
                    .chain([&n])
                    .map(|id| give(*id))
                    .collect(),
            },
            body: Box::new(CoreExpr::Ret(give(all))),
        };
        CoreExpr::If {
            cond: Use::lend(LocalId(n)),
            then: Box::new(stopped),
            els: Box::new(tuple),
        }
    };
    let body = match case.op {
        Op::Prim(_) | Op::Built(_) => {
            let rhs = match case.op {
                Op::Prim(op) => Atom::PrimOp {
                    op,
                    args: args.clone(),
                },
                Op::Built(intrinsic) => Atom::Intrinsic {
                    intrinsic,
                    args: args.clone(),
                },
                Op::Probe(..) => unreachable!("it is no probe"),
            };
            let r = 1000;
            CoreExpr::Let {
                bind: bind(r, types.var),
                rhs,
                body: Box::new(ends(&[r], left(true))),
            }
        }
        Op::Probe(op, _) => {
            let made = |i: usize| 1000 + u32::try_from(i).expect("a few");
            let binds: Vec<Option<CoreBind>> = case
                .binds
                .iter()
                .enumerate()
                .map(|(i, there)| there.then(|| bind(made(i), types.var)))
                .collect();
            let found: Vec<u32> = binds.iter().flatten().map(|b| b.id.0).collect();
            CoreExpr::Probe {
                op,
                args: args.clone(),
                hit: Box::new(ends(&found, left(true))),
                miss: Box::new(CoreExpr::Let {
                    bind: bind(999, types.word),
                    rhs: Atom::Intrinsic {
                        intrinsic: Intrinsic::Println,
                        args: vec![Use::lend(LocalId(n))],
                    },
                    body: Box::new(ends(&[], left(false))),
                }),
                binds,
            }
        }
    };
    CoreFn {
        params,
        body,
        ret_ty: types.var,
        results: scarlet_ir::core_ir::Results::One,
    }
}

fn named(name: String, core: CoreFn<Counted>) -> LoweredFn {
    LoweredFn {
        module: "test".to_string(),
        name,
        core,
        simplified: Simplified::default(),
        holds: BTreeSet::new(),
        origin: Origin::Source,
        within: Default::default(),
        borrows: None,
    }
}

/// Every way that the rows may be called.
fn cases() -> Vec<Case> {
    let mut cases = Vec::new();
    for (op, rows) in rows() {
        for operands in rows {
            let n = operands.len();
            let places = match op {
                Op::Prim(_) | Op::Built(_) => 0,
                Op::Probe(_, places) => places,
            };
            for bits in 0..1usize << n {
                // Every place, none, and the first left out.
                let mut binds = vec![vec![true; places]];
                // The compiler makes a write that nothing reads a test of the index.
                if places > 0 && !matches!(op, Op::Probe(ProbeOp::ArraySet, _)) {
                    binds.push(vec![false; places]);
                    binds.push((0..places).map(|i| i > 0).collect());
                }
                for binds in binds {
                    cases.push(Case {
                        op,
                        operands: operands.clone(),
                        given: (0..n).map(|i| bits >> i & 1 == 1).collect(),
                        binds,
                    });
                }
            }
        }
    }
    cases
}

#[test]
fn every_operation_does_to_its_operands_what_the_table_says() {
    let mut src = SOURCE.to_string();
    for (name, value) in VALUES {
        src.push_str(&format!("fn make_{name}(n Int) {{ {value} }}\n"));
    }
    src.push_str("pub fn main() {\n\tprintln(uses(True))\n");
    for (name, _) in VALUES {
        src.push_str(&format!("\tprintln(make_{name}(uses(True) + 6))\n"));
    }
    src.push_str("}\n");
    let compiled = scarlet_core::compile::compile_text(&src, None);
    assert!(compiled.success(), "{:?}", compiled.diagnostics());
    let mut program: Program = compiled.into_runnable().expect("it is clean");
    let makers: BTreeMap<&str, FuncIdx> = VALUES
        .iter()
        .map(|(name, _)| {
            let of = format!("make_{name}");
            let mut all = (&program.fns).into_iter().zip(0..);
            let found = all.find(|(f, _)| f.name == of);
            (*name, FuncIdx(found.unwrap_or_else(|| panic!("{of}")).1))
        })
        .collect();
    let mut all = (0..)
        .map(RTy)
        .take_while(|ty| program.pool.repr(*ty).is_ok());
    let var = all
        .clone()
        .find(|ty| program.pool.var(*ty).expect("a type").is_some());
    let word = all.find(|ty| program.pool.repr(*ty) == Ok(Repr::Word));
    let types = Types {
        var: var.expect("a variable"),
        word: word.expect("a type with no cells"),
    };
    let stop = program.fns.next_idx().expect("room");
    let stops = CoreFn {
        params: vec![CoreBind::new(LocalId(0), types.var)],
        body: CoreExpr::NoArm,
        ret_ty: types.var,
        results: scarlet_ir::core_ir::Results::One,
    };
    program
        .fns
        .push(named("stops".to_string(), stops))
        .expect("room");
    let cases = cases();
    let first = program.fns.next_idx().expect("room");
    for (i, case) in cases.iter().enumerate() {
        let core = function(case, &types, stop);
        program
            .fns
            .push(named(format!("case{i}"), core))
            .expect("room");
    }
    let verified = crate::checked(&program).unwrap_or_else(|why| panic!("{why:?}"));
    let code = crate::code::load(verified, Audit::Never).expect("it loads");
    for (case, i) in cases.iter().zip(first.0..) {
        takes_what_it_keeps(&code, case, FuncIdx(i));
    }
    let shared = run_each(&code, &cases, &makers, first);

    // Each row that says its result may hold an operand has one that does.
    let mut want = BTreeSet::new();
    for case in &cases {
        let n = case.operands.len();
        for i in 0..n {
            if case.op.takes(i) == Takes::Shares {
                want.insert((case.op.name(), i));
            }
        }
    }
    assert_eq!(shared, want);
    all_are_listed(&cases);
}

/// The instruction takes an operand that is given to a place that keeps it. Any other that is
/// given has a drop behind the instruction, or is in the register of what it makes.
fn takes_what_it_keeps(code: &Checked, case: &Case, at: FuncIdx) {
    // A probe that nothing is wanted of only looks whether it hits.
    if matches!(case.op, Op::Probe(..)) && !case.binds.contains(&true) {
        return;
    }
    let func = code.funcs.get(at).expect("a function");
    let all = &code.ins[func.pc.index()..func.end.index()];
    // What is kept and stays is put in a register of its own for that.
    let first = all.iter().position(|ins| !matches!(ins, Ins::Move { .. }));
    let first = first.expect("it does something");
    let mut roles = Vec::new();
    all[first].operands(&code.lists, &mut |r, role| {
        roles.push((r, format!("{role:?}")))
    });
    let mut dropped = Vec::new();
    for ins in &all[first + 1..] {
        ins.operands(&code.lists, &mut |r, role| {
            if format!("{role:?}") == "Drop" {
                dropped.push(r);
            }
        });
    }
    let n = case.operands.len();
    for k in 0..n {
        let reg = Reg(FIRST.0 + u8::try_from(k).expect("a few"));
        let is = |want: &str| roles.iter().any(|(r, role)| *r == reg && role == want);
        let taken = is("Take") || is("Pass { moved: true }");
        let (dropped, over) = (dropped.contains(&reg), is("Write { over: true }"));
        let keeps = case.op.takes(k) == Takes::Keeps;
        let given = case.given[k] && (keeps || !matches!(case.op, Op::Probe(..)));
        let what = format!("{:?} {:?} {:?} {k}", all[first], case.op, case.given);
        assert_eq!(taken || dropped || over, given, "{what}");
        assert!(if keeps { !dropped } else { !taken }, "{what}");
    }
}

/// Run every case, and give the operands that a result was seen to hold.
fn run_each(
    code: &Checked,
    cases: &[Case],
    makers: &BTreeMap<&str, FuncIdx>,
    first: FuncIdx,
) -> BTreeSet<(String, usize)> {
    let (mut shared, mut ways) = (BTreeSet::new(), BTreeSet::new());
    for (case, i) in cases.iter().zip(0u32..) {
        for fails in [false, true] {
            let (switch, missed) = (Switch::new(false), Switch::new(false));
            let mut host = Fake::new(&switch, &missed);
            let what = format!(
                "{:?}{:?} {:?} {:?}",
                case.op, case.operands, case.given, case.binds
            );
            let mut m = Machine::new(code, &mut host);
            let mut values = Vec::new();
            for name in &case.operands {
                let make = code.funcs.get(makers[name]).expect("a function");
                let v = m.calls(make, &[Value::int(7).expect("small")]);
                values.push(v.unwrap_or_else(|why| panic!("{name}: {why:?}")));
            }
            let alone: Vec<Option<Cell>> = values
                .iter()
                .map(|v| v.as_cell().filter(|c| m.rest.heap.unique(*c) == Ok(true)))
                .collect();
            switch.set(fails);
            let func = code.funcs.get(FuncIdx(first.0 + i)).expect("a function");
            let mut args = values.clone();
            args.push(Value::bool(true));
            let got = m.calls(func, &args);
            assert!(
                matches!(&got, Err(stop) if *stop == Stop::broken(Broken::NoArm)),
                "{what}: {got:?}"
            );
            // Only a debug build tells what its frames hold still.
            if POISONS {
                let counts = check(&m.stack, &m.rest, Value::NIL);
                counts.unwrap_or_else(|why| panic!("{what}: {why:?}"));
            }
            let missed = missed.get();
            if matches!(case.op, Op::Probe(..)) {
                ways.insert((case.op.name(), missed));
            }
            for (k, v) in values.iter().enumerate() {
                let reg = usize::from(FIRST.0) + k;
                let there = m.stack[reg].bits() == v.bits();
                let takes = case.op.takes(k);
                let looks = takes != Takes::Keeps;
                let given =
                    case.given[k] && !missed && !(looks && matches!(case.op, Op::Probe(..)));
                // In a release build the word may be there still.
                if given && v.as_cell().is_some() && POISONS {
                    assert!(!there, "{what}: operand {k} is still held");
                }
                if !given {
                    assert!(there, "{what}: operand {k} is gone");
                }
                if let Some(cell) = alone[k].filter(|_| !given) {
                    let alone = m.rest.heap.unique(cell) == Ok(true);
                    match takes {
                        Takes::Looks => assert!(alone, "{what}: operand {k} is held"),
                        Takes::Shares if !alone => {
                            shared.insert((case.op.name(), k));
                        }
                        Takes::Shares | Takes::Keeps => {}
                    }
                }
            }
        }
    }
    // Seven probes hit and miss.
    assert_eq!(ways.len(), 14, "{ways:?}");
    shared
}

/// Every operation there is has a row.
fn all_are_listed(cases: &[Case]) {
    let listed: BTreeSet<String> = cases.iter().map(|case| case.op.name()).collect();
    let prim = include_str!("../../../../scarlet_ir/src/core_ir/prim.rs");
    let (_, prims) = prim
        .split_once("pub enum PrimOp {")
        .expect("the operations");
    let prims = prims
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with(char::is_uppercase) && l.ends_with(','));
    let prims = prims.map(|l| l.split(['(', ',']).next().expect("a name"));
    let built = include_str!("../../../../scarlet_ir/src/intrinsic.rs");
    let (_, built) = built.rsplit_once("waits {").expect("the built-ins");
    let (built, _) = built.split_once("not_yet {").expect("the rest");
    let built = built.lines().filter_map(|l| l.trim().split_once(" = "));
    let built = built.map(|(name, _)| name);
    // Those that are probes by the time there is Core IR.
    let built =
        built.filter(|name| !["MapGet", "ArraySet", "ArrayPut", "ArraySwap"].contains(name));
    // Nothing is behind it that could read a count.
    let built = built.filter(|name| *name != "OsExit");
    let probes = [
        "ArrayGet",
        "ArraySlice",
        "ArraySet",
        "ArraySwap",
        "ArrayUncons",
        "ArraySplit",
        "MapGet",
    ];
    let all: BTreeSet<String> = prims.chain(built).chain(probes).map(String::from).collect();
    assert!(all.len() > 150, "{}", all.len());
    let missing: Vec<&String> = all.difference(&listed).collect();
    assert_eq!(missing, Vec::<&String>::new());
}
