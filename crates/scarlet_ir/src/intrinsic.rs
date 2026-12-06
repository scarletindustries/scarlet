//! The built-in functions the language provides. A stdlib declaration marked
//! `@vm(key)` has no Scarlet body, and its `key` names one of these.
//!
//! Analysis turns the key into an [`Intrinsic`] once, at the annotation. So an
//! unknown key is a compile error there, and everything after it carries the
//! variant instead of the string. What an intrinsic does is up to the runtime.
//! This list names them and says which of them the VM runs.

macro_rules! intrinsics {
    (
        waits { $($waits:ident = $waits_key:literal,)* }
        runs { $($variant:ident = $key:literal,)* }
        not_yet { $($later:ident = $later_key:literal,)* }
    ) => {
        /// One built-in function, named by its `@vm(key)`.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum Intrinsic {
            $($waits,)*
            $($variant,)*
            $($later,)*
        }

        impl Intrinsic {
            /// The intrinsic an `@vm(key)` names, or `None` for an unknown key.
            pub fn from_key(key: &str) -> Option<Intrinsic> {
                Some(match key {
                    $($waits_key => Intrinsic::$waits,)*
                    $($key => Intrinsic::$variant,)*
                    $($later_key => Intrinsic::$later,)*
                    _ => return None,
                })
            }

            /// Whether the VM runs it yet. A function that uses one that it does not run is
            /// loaded as a stop, so a call of the function stops the run before it does
            /// anything.
            pub fn runs(self) -> bool {
                match self {
                    $(Intrinsic::$waits => true,)*
                    $(Intrinsic::$variant => true,)*
                    $(Intrinsic::$later => false,)*
                }
            }

            /// Whether it may wait for something outside the program: a peer, a clock or
            /// what is at the other end of a file. One that the VM does not run yet is not counted.
            pub fn waits(self) -> bool {
                match self {
                    $(Intrinsic::$waits => true,)*
                    $(Intrinsic::$variant => false,)*
                    $(Intrinsic::$later => false,)*
                }
            }
        }

        #[cfg(test)]
        const PAIRS: &[(Intrinsic, &str)] = &[
            $((Intrinsic::$waits, $waits_key),)*
            $((Intrinsic::$variant, $key),)*
            $((Intrinsic::$later, $later_key),)*
        ];
    };
}

intrinsics! {
    waits {
        Print = "print",
        Println = "println",
        IoReadFile = "io__read_file",
        IoWriteFile = "io__write_file",
        NetAccept = "net__accept",
        NetConnect = "net__connect",
        NetConnectUntil = "net__connect_until",
        NetResolve = "net__resolve",
        NetResolveUntil = "net__resolve_until",
        SocketRead = "socket__read",
        SocketReadUntil = "socket__read_until",
        SocketWrite = "socket__write",
        SocketWriteParts = "socket__write_parts",
        SocketClose = "socket__close",
        TlsHandshake = "tls__handshake",
        TlsHandshakeUntil = "tls__handshake_until",
        TlsRead = "tls__read",
        TlsReadUntil = "tls__read_until",
        TlsWrite = "tls__write",
        TlsClose = "tls__close",
        ProcessSleep = "process__sleep",
    }
    runs {
        StringInspect = "string__inspect",
        InternalStackDepth = "internal__stack_depth",
        InternalCellsMade = "internal__cells_made",
        InternalStringsAppendedInPlace = "internal__strings_appended_in_place",
        NetListen = "net__listen",
        NetClose = "net__close",
        NetLocalAddr = "net__local_addr",
        AddressParse = "address__parse",
        StringSplit = "string__split",
        StringLength = "string__length",
        StringContains = "string__contains",
        StringTrim = "string__trim",
        StringReplace = "string__replace",
        StringJoin = "string__join",
        StringConcat = "string__concat",
        StringToGraphemes = "string__to_graphemes",
        IntToString = "int__to_string",
        IntFromString = "int__from_string",
        IntBitwiseAnd = "int__bitwise_and",
        IntBitwiseOr = "int__bitwise_or",
        IntBitwiseXor = "int__bitwise_xor",
        IntBitwiseNot = "int__bitwise_not",
        IntBitwiseShiftLeft = "int__bitwise_shift_left",
        IntBitwiseShiftRight = "int__bitwise_shift_right",
        ArrayLength = "array__length",
        ArraySet = "array__set",
        ArrayPut = "array__put",
        ArraySwap = "array__swap",
        ArrayPushCopies = "array__push_copies",
        BinaryFromString = "binary__from_string",
        BinaryToString = "binary__to_string",
        BinaryBitSize = "binary__bit_size",
        BinaryByteSize = "binary__byte_size",
        BinarySliceBits = "binary__slice_bits",
        BinaryAppend = "binary__append",
        BinaryConcat = "binary__concat",
        BinaryIndexOf = "binary__index_of",
        BinaryByteAt = "binary__byte_at",
        BinaryParseInt = "binary__parse_int",
        BinaryEqIgnoreAsciiCase = "binary__eq_ignore_ascii_case",
        BinaryToAsciiLower = "binary__to_ascii_lower",
        BinaryFromIntAscii = "binary__from_int_ascii",
        HttpParseHead = "http__parse_head",
        HttpParseResponseHead = "http__parse_response_head",
        HttpFraming = "http__framing",
        HttpChunkDecode = "http__chunk_decode",
        HttpHeaderGet = "http__header_get",
        HttpHeaderHas = "http__header_has",
        HttpHeadersValid = "http__headers_valid",
        HttpSerializeHead = "http__serialize_head",
        FloatFloor = "float__floor",
        FloatCeil = "float__ceil",
        FloatRound = "float__round",
        FloatTruncate = "float__truncate",
        FloatFromInt = "float__from_int",
        FloatFromDecimal = "float__from_decimal",
        FloatToString = "float__to_string",
        TimeMonotonic = "time__monotonic",
        TimeEpochMs = "time__epoch_ms",
        CryptoRandomBytes = "crypto__random_bytes",
        CryptoSha1 = "crypto__sha1",
        CryptoSha256 = "crypto__sha256",
        CryptoSha512 = "crypto__sha512",
        CryptoHmacSha256 = "crypto__hmac_sha256",
        CryptoConstEq = "crypto__const_eq",
        CryptoP256Verify = "crypto__p256_verify",
        CryptoEd25519Verify = "crypto__ed25519_verify",
        OsArgv = "os__argv",
        OsEnv = "os__env",
        OsTerminalSize = "os__terminal_size",
        OsExit = "os__exit",
        MapGet = "map__get",
        MapHas = "map__has",
        MapKeys = "map__keys",
        MapValues = "map__values",
        MapSize = "map__size",
        MapNew = "map__new",
        MapSet = "map__set",
        MapDelete = "map__delete",
        MapToList = "map__to_list",
        JsonParseBinary = "json__parse_binary",
        JsonKind = "json__kind",
        JsonLen = "json__len",
        JsonField = "json__field",
        JsonIndex = "json__index",
        JsonEntries = "json__entries",
        JsonElements = "json__elements",
        JsonString = "json__string",
        JsonInt = "json__int",
        JsonIntText = "json__int_text",
        JsonFloat = "json__float",
        JsonBool = "json__bool",
        JsonEncode = "json__encode",
    }
    not_yet {
        InternalLiveSubjects = "internal__live_subjects",
        InternalBlockingThreads = "internal__blocking_threads",
        NetGive = "net__give",
        PortSpawn = "port__spawn",
        PortRead = "port__read",
        PortReadUntil = "port__read_until",
        PortWrite = "port__write",
        PortWriteParts = "port__write_parts",
        PortClose = "port__close",
        ProcessSpawn = "process__spawn",
        ProcessSpawnUnlinked = "process__spawn_unlinked",
        ProcessKill = "process__kill",
        ProcessSelf = "process__self",
        ProcessMonitor = "process__monitor",
        ProcessDemonitor = "process__demonitor",
        ProcessSupervisor = "process__supervisor",
        ProcessWorker = "process__worker",
        ProcessFactory = "process__factory",
        ProcessLookupOrStart = "process__lookup_or_start",
        ProcessLookup = "process__lookup",
        ProcessSupervised = "process__supervised",
        ProcessParent = "process__parent",
        ProcessChildren = "process__children",
        ProcessCount = "process__count",
        ProcessInfo = "process__info",
        ProcessWatch = "process__watch",
        ProcessUnwatch = "process__unwatch",
        ProcessWorkerOnEach = "process__worker_on_each",
        ProcessStartIn = "process__start_in",
        ProcessSubject = "process__subject",
        ProcessSend = "process__send",
        ProcessSendUrgent = "process__send_urgent",
        ProcessReceive = "process__receive",
        ProcessReceiveUntil = "process__receive_until",
        WireEncode = "wire__encode",
        WireDecode = "wire__decode",
    }
}

#[cfg(test)]
mod tests;
