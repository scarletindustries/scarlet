use super::*;

/// The last word that a value can name.
const LAST: usize = u32::MAX as usize;

fn lit(kind: LitKind, at: usize) -> Lit {
    Lit::new(kind, at).expect("a place")
}

/// A string is in once, however often it is put in, and so is a binary. Two that
/// differ in anything are two literals.
#[test]
fn a_literal_is_put_in_once() {
    let mut freezing = Freezing::default();
    let strings = ["", "a", "b", "a\0", "aaaaaaaa", "aaaaaaab", "é", "e\u{301}"];
    let first = strings.map(|t| freezing.string(t).expect("room"));
    let again = strings.map(|t| freezing.string(&String::from(t).leak()[..]).expect("room"));
    assert_eq!(first, again);
    // The last three have the same bytes and are three binaries.
    let binaries: [(&[u8], u64); 6] = [
        (b"", 0),
        (b"a", 8),
        (b"aa", 16),
        (&[0x10], 4),
        (&[0x10], 5),
        (&[0x10], 8),
    ];
    let of = |freezing: &mut Freezing<'static>| {
        binaries.map(|(b, len)| freezing.binary(b.to_vec().leak(), len).expect("room"))
    };
    let (bits, bits_again) = (of(&mut freezing), of(&mut freezing));
    assert_eq!(bits, bits_again);
    let words = freezing.words.len();
    let all: Vec<Lit> = first.iter().chain(&bits).copied().collect();
    for (i, a) in all.iter().enumerate() {
        for (j, b) in all.iter().enumerate() {
            assert_eq!(a == b, i == j, "{a:?} {b:?}");
        }
    }
    // A word for each length, and one for each eight bytes.
    assert_eq!(words, strings.len() + 7 + binaries.len() + 5);
    assert!(first.iter().all(|l| l.kind() == LitKind::String));
    assert!(bits.iter().all(|l| l.kind() == LitKind::Binary));
}

/// The words of a literal are its length, then its bytes with zeros behind them.
#[test]
fn a_literals_words_are_a_cells() {
    let mut freezing = Freezing::default();
    let empty = freezing.string("").expect("room");
    let text = freezing.string("nine char").expect("room");
    // The five bits past the third are not the binary's.
    let bits = freezing.binary(&[0xFF, 0xFF], 11).expect("room");
    let none = freezing.binary(&[0xFF], 0).expect("room");
    let long: String = "é".repeat(5000);
    let long_lit = freezing.string(&long).expect("room");
    let frozen = freezing.finish();
    assert_eq!(frozen.onward(empty)[0], 0);
    let words = [9, u64::from_le_bytes(*b"nine cha"), u64::from(b'r')];
    assert_eq!(frozen.onward(text)[..3], words);
    assert_eq!(frozen.onward(bits)[..2], [11, 0xE0FF]);
    assert_eq!(frozen.onward(none)[0], 0);
    let words = frozen.onward(long_lit);
    assert_eq!((words.len(), words[0]), (1251, 10_000));
    assert!(words[1..].iter().all(|w| *w == 0xA9C3_A9C3_A9C3_A9C3));
}

/// A literal's word says where it is and what it is, and reads back as itself.
#[test]
fn a_literals_word_is_itself() {
    for kind in [LitKind::String, LitKind::Binary] {
        for at in [0, 1, 7, LAST] {
            let lit = lit(kind, at);
            assert_eq!((lit.kind(), lit.at()), (kind, at));
            assert_eq!(Lit::from_bits(lit.bits()), lit);
            assert!(lit.bits() < 1 << 48);
        }
    }
    let names = [LitKind::String, LitKind::Binary].map(|k| format!("{:?}", lit(k, 3)));
    assert_eq!(names, ["String 3", "Binary 3"]);
}

/// A literal that would start past the last word a value can name is refused.
#[test]
fn a_literal_past_the_last_place_is_refused() {
    for kind in [LitKind::String, LitKind::Binary] {
        for at in [LAST + 1, usize::MAX] {
            assert_eq!(Lit::new(kind, at), Err(NotFrozen::Full), "{at}");
        }
    }
}

/// A binary that says it has more bits than its bytes are is refused, however many it
/// says, and nothing is put in.
#[test]
fn a_binary_with_too_few_bytes_is_refused() {
    let mut freezing = Freezing::default();
    for (bytes, len) in [(&[][..], 1), (&[1][..], 9), (&[1, 2][..], u64::MAX)] {
        let refused = freezing.binary(bytes, len);
        assert_eq!(refused, Err(NotFrozen::TooFewBytes), "{len}");
    }
    assert!(freezing.words.is_empty() && freezing.put.is_empty());
}

/// A literal the program does not have has no words.
#[test]
fn a_literal_that_is_not_there_has_no_words() {
    let mut freezing = Freezing::default();
    freezing.string("a").expect("room");
    let frozen = freezing.finish();
    for at in [2, 3, LAST] {
        for kind in [LitKind::String, LitKind::Binary] {
            assert!(frozen.onward(lit(kind, at)).is_empty(), "{at}");
        }
    }
    let none = Frozen::default();
    assert!(none.onward(lit(LitKind::String, 0)).is_empty());
}
