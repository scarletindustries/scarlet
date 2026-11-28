//! Whole numbers as decimal or hexadecimal digits, and digits as whole numbers.
//!
//! Decimal goes eight digits at a time, which is what a word holds, and works on the eight
//! together. Hexadecimal goes one at a time. A number below 2^64 is written into the words
//! of the string it will be, so it needs no buffer. What is too long for that goes through
//! `num-bigint`, in `int.rs`.

use crate::bigint::OneWord;
use crate::heap::{Cell, Fault, Heap, padded_word};

/// Eight `0`s.
const ZEROS: u64 = 0x3030_3030_3030_3030;

/// The numbers below this have eight digits or fewer.
const EIGHT: u64 = 100_000_000;

/// What an Int is written in or read from.
#[derive(Clone, Copy)]
pub(crate) enum Base {
    Dec,
    Hex,
}

impl Base {
    pub(crate) fn radix(self) -> u32 {
        match self {
            Base::Dec => 10,
            Base::Hex => 16,
        }
    }
}

/// The digits of a number, with a `-` first when it is below zero. Its bytes are eight to a
/// word, the first lowest, with zeros behind them.
#[derive(Clone, Copy)]
pub(crate) struct Digits {
    len: usize,
    words: [u64; 3],
}

impl Digits {
    /// `n` in decimal.
    #[inline]
    pub(crate) fn of(n: OneWord) -> Digits {
        let OneWord {
            magnitude: n,
            negative,
        } = n;
        let (len, [a, b]) = match n / EIGHT {
            0 => {
                let (len, word) = leading(n);
                (len, [word, 0])
            }
            first if first < EIGHT => {
                let (len, word) = leading(first);
                let rest = eight(n % EIGHT) | ZEROS;
                (len.wrapping_add(8), after(len, word, rest))
            }
            first => return Digits::long(first, n % EIGHT, negative),
        };
        let digits = Digits {
            len,
            words: [a, b, 0],
        };
        if negative {
            digits.behind(b'-')
        } else {
            digits
        }
    }

    /// `n` in hexadecimal.
    pub(crate) fn hex(n: OneWord) -> Digits {
        let mut digits = Digits {
            len: 0,
            words: [0; 3],
        };
        let mut rest = n.magnitude;
        loop {
            let [digit, ..] = (rest & 15).to_le_bytes();
            digits = digits.behind(match digit {
                ..=9 => b'0' | digit,
                10.. => digit.wrapping_add(b'a' - 10),
            });
            rest >>= 4;
            if rest == 0 {
                break;
            }
        }
        if n.negative {
            digits.behind(b'-')
        } else {
            digits
        }
    }

    /// `first` and then these, which are fewer than 24.
    #[inline]
    fn behind(self, first: u8) -> Digits {
        let [a, b, c] = self.words;
        Digits {
            len: self.len.wrapping_add(1),
            words: [
                a << 8 | u64::from(first),
                b << 8 | a >> 56,
                c << 8 | b >> 56,
            ],
        }
    }

    /// [`Digits::of`] for a number that ends in the eight digits of `last`, and has more
    /// than eight before them, which are `first`.
    #[inline(never)]
    fn long(first: u64, last: u64, negative: bool) -> Digits {
        // A `u64` has 20 digits, so these are four and a sign at the most.
        let (mut len, mut word) = leading(first / EIGHT);
        if negative {
            word = word << 8 | u64::from(b'-');
            len = len.wrapping_add(1);
        }
        let [a, b] = after(len, word, eight(first % EIGHT) | ZEROS);
        let [b, c] = after(len, b, eight(last) | ZEROS);
        Digits {
            len: len.wrapping_add(16),
            words: [a, b, c],
        }
    }

    /// The words that its bytes are in.
    #[inline]
    pub(crate) fn words(&self) -> &[u64] {
        self.words
            .get(..self.len.div_ceil(8))
            .unwrap_or(&self.words)
    }

    pub(crate) fn bytes(&self) -> &[u8] {
        let bytes: &[u8] = bytemuck::must_cast_slice(&self.words);
        bytes.get(..self.len).unwrap_or(bytes)
    }

    /// A new string of them.
    #[inline]
    pub(crate) fn string(self, heap: &mut Heap) -> Result<Cell, Fault> {
        let [a, b, c] = self.words;
        match self.len {
            ..=8 => heap.string_of(self.len, [a]),
            9..=16 => heap.string_of(self.len, [a, b]),
            17.. => heap.string_of(self.len, [a, b, c]),
        }
    }
}

/// The eight digits of `n`, which has no more, as the bytes 0 to 9. The first is lowest.
#[inline]
fn eight(n: u64) -> u64 {
    // Two numbers of four digits, then four of two, then eight of one, each half of a pair
    // in a lane of its own. A product with a rounded reciprocal and a shift divides every
    // lane at once, and the mask takes away what the next lane's shifted down.
    let n = (n / 10_000) | (n % 10_000) << 32;
    let q = n.wrapping_mul(10_486) >> 20 & 0x7F_0000_007F;
    let n = q | n.wrapping_sub(q.wrapping_mul(100)) << 16;
    let q = n.wrapping_mul(103) >> 10 & 0x000F_000F_000F_000F;
    q | n.wrapping_sub(q.wrapping_mul(10)) << 8
}

/// How many digits `n` has, which are eight at the most, and the digits. Zero has one.
#[inline]
fn leading(n: u64) -> (usize, u64) {
    let digits = eight(n);
    let spare = (digits | 1 << 56).trailing_zeros() / 8;
    let len = 8u32.wrapping_sub(spare) as usize;
    (len, (digits | ZEROS) >> (spare << 3))
}

/// `rest` behind the `len` bytes that `word` has.
#[inline]
fn after(len: usize, word: u64, rest: u64) -> [u64; 2] {
    if len == 8 {
        return [word, rest];
    }
    let s = (len << 3) & 63;
    // For no bytes at all this shifts by 64, so it goes in two parts.
    [word | rest << s, rest >> 1 >> (63 ^ s)]
}

/// Whether the eight bytes of `word` are digits.
#[inline]
fn are_eight(word: u64) -> bool {
    // A byte is a digit when its high half is 3 and stays 3 with 6 added to the byte.
    let high = 0xF0F0_F0F0_F0F0_F0F0;
    word & high | (word.wrapping_add(0x0606_0606_0606_0606) & high) >> 4 == ZEROS | ZEROS >> 4
}

/// Whether all of `bytes` are digits.
pub(crate) fn are(bytes: &[u8]) -> bool {
    let (eights, rest) = bytes.as_chunks::<8>();
    let mut eights = eights.iter().map(|e| u64::from_le_bytes(*e));
    eights.all(are_eight) && rest.iter().all(u8::is_ascii_digit)
}

/// The number eight digits are, or `None` when one is no digit.
#[inline]
fn eight_of(word: u64) -> Option<u64> {
    if !are_eight(word) {
        return None;
    }
    // Pairs, then fours, then the eight.
    let n = word ^ ZEROS;
    let n = n.wrapping_mul(10).wrapping_add(n >> 8);
    let pairs = 0x0000_00FF_0000_00FF;
    let firsts = (n & pairs).wrapping_mul(100 | 1_000_000 << 32);
    let lasts = (n >> 16 & pairs).wrapping_mul(1 | 10_000 << 32);
    Some(firsts.wrapping_add(lasts) >> 32)
}

/// The most digits that always fit a `u64`.
const WORD: usize = 19;

/// The most digits that always fit an `i128`.
pub(crate) const MOST: usize = 38;

/// The most hexadecimal digits that always fit an `i128`.
pub(crate) const MOST_HEX: usize = 31;

/// The number `digits` are, when there are [`MOST`] at the most. It is `None` when there
/// are none or one is no digit.
#[inline]
pub(crate) fn read(digits: &[u8]) -> Option<i128> {
    let (first, eights) = digits.as_rchunks::<8>();
    let first = match first.len() {
        0 if eights.is_empty() => return None,
        0 => 0,
        len => {
            let s = (len << 3) & 63;
            eight_of(padded_word(first) << (64usize.wrapping_sub(s)) | ZEROS >> s)?
        }
    };
    let eights = eights.iter().map(|e| eight_of(u64::from_le_bytes(*e)));
    if digits.len() <= WORD {
        let mut n = first;
        for e in eights {
            n = n.wrapping_mul(EIGHT).wrapping_add(e?);
        }
        return Some(n.into());
    }
    let mut n = i128::from(first);
    for e in eights {
        n = n
            .wrapping_mul(i128::from(EIGHT))
            .wrapping_add(i128::from(e?));
    }
    Some(n)
}

/// [`read`] of hexadecimal digits, of which there are [`MOST_HEX`] at the most.
pub(crate) fn read_hex(digits: &[u8]) -> Option<i128> {
    if digits.is_empty() {
        return None;
    }
    let mut n = 0i128;
    for c in digits {
        n = n << 4 | i128::from(char::from(*c).to_digit(16)?);
    }
    Some(n)
}

#[cfg(test)]
mod tests;
