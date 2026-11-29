use super::*;

/// The rounds are right: SipHash-2-4 gives the answers of its authors, with the key
/// `00 01 .. 0f` and the message `00 01 ..`, where that is whole words.
#[test]
fn siphash_2_4_matches_the_authors_test_vectors() {
    let word = |from: u64| from.wrapping_mul(0x0101_0101_0101_0101) + 0x0706_0504_0302_0100;
    let run = |n: u64| {
        let mut s = Sip::<2, 4>::new(word(0), word(8));
        (0..n).for_each(|i| s.word(word(i * 8)));
        s.finish()
    };
    assert_eq!(run(0), 0x726f_db47_dd0e_0e31);
    assert_eq!(run(1), 0x93f5_f579_9a93_2462);
    assert_eq!(run(2), 0x3f2a_cc7f_57c2_9bdb);
    assert_eq!(run(3), 0xb8ad_50c6_f649_af94);
    // 256 bytes, which the length byte does not tell from none. The authors give no
    // answer for so many, so this one was worked out with another SipHash.
    assert_eq!(run(32), 0x999d_0526_d2a7_bfd7);
}

/// A map's order comes from these hashes, and a program can see it. So
/// each is pinned, and no change to how a value is stored may move one.
#[test]
fn the_hash_of_a_plain_value_does_not_depend_on_its_word() {
    let mut heap = Heap::default();
    let nullary = |t, v| {
        Value::nullary(VariantRef {
            type_id: scarlet_ir::TypeId(t),
            variant_idx: v,
        })
    };
    let func = |f| Value::func(scarlet_ir::core_ir::FuncIdx(f));
    let int = |n| Value::int(n).expect("small");
    let pinned = [
        (Value::NIL, 0xd85b_9296_886d_def0),
        (Value::bool(false), 0x6994_423c_a56f_4da0),
        (Value::bool(true), 0x40d9_1fce_6a74_595d),
        (func(0), 0xb1a9_9d9e_d09c_0185),
        (func(7), 0x86bf_fefa_4fbe_9b58),
        (func(u32::MAX), 0x72a7_391d_e862_ae42),
        (nullary(0, 0), 0x5b0a_b266_62e7_7842),
        (nullary(263, 1), 0xa235_c7dd_2d07_de50),
        (nullary(-1, 7), 0x0cdd_652c_2674_8da6),
        (nullary(i32::MAX, u16::MAX), 0x78b0_7bfb_c87a_b9b6),
        (int(0), 0x6c85_978d_e7cc_c2e3),
        (int(-1), 0xd551_7ece_616f_fee6),
        (int(42), 0x45c9_0af3_9aaa_7d08),
        (Value::float(1.5), 0xe92d_7e62_b635_5bcb),
    ];
    for (v, want) in pinned {
        assert_eq!(hash(&heap, v), want, "{v:?}");
    }
    let pair = heap
        .tuple(&[Value::bool(true), nullary(263, 1)])
        .expect("room");
    assert_eq!(hash(&heap, Value::cell(pair)), 0x80b5_8fd6_9cae_65c5);
}

/// A constructor hashes by its type and variant and a closure by its function,
/// whatever class its cell has and wherever it comes in the program's table.
#[test]
fn the_hash_of_a_constructor_does_not_depend_on_its_class() {
    let name = |t, variant_idx| VariantRef {
        type_id: scarlet_ir::TypeId(t),
        variant_idx,
    };
    let int = |n| Value::int(n).expect("small");
    let pinned: [(i32, u16, u64, u64); 5] = [
        (263, 0, 0x734a_bf89_c28e_6c48, 0xd766_eb53_495b_a84f),
        (263, 1, 0x2524_36fa_db40_f0fb, 0x3888_b980_e343_6820),
        (264, 1, 0x8a82_d212_7222_adff, 0xb0b9_48b5_6ef1_c1c5),
        (-1, 7, 0xf7cc_4904_b0ba_2132, 0x2466_61cd_022d_9075),
        (
            i32::MAX,
            u16::MAX,
            0x7d24_9483_a509_66a8,
            0x7ef0_1472_87e7_9bf8,
        ),
    ];
    let mut names: Vec<(VariantRef, usize)> = pinned
        .iter()
        .flat_map(|(t, v, ..)| [(name(*t, *v), 1), (name(*t, *v), 3)])
        .collect();
    for _ in 0..2 {
        let (mut heap, ctors) = Heap::knowing(&names);
        for (t, v, one, three) in pinned {
            let ctor = |fields: usize| {
                let at = names.iter().position(|n| *n == (name(t, v), fields));
                ctors[at.expect("in the table")]
            };
            let inner = heap.ctor(ctor(1), &[int(7)]).expect("room");
            assert_eq!(hash(&heap, Value::cell(inner)), one, "{t}.{v}");
            let fields = [int(1), Value::cell(inner), Value::NIL];
            let outer = heap.ctor(ctor(3), &fields).expect("room");
            assert_eq!(hash(&heap, Value::cell(outer)), three, "{t}.{v}");
        }
        // The same names in another order have other classes.
        names.reverse();
    }
    let mut heap = Heap::default();
    let func = scarlet_ir::core_ir::FuncIdx(9);
    let closure = heap.closure(func, &[int(1), Value::NIL]).expect("room");
    let closure = Value::cell(closure);
    assert_eq!(hash(&heap, closure), 0xc475_4c72_fc79_d1d8);
    let pair = heap.tuple(&[closure; 2]).expect("room");
    assert_eq!(hash(&heap, Value::cell(pair)), 0x3155_43af_dd95_f3c1);
}

/// An Int hashes by its number and not by its form, so the width of the
/// small Int moves no Int key. The numbers are well inside the small
/// range, at both of its ends, a step past each, and far past it.
#[test]
fn an_int_hashes_the_same_small_or_big() {
    let mut heap = Heap::default();
    let pinned: [(i64, u64); 7] = [
        (1 << 47, 0x3628_f273_d695_c247),
        ((1 << 47) - 1, 0xf1a5_6322_1915_85dc),
        (1 << 50, 0xb8e5_c728_bdba_d507),
        ((1 << 50) - 1, 0x8385_3df3_d9c9_7b44),
        (-(1 << 50), 0x4b27_7203_7923_0f26),
        (-(1 << 50) - 1, 0x69a9_7e22_4284_8c91),
        (1 << 62, 0xedde_a07f_b473_9d65),
    ];
    for (n, want) in pinned {
        let v = crate::bigint::int(&mut heap, n).expect("room");
        assert_eq!(hash(&heap, v), want, "{n}");
        // Inside another value an Int is hashed by `int` when it is small
        // and by `big` when it is a cell. This cell holds a number that
        // may be small, which no Int operation makes.
        let as_cell = heap.big_int(&num_bigint::BigInt::from(n)).expect("room");
        assert_eq!(hash(&heap, Value::cell(as_cell)), want, "{n}");
        let held = heap.tuple(&[v]).expect("room");
        let held_as_cell = heap.tuple(&[Value::cell(as_cell)]).expect("room");
        assert_eq!(
            hash(&heap, Value::cell(held)),
            hash(&heap, Value::cell(held_as_cell)),
            "{n}"
        );
    }
}

/// An array hashes as its elements do, whatever form it has, so a map finds one by another.
#[test]
fn an_array_hashes_the_same_in_every_form() {
    let mut heap = Heap::default();
    let ints: Vec<Value> = (3..6).map(|n| Value::int(n).expect("small")).collect();
    let forms = heap.three_in_every_form(&ints);
    let hashes = forms.map(|v| hash(&heap, v));
    assert_eq!(hashes, [hashes[6]; 7]);
    // The same of elements that are no Ints.
    let names: Vec<Value> = ["a", "b", "c"]
        .map(|s| Value::cell(heap.string(s.as_bytes()).expect("room")))
        .to_vec();
    let [forms @ .., _] = heap.three_in_every_form(&names);
    let hashes = forms.map(|v: Value| hash(&heap, v));
    assert_eq!(hashes, [hashes[0]; 6]);
    let other = [names[0], names[2], names[1]];
    let other = array::from_values(&mut heap, &other).expect("room");
    assert_ne!(hash(&heap, other), hashes[0]);
}

/// The empty array hashes as the array of no elements that a cell once was, so no map
/// that is keyed by one, or by something that holds one, has changed its order.
#[test]
fn the_empty_array_hashes_as_an_array_of_length_0() {
    let mut heap = Heap::default();
    let nil = Value::NIL.bits();
    let words = [nil, nil, nil, nil, 0, 0, 0];
    let tree = Value::cell(heap.make(Kind::ArrayRoot, &words).expect("room"));
    let range = Value::cell(heap.make(Kind::Range, &[5, 5]).expect("room"));
    let words = [nil, nil, nil, nil, 0];
    let flat = Value::cell(heap.make(Kind::ArrayFlat, &words).expect("room"));
    let want = 0xb955_a07b_b007_5496;
    for v in [Value::EMPTY_ARRAY, tree, flat, range] {
        assert_eq!(hash(&heap, v), want);
        let held = heap.tuple(&[v, Value::bool(true)]).expect("room");
        assert_eq!(hash(&heap, Value::cell(held)), 0x81aa_2ae2_bc07_0faf);
    }
    let one = heap.make(Kind::Range, &[0, 1]).expect("room");
    assert_ne!(hash(&heap, Value::cell(one)), want);
    for v in [Value::NIL, Value::bool(false), Value::bool(true)] {
        assert_ne!(hash(&heap, v), want);
    }
}

/// The hash of a string and of a binary, worked out outside this crate. A map's order
/// comes from them, so they are the same on every machine and no change may move one.
#[test]
fn the_hash_of_a_string_or_a_binary_is_fixed() {
    let mut heap = Heap::default();
    let strings = [
        ("", 0x4574_1310_afc0_90ee),
        ("\0", 0xaa24_1113_1089_bfe4),
        ("a", 0x302a_4e9f_ac6d_87cd),
        ("a\0", 0xcdc9_e28f_efb1_5bf7),
        ("abcdefg", 0x55cc_2d54_6673_a0b6),
        ("abcdefgh", 0x5533_110d_2c2d_66cf),
        ("abcdefgh\0", 0x4c03_5f6a_3cfe_265a),
        ("abcdefghi", 0x665a_a6e7_5373_4ac9),
        ("漢字 aé", 0x9c44_f24c_37d3_7889),
    ];
    for (text, want) in strings {
        let cell = heap.string(text.as_bytes()).expect("room");
        assert_eq!(hash(&heap, Value::cell(cell)), want, "{text:?}");
    }
    let binaries: [(&[u8], u64, u64); 8] = [
        (b"", 0, 0xbfc3_4f3a_8042_65f8),
        (b"\0", 8, 0xaa3b_0dfb_9c6d_b69b),
        (b"a", 8, 0xb933_ec60_4d9a_1eac),
        (b"abcdefgh", 64, 0xebd1_3471_c272_6cfb),
        (b"abcdefghi", 72, 0xccd3_e2a5_baca_22b2),
        (&[0b1010_0000], 3, 0x2ba0_eb22_bca9_014e),
        (&[0b1010_0000], 4, 0xd096_40a1_3c66_7641),
        (
            &[1, 2, 3, 4, 5, 6, 7, 8, 9, 0x80],
            74,
            0xb92c_7f66_187f_2586,
        ),
    ];
    for (bytes, len, want) in binaries {
        let cell = crate::binary::make(&mut heap, bytes, len).expect("room");
        assert_eq!(hash(&heap, Value::cell(cell)), want, "{bytes:?} {len}");
    }
}

/// Strings and binaries that are not equal hash apart, though their words are the same:
/// those that differ only in zero bytes or bits at the end, and a string and the binary
/// of its bytes. So do they inside other values, where one ends and the next starts.
#[test]
fn what_differs_only_in_zeros_at_the_end_hashes_apart() {
    let mut heap = Heap::default();
    let mut all = Vec::new();
    for stem in ["", "a", "abcdefgh"] {
        for zeros in 0..18 {
            let text = format!("{stem}{}", "\0".repeat(zeros));
            let bits = text.len() as u64 * 8;
            all.push(heap.string(text.as_bytes()).expect("room"));
            for len in [bits, bits + 1, bits + 7] {
                let bytes = [text.as_bytes(), &[0]].concat();
                all.push(crate::binary::make(&mut heap, &bytes, len).expect("room"));
            }
        }
    }
    let alone = all.len();
    for [x, y] in [
        ["", "\0"],
        ["\0", ""],
        ["a", "\0"],
        ["a\0", ""],
        ["", "a\0"],
    ] {
        let held = [x, y].map(|t| Value::cell(heap.string(t.as_bytes()).expect("room")));
        all.push(heap.tuple(&held).expect("room"));
    }
    let hashes: Vec<u64> = all.iter().map(|c| hash(&heap, Value::cell(*c))).collect();
    let distinct: std::collections::HashSet<u64> = hashes.iter().copied().collect();
    assert_eq!(distinct.len(), hashes.len());
    let held = all.iter().take(alone).map(|c| {
        let held = heap
            .tuple(&[Value::cell(*c), Value::cell(*c)])
            .expect("room");
        hash(&heap, Value::cell(held))
    });
    let held: std::collections::HashSet<u64> = held.collect();
    assert_eq!(held.len(), alone);
}

/// A slice hashes as the owner of its bits does, from any bit on, whatever its owner has
/// round them.
#[test]
fn a_slice_hashes_as_an_owner_does() {
    let noise: Vec<u8> = (0..60u32).map(|i| (i * 167 + 89) as u8).collect();
    let mut freezing = crate::frozen::Freezing::default();
    let lit = freezing.binary(&noise, 480).expect("room");
    let mut heap = Heap::with_literals(freezing.finish());
    let cell = crate::binary::make(&mut heap, &noise, 480).expect("room");
    for owner in [Value::cell(cell), Value::frozen(lit)] {
        let owner = crate::binary::bits(&heap, owner).expect("a binary");
        for at in 0..130 {
            for len in (0..=72).chain([127, 128, 129, 191, 192, 193, 320, 350]) {
                let slice = crate::binary::slice(&mut heap, owner, at, len).expect("room");
                let slice = Value::cell(slice);
                let b = crate::binary::bits(&heap, slice).expect("a slice");
                let bytes = crate::binary::bytes(&heap, b).into_owned();
                let whole = crate::binary::make(&mut heap, &bytes, len).expect("room");
                let hashes = [slice, Value::cell(whole)].map(|v| hash(&heap, v));
                assert_eq!(hashes[0], hashes[1], "{len} bits from {at}");
                for v in [slice, Value::cell(whole)] {
                    heap.release(v.as_cell().expect("a cell")).expect("live");
                }
            }
        }
    }
}

/// A string hashes as its length and its words, and a binary as its length in bits and
/// its words, in a cell or as a literal.
#[test]
fn a_literal_hashes_as_a_cell_does() {
    let lens = (0..=17).chain([2016, 2017, 2031, 5000]);
    let texts: Vec<String> = lens
        .map(|n| "abcé漢😀g".chars().cycle().take(n).collect())
        .collect();
    let mut freezing = crate::frozen::Freezing::default();
    let strings: Vec<_> = texts.iter().map(|t| freezing.string(t)).collect();
    let binaries: Vec<_> = texts
        .iter()
        .map(|t| freezing.binary(t.as_bytes(), (t.len() as u64 * 8).saturating_sub(3)))
        .collect();
    let mut heap = Heap::with_literals(freezing.finish());
    let sip = |tag, len: u64, bytes: &[u8]| {
        let mut s = Sip::<1, 3>::new(K0, K1);
        s.tag(tag);
        s.word(len);
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            s.word(u64::from_le_bytes(word));
        }
        s.finish()
    };
    for ((text, string), binary) in texts.iter().zip(strings).zip(binaries) {
        let want = sip(Tag::String, text.len() as u64, text.as_bytes());
        let cell = heap.string(text.as_bytes()).expect("room");
        let lit = Value::frozen(string.expect("room"));
        assert_eq!(hash(&heap, Value::cell(cell)), want);
        assert_eq!(hash(&heap, lit), want);
        let held = [lit, Value::cell(cell)].map(|v| {
            let held = heap.tuple(&[v, Value::NIL, v]).expect("room");
            hash(&heap, Value::cell(held))
        });
        assert_eq!(held[0], held[1]);

        let lit = Value::frozen(binary.expect("room"));
        let b = crate::binary::bits(&heap, lit).expect("a binary");
        let bytes = crate::binary::bytes(&heap, b).into_owned();
        let want = sip(Tag::Binary, b.len, &bytes);
        let cell = crate::binary::make(&mut heap, text.as_bytes(), b.len).expect("room");
        let slice = crate::binary::slice(&mut heap, b, 0, b.len).expect("room");
        for v in [lit, Value::cell(cell), Value::cell(slice)] {
            assert_eq!(hash(&heap, v), want);
        }
    }
}
