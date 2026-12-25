//! The reader and the writer against what Lean's do on the same bytes.

use erat_cases::{Damaged, Words, damaged, file, hex, programs};
use erat_code::{Bytes, Digest, Exit, ReadError, Resolved, Words as _, decode, encode};
use num_bigint::BigUint;
use sha2::{Digest as _, Sha256};
use std::collections::{BTreeMap, BTreeSet};

fn words_of(code: &Resolved) -> String {
    let mut words = String::new();
    code.words(&mut words);
    words
}

/// The first place at which two texts differ, with the words around it.
fn difference(ours: &str, leans: &str) -> String {
    let (ours, leans): (Vec<_>, Vec<_>) = (ours.split(' ').collect(), leans.split(' ').collect());
    let at = ours
        .iter()
        .zip(&leans)
        .take_while(|(ours, leans)| ours == leans)
        .count();
    let around = |words: &[&str]| words[at.saturating_sub(6)..words.len().min(at + 6)].join(" ");
    format!(
        "at word {at}\n  here: … {}\n  Lean: … {}",
        around(&ours),
        around(&leans)
    )
}

#[test]
fn every_program_is_written_back() {
    for program in programs() {
        let code: Resolved =
            decode(&program.bytes).unwrap_or_else(|why| panic!("{}: {why}", program.name));
        assert!(
            encode(&code) == program.bytes,
            "{}: other bytes",
            program.name
        );
    }
}

#[test]
fn every_tree_has_the_words_of_lean() {
    for program in programs() {
        let ours = words_of(&decode(&program.bytes).expect("a program of the cases"));
        match program.words {
            Words::InFull(leans) => {
                assert!(
                    ours == leans,
                    "{}: {}",
                    program.name,
                    difference(&ours, &leans)
                );
            }
            Words::Sha256(leans) => {
                assert_eq!(
                    hex(&Sha256::digest(&ours)),
                    leans,
                    "{}: other words",
                    program.name
                );
            }
        }
    }
}

/// A digest is its 32 bytes with no length before them, and is printed as the numeral that Lean has
/// for it, with the first byte first.
#[test]
fn a_digest_is_its_bytes() {
    let digest = Digest(std::array::from_fn(|place| place as u8 + 1));
    let stored = encode(&digest);
    let bytes: Vec<u8> = (0..=32).collect();
    assert_eq!(stored, bytes);
    assert_eq!(decode(&stored), Ok(digest));
    assert_eq!(decode::<Digest>(&stored[..32]), Err(ReadError::Truncated));
    let longer = [stored, vec![33]].concat();
    assert_eq!(decode::<Digest>(&longer), Err(ReadError::Trailing(1)));
    let digits = "0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20";
    assert_eq!(digest.to_string(), format!("0x{digits}"));
}

/// The bytes of a list are those of its length as a natural and then those of its items, and so
/// are the bytes of a sequence of bytes. The cases have lengths of one digit and of two.
#[test]
fn a_length_is_a_natural() {
    for length in [0, 1, 127, 128, 16_383, 16_384, 2_097_151, 2_097_152] {
        let stored = [encode(&BigUint::from(length)), vec![1; length]].concat();
        let list = vec![Exit::Reject; length];
        assert!(encode(&list) == stored, "a list of {length}");
        assert!(decode(&stored) == Ok(list), "a list of {length}");
        let bytes = Bytes(vec![1; length]);
        assert!(encode(&bytes) == stored, "{length} bytes");
        assert!(decode(&stored) == Ok(bytes), "{length} bytes");
    }
}

/// The answer to some bytes: the words of the tree that was read, in brief as the case has them,
/// or why there is none, as Lean's reader says it.
fn answer(bytes: &[u8]) -> Result<String, String> {
    let refused = match decode::<Resolved>(bytes) {
        Ok(code) if encode(&code) == bytes => {
            return Ok(hex(&Sha256::digest(words_of(&code)))[..16].into());
        }
        Ok(_) => "read, and written as other bytes".into(),
        Err(ReadError::Truncated) => "truncated".into(),
        Err(ReadError::LongNatural) => "longNatural".into(),
        Err(ReadError::UnknownTag { kind, tag }) => {
            format!("unknownTag {} {tag}", kind.replace(' ', "_"))
        }
        Err(ReadError::Version(found)) => format!("version {found}"),
        Err(ReadError::Trailing(left)) => format!("trailing {left}"),
        Err(ReadError::TooDeep) => "not read: too deep".into(),
    };
    Err(refused)
}

#[test]
fn every_damaged_copy_has_the_answer_of_lean() {
    let mut answers: BTreeMap<String, usize> = BTreeMap::new();
    let mut wrong = vec![];
    for Damaged {
        name,
        bytes,
        answer: leans,
    } in damaged()
    {
        let (ours, leans) = (answer(&bytes), leans.map(|tree| tree.words));
        if ours != leans {
            wrong.push(format!("{name}\n  here: {ours:?}\n  Lean: {leans:?}"));
        }
        let kind = leans.map_or_else(
            |why| why.split(' ').next().unwrap_or_default().into(),
            |_| "read".into(),
        );
        *answers.entry(kind).or_default() += 1;
    }
    println!("damaged copies by answer: {answers:?}");
    assert!(
        wrong.is_empty(),
        "{} of {} answers differ:\n{}",
        wrong.len(),
        answers.values().sum::<usize>(),
        wrong[..wrong.len().min(5)].join("\n")
    );
    for kind in [
        "read",
        "truncated",
        "longNatural",
        "unknownTag",
        "version",
        "trailing",
    ] {
        assert!(
            answers.contains_key(kind),
            "no damaged copy is answered `{kind}`"
        );
    }
}

/// The forms of the language as the tables have them, each its name and then those of its parts.
fn forms() -> Vec<String> {
    use erat_code as code;
    let tables = [
        code::Atom::forms(),
        code::Body::forms(),
        code::BranchForm::forms(),
        code::Def::forms(),
        code::Exit::forms(),
        code::Expression::forms(),
        code::FamilySignature::forms(),
        code::FunctionDecl::forms(),
        code::Header::forms(),
        code::Interface::forms(),
        code::InterfaceBound::forms(),
        code::InterfaceUse::forms(),
        code::KindDecl::forms(),
        code::KindOperation::forms(),
        code::NatExpr::forms(),
        code::OperationDecl::forms(),
        code::OperationKey::forms(),
        code::OperationStatics::forms(),
        code::Package::forms(),
        code::PackageSignature::forms(),
        code::Resolved::forms(),
        code::ResolvedPackage::forms(),
        code::Signature::forms(),
        code::Size::forms(),
        code::Statement::forms(),
        code::StaticArgs::forms(),
        code::StaticSignature::forms(),
        code::Term::forms(),
        code::Ty::forms(),
        code::TypeClass::forms(),
        code::TypeDecl::forms(),
        code::Vocabulary::forms(),
    ];
    let mut forms = tables.concat();
    forms.sort();
    forms
}

/// The names of the forms and of their parts are Lean's, each in its order: a part that has the
/// name of its neighbour is found here and in no tree, since a tree names no part of a case.
#[test]
fn every_form_has_the_parts_of_lean() {
    let text = file("forms.txt");
    let mut leans: Vec<&str> = text.lines().collect();
    leans.sort();
    let mut ours = [forms(), erat_code::Node::forms()].concat();
    ours.sort();
    assert_eq!(ours, leans);
}

/// In how many programs of the cases each form occurs. A case is a word of the tree; a structure
/// is known by the names of its fields.
#[test]
fn every_form_occurs_in_a_program() {
    let mut found: BTreeMap<String, usize> = BTreeMap::new();
    for program in programs() {
        let words = words_of(&decode(&program.bytes).expect("a program of the cases"));
        let words: Vec<&str> = words.split(' ').collect();
        let mut open: Vec<Vec<&str>> = vec![];
        let mut here = BTreeSet::new();
        for (at, word) in words.iter().enumerate() {
            match *word {
                "{" => open.push(vec![]),
                "}" => drop(here.insert(open.pop().expect("an open structure").join(" "))),
                ":=" => open
                    .last_mut()
                    .expect("an open structure")
                    .push(words[at - 1]),
                form => drop(here.insert(form.to_owned())),
            }
        }
        for form in here {
            *found.entry(form).or_default() += 1;
        }
    }
    let mut missing = vec![];
    for form in forms() {
        let (name, parts) = form.split_once(' ').unwrap_or((&form, ""));
        let count = found
            .get(if name.contains('.') { name } else { parts })
            .copied();
        println!("{:3} {name}", count.unwrap_or_default());
        if count.is_none() {
            missing.push(name.to_owned());
        }
    }
    assert!(missing.is_empty(), "no program holds {missing:?}");
}
