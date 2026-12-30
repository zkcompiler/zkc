//! The reader and the writer against what Lean's do on the same bytes.

use erat_cases::{DamagedCase, TreeWords, damaged, file, hex, programs, records};
use erat_code::{
    Bytes, ClosedDeployment, Digest, Exit, ItemKind, Key, ReadError, Resolved, decode, decode_item,
    encode, encode_item,
};
use num_bigint::BigUint;
use sha2::{Digest as _, Sha256};
use std::collections::{BTreeMap, BTreeSet};

fn words_of(value: &impl erat_code::Words) -> String {
    let mut words = String::new();
    value.words(&mut words);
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

/// The bytes that are hashed for a value are read as of the kind that they were written as, and as
/// of no other. The byte before the value is the number of the kind.
#[test]
fn an_item_is_read_as_what_it_is() {
    let kinds = [
        ItemKind::Definition,
        ItemKind::Package,
        ItemKind::DefinitionNode,
        ItemKind::PackageNode,
        ItemKind::Instance,
        ItemKind::Declarations,
        ItemKind::Run,
    ];
    let value = Digest([7; 32]);
    for (number, written) in (0..).zip(kinds) {
        let bytes = encode_item(written, &value);
        assert_eq!(bytes, [&[0, number], &value.0[..]].concat(), "{written:?}");
        for byte in 0..=u8::MAX {
            let other = [&[0, byte], &value.0[..]].concat();
            let read = decode_item::<Digest>(written, &other);
            assert_eq!(read.is_ok(), byte == number, "{byte} as {written:?}");
        }
        assert_eq!(decode_item(written, &bytes), Ok(value));
    }
}

#[test]
fn every_tree_has_the_words_of_lean() {
    for program in programs() {
        let code: Resolved = decode(&program.bytes).expect("a program of the cases");
        let ours = words_of(&code);
        match program.words {
            TreeWords::InFull(leans) => {
                assert!(
                    ours == leans,
                    "{}: {}",
                    program.name,
                    difference(&ours, &leans)
                );
            }
            TreeWords::Sha256(leans) => {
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

/// A record of a deployment is read as the record that Lean writes so, and written back.
#[test]
fn every_deployment_has_the_words_of_lean() {
    for record in records() {
        let ours: ClosedDeployment = decode(&record.bytes).expect("a deployment");
        assert_eq!(encode(&ours), record.bytes, "{}", record.name);
        let (ours, leans) = (words_of(&ours), record.words);
        assert!(
            ours == leans,
            "{}: {}",
            record.name,
            difference(&ours, &leans)
        );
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

/// A refusal tells the tag that was read in full, or how long it is where it has more than 128
/// bits.
#[test]
fn a_tag_is_told() {
    let told = |tag: BigUint| ReadError::UnknownTag { kind: "type", tag }.to_string();
    for (tag, said) in [
        (0_u8.into(), "0".into()),
        (u128::MAX.into(), u128::MAX.to_string()),
        (BigUint::from(1_u8) << 128, "(a natural of 129 bits)".into()),
    ] {
        assert_eq!(told(tag), format!("no type has the tag {said}"));
    }
}

/// A key is said in quotes, with what is not a seen character of ASCII written out, and a quote and
/// the mark of what is written out too. So no two keys are said alike, and none ends before its
/// last quote.
#[test]
fn a_key_is_said_in_quotes() {
    for (key, said) in [
        (&b""[..], r#""""#),
        (b"seed.slot", r#""seed.slot""#),
        (b" a b ", r#"" a b ""#),
        (b"a\" b", r#""a\" b""#),
        (br"a\", r#""a\\""#),
        (b"\n\x1b\x00", r#""\n\x1b\x00""#),
        ("é".as_bytes(), r#""\xc3\xa9""#),
    ] {
        assert_eq!(Key(Bytes(key.to_vec())).to_string(), said);
    }
}

/// A digest is named by the one text that it is printed as. A text that differs in its beginning,
/// in the number of its digits, or in a digit that is none, names nothing.
#[test]
fn a_digest_has_one_name() {
    let digits = "0123456789abcdef".repeat(4);
    let bytes = [0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef].repeat(4);
    let digest = Digest(bytes.try_into().expect("32 bytes"));
    assert_eq!(digest.to_string(), format!("0x{digits}"));
    assert_eq!(Digest::named(&format!("0x{digits}")), Some(digest));
    let mut others: Vec<String> = ["", "0", "x", "0X", "1x", "00", " 0x", "0x0"]
        .map(|start| format!("{start}{digits}"))
        .into();
    others.extend([String::new(), "0x".into(), format!("0x{}", &digits[1..])]);
    others.extend([
        format!("0x{digits} "),
        format!("0x{}", digits.to_uppercase()),
    ]);
    // The characters beside those of the digits, and one of two bytes.
    for other in ["/", ":", "`", "g", "@", "A", "F", "G", "\u{e9}"] {
        others.push(format!("0x{other}{}", &digits[other.len()..]));
        others.push(format!("0x{}{other}", &digits[other.len()..]));
    }
    for other in others {
        assert_eq!(Digest::named(&other), None, "{other}");
    }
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
    for DamagedCase {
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

/// The forms of the record of a deployment.
fn forms_of_a_deployment() -> Vec<String> {
    use erat_code as code;
    let tables = [
        code::Carrier::forms(),
        code::ClosedDeployment::forms(),
        code::CommitmentUse::forms(),
        code::DeploymentChoices::forms(),
        code::Implementation::forms(),
        code::Pin::forms(),
        code::UnitName::forms(),
        code::UnitUse::forms(),
    ];
    tables.concat()
}

/// The names of the forms and of their parts are Lean's, each in its order: a part that has the
/// name of its neighbour is found here and in no tree, since a tree names no part of a case.
#[test]
fn every_form_has_the_parts_of_lean() {
    let text = file("forms.txt");
    let mut leans: Vec<&str> = text.lines().collect();
    leans.sort();
    let others = [erat_code::Node::forms(), erat_code::InstanceRecord::forms()];
    let mut ours = [forms(), forms_of_a_deployment(), others.concat()].concat();
    ours.sort();
    assert_eq!(ours, leans);
}

/// The forms that occur in none of some texts. A case is a word of a text; a structure is known by
/// the names of its fields.
fn missing(forms: Vec<String>, texts: impl Iterator<Item = String>) -> Vec<String> {
    let mut found: BTreeMap<String, usize> = BTreeMap::new();
    for text in texts {
        let words: Vec<&str> = text.split(' ').collect();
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
    for form in forms {
        let (name, parts) = form.split_once(' ').unwrap_or((&form, ""));
        let count = found
            .get(if name.contains('.') { name } else { parts })
            .copied();
        println!("{:3} {name}", count.unwrap_or_default());
        if count.is_none() {
            missing.push(name.to_owned());
        }
    }
    missing
}

/// Each form of the language occurs in a program of the cases, and each form of the record of a
/// deployment in a record.
#[test]
fn every_form_occurs_in_a_case() {
    let program = |program: erat_cases::TreeCase| {
        words_of(&decode::<Resolved>(&program.bytes).expect("a program of the cases"))
    };
    let none: Vec<String> = vec![];
    assert_eq!(missing(forms(), programs().into_iter().map(program)), none);
    let records = records().into_iter().map(|record| record.words);
    assert_eq!(missing(forms_of_a_deployment(), records), none);
}
