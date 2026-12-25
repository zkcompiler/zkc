//! Code as words, by which a test compares a tree with Lean's.
//!
//! The words are the names of types, cases and fields, and what they hold, as the text that Lean
//! derives from its own definitions has them (`QuodTests.Codec.words`). Bytes that are written
//! back say nothing of a tag that was taken for another; the words of the tree do. No program
//! needs them, so they are here with the feature `words` alone, which the tests of this crate ask
//! for.

use crate::bytes::Bytes;
use crate::code::Key;
use crate::node::Digest;
use alloc::{
    boxed::Box,
    format,
    string::{String, ToString},
    vec::Vec,
};
use num_bigint::BigUint;

/// A value that has words.
pub trait Words {
    /// Add the words of the value to what is in `out`, with a space between two.
    fn words(&self, out: &mut String);
}

/// Add a word.
pub(crate) fn word(out: &mut String, text: &str) {
    if !out.is_empty() {
        out.push(' ');
    }
    out.push_str(text);
}

/// A name of Rust as Lean has it: the field `read_args` is `readArgs`, the case `OfKind` is
/// `ofKind`.
pub(crate) fn lean_name(name: &str) -> String {
    let mut out = String::new();
    let mut raised = false;
    for letter in name.trim_start_matches("r#").chars() {
        match letter {
            '_' => {}
            _ if raised => out.push(letter.to_ascii_uppercase()),
            _ if out.is_empty() => out.push(letter.to_ascii_lowercase()),
            _ => out.push(letter),
        }
        raised = letter == '_';
    }
    out
}

/// Add the name of a field of a structure, after the fields before it.
pub(crate) fn field(out: &mut String, first: &mut bool, name: &str) {
    if !core::mem::take(first) {
        word(out, ",");
    }
    word(out, &lean_name(name));
    word(out, ":=");
}

/// Forms with the names of their parts, each as one line.
pub(crate) fn forms(forms: &[(&str, &[&str])]) -> Vec<String> {
    let line = |(form, parts): &(&str, &[&str])| {
        let form = form.split_once('.').map_or_else(
            || (*form).into(),
            |(name, case)| format!("{name}.{}", lean_name(case)),
        );
        parts
            .iter()
            .fold(form, |line, part| format!("{line} {}", lean_name(part)))
    };
    forms.iter().map(line).collect()
}

/// Bytes in hexadecimal, two digits each.
fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

impl Words for BigUint {
    fn words(&self, out: &mut String) {
        word(out, &self.to_string());
    }
}

impl Words for bool {
    fn words(&self, out: &mut String) {
        word(out, if *self { "true" } else { "false" });
    }
}

impl<T: Words> Words for Vec<T> {
    fn words(&self, out: &mut String) {
        word(out, "[");
        for (place, item) in self.iter().enumerate() {
            if place > 0 {
                word(out, ",");
            }
            item.words(out);
        }
        word(out, "]");
    }
}

impl<A: Words, B: Words> Words for (A, B) {
    fn words(&self, out: &mut String) {
        self.0.words(out);
        word(out, ",");
        self.1.words(out);
    }
}

impl<T: Words> Words for Box<T> {
    fn words(&self, out: &mut String) {
        (**self).words(out);
    }
}

impl Words for Bytes {
    fn words(&self, out: &mut String) {
        word(out, &format!("bytes:{}", hex(&self.0)));
    }
}

impl Words for Digest {
    fn words(&self, out: &mut String) {
        word(out, &format!("digest:{}", hex(&self.0)));
    }
}

impl Words for Key {
    /// The bytes as text where each is a letter, a digit or one of `.`, `_`, `-` and `/`, and in
    /// hexadecimal otherwise.
    fn words(&self, out: &mut String) {
        let bytes = &self.0.0;
        if bytes
            .iter()
            .all(|byte| byte.is_ascii_alphanumeric() || b"._-/".contains(byte))
        {
            let text: String = bytes.iter().map(|byte| char::from(*byte)).collect();
            word(out, &format!("key:{text}"));
        } else {
            word(out, &format!("key:0x{}", hex(bytes)));
        }
    }
}
