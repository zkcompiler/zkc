"""The mistakes that `check_native_tests.py` seeds in copies of the native side.

Each is what it is, the source under `erat/`, the text there, and the text that is put for it. The
parts of a text between `|` follow each other in the source, with anything between them.
"""

from __future__ import annotations

Mistake = tuple[str, str, str, str]

# Two tags, or two neighbouring fields, of one shape: the bytes are written back as they were.
EXCHANGED: tuple[Mistake, ...] = (
    ("the tags of the exits", "code/src/code.rs", "0 Stop,|1 Reject,", "1 Stop,|0 Reject,"),
    ("the tags of a send and a receive", "code/src/code.rs", "0 Send,|1 Receive,", "1 Send,|0 Receive,"),
    ("the tags of a sum and a difference", "code/src/code.rs", "3 Add|4 Sub", "4 Add|3 Sub"),
    ("the tags of a tuple and a variant type", "code/src/code.rs", "6 Tuple { items: Vec<Ty> }|7 Variant",
     "7 Tuple { items: Vec<Ty> }|6 Variant"),
    ("the tags of the naturals and of bytes", "code/src/code.rs", "1 Nat,|3 Bytes,", "3 Nat,|1 Bytes,"),
    ("the fields `guarded` and `statement_only`", "code/src/code.rs", "guarded: bool,|statement_only: bool,",
     "statement_only: bool,|guarded: bool,"),
)
READER: tuple[Mistake, ...] = (
    ("a longer form of a natural is read", "code/src/bytes.rs", "digits.len() > 1 &&", "false &&"),
    ("a natural is cut to 63 bits", "code/src/bytes.rs", "BigUint::from_radix_le(&digits, 128)",
     "BigUint::from_radix_le(digits.get(..9).unwrap_or(&digits), 128)"),
    ("a natural is cut to 84 bits", "code/src/bytes.rs", "BigUint::from_radix_le(&digits, 128)",
     "BigUint::from_radix_le(digits.get(..12).unwrap_or(&digits), 128)"),
    ("a natural is cut to 126 bits", "code/src/bytes.rs", "BigUint::from_radix_le(&digits, 128)",
     "BigUint::from_radix_le(digits.get(..18).unwrap_or(&digits), 128)"),
    ("a natural is cut to 259 bits", "code/src/bytes.rs", "BigUint::from_radix_le(&digits, 128)",
     "BigUint::from_radix_le(digits.get(..37).unwrap_or(&digits), 128)"),
    ("a count above the bytes left is read", "code/src/bytes.rs", "*count <= self.left.len()",
     "*count > 0 || true"),
    ("a count of one above the bytes left is read", "code/src/bytes.rs", "*count <= self.left.len()",
     "*count <= self.left.len().saturating_add(1)"),
    ("a list takes room by its count", "code/src/bytes.rs",
     "let mut items = vec![];\n        for _ in 0..from.count()? {",
     "let count = from.count()?;\n        let mut items = Self::with_capacity(count);\n"
     "        for _ in 0..count {"),
    ("bytes that are left are not seen", "code/src/bytes.rs", "if from.left.is_empty()", "if true"),
    ("the version is not looked at", "code/src/bytes.rs", "if version != BigUint::from(VERSION)",
     "if false"),
    ("a version of a million or more is read", "code/src/bytes.rs", "if version != BigUint::from(VERSION)",
     "if version != BigUint::from(VERSION) && version < BigUint::from(1_000_000_u32)"),
    ("nesting has no limit", "code/src/bytes.rs", "if self.depth >= DEPTH", "if false"),
    ("nesting has a limit of one level more", "code/src/bytes.rs", "if self.depth >= DEPTH",
     "if self.depth > DEPTH"),
    ("nesting has half the limit", "code/src/bytes.rs", "if self.depth >= DEPTH",
     "if self.depth >= DEPTH / 2"),
    ("a level that was left still counts", "code/src/bytes.rs", "self.depth.saturating_sub(1)",
     "self.depth"),
    ("any tag but zero is true", "code/src/bytes.rs", "Ok(1) => Ok(true),\n            Ok(tag) =>",
     "Ok(1..) => Ok(true),\n            #[allow(unreachable_patterns)]\n            Ok(tag) =>"),
    ("a refusal names another kind", "code/src/code.rs", '"class of a type"', '"type"'),
    ("a natural is written up to its digit 12", "code/src/bytes.rs",
     "out.extend(digits.into_iter().map(|digit| digit | 128));",
     "out.extend(digits.into_iter().take(11).map(|digit| digit | 128));"),
    ("a count is written with one more", "code/src/bytes.rs", "write_count(self.0.len(), out)",
     "write_count(self.0.len().saturating_add(1), out)"),
)
