//! The units of the library: what each declares, and what its functions compute.
//!
//! A unit is known by its name and its version. A program holds the declarations of what it takes
//! from a unit, and so does Lean's record of the unit; the two are compared whole before anything
//! is run, and the tests compare those here with Lean's.

use crate::end::{End, Refused, Run};
use crate::ground::Family;
use crate::natural::{count, sum};
use crate::value::{Text, Value};
use alloc::{boxed::Box, vec, vec::Vec};
use erat_code::{
    Atom, Bytes, FunctionDecl, Key, OperationDecl, OperationKey, OperationStatics, Size,
    StaticSignature, Term, Ty, Vocabulary, natural_prefix,
};
use num_bigint::BigUint;

/// A function that is called: its static values, its arguments, and the limit of the run.
#[derive(Debug)]
pub struct Call<'a> {
    /// The naturals.
    pub naturals: &'a [BigUint],
    /// The families of types.
    pub families: &'a [Family],
    /// The arguments.
    pub arguments: Vec<Value>,
    /// The most bytes of a natural or a string that the function may make.
    pub limit: usize,
}

/// A unit at a version.
#[derive(Debug)]
pub struct Unit {
    /// Its name.
    pub name: &'static str,
    /// Its version.
    pub version: u32,
    /// What it declares at its arguments; nothing where it takes no such arguments.
    pub declarations: fn(&[BigUint]) -> Option<Vocabulary>,
    /// What a function of it gives, by the name of the function.
    pub apply: fn(&[u8], Call<'_>) -> Run<Value>,
}

/// A unit at its arguments.
#[derive(Debug, Clone)]
pub struct Use {
    /// The unit.
    pub unit: &'static Unit,
    /// What it declares at the arguments.
    pub declared: Vocabulary,
}

impl Unit {
    /// The unit at arguments, or why it has none there.
    pub fn at(&'static self, arguments: &[BigUint]) -> Result<Use, Refused> {
        let declared = (self.declarations)(arguments).ok_or_else(|| Refused::Unit {
            name: key(self.name),
            version: self.version.into(),
        })?;
        Ok(Use {
            unit: self,
            declared,
        })
    }
}

/// The units of the library.
pub static LIBRARY: [&Unit; 2] = [&TRANSPORT, &TREE];

/// The unit of some units with a name and a version.
pub fn unit_named(
    units: &[&'static Unit],
    name: &Key,
    version: &BigUint,
) -> Result<&'static Unit, Refused> {
    let mut units = units.iter();
    units
        .find(|unit| unit.name.as_bytes() == name.0.0 && *version == unit.version.into())
        .copied()
        .ok_or_else(|| Refused::Unit {
            name: name.clone(),
            version: version.clone(),
        })
}

fn key(name: &str) -> Key {
    Key(Bytes(name.as_bytes().to_vec()))
}

/// The sum of one term, or of none where the coefficient is zero.
fn one_term(coefficient: BigUint, atoms: Vec<Atom>) -> Size {
    let exponent = Size { terms: vec![] };
    let term = Term {
        coefficient,
        atoms,
        exponent,
    };
    let terms = if term.coefficient.bits() == 0 {
        vec![]
    } else {
        vec![term]
    };
    Size { terms }
}

fn literal(value: &BigUint) -> Size {
    one_term(value.clone(), vec![])
}

fn parameter(position: u8) -> Size {
    let position = position.into();
    one_term(1_u8.into(), vec![Atom::Parameter { position }])
}

/// The type of strings of bytes of a length, each byte a natural below 256.
pub fn byte_string(length: Size) -> Ty {
    let item = Box::new(Ty::Bounded {
        bound: literal(&256_u16.into()),
    });
    Ty::Sequence { item, length }
}

fn function(name: &str, naturals: u8, parameters: Vec<Ty>, result: Ty) -> FunctionDecl {
    FunctionDecl {
        key: key(name),
        statics: StaticSignature {
            naturals: naturals.into(),
            families: vec![],
        },
        parameters,
        result,
        guarded: false,
        statement_only: false,
    }
}

/// An operation with no static parameter.
fn operation(name: &str, parameters: Vec<Ty>, reply: Ty) -> OperationDecl {
    OperationDecl {
        key: OperationKey::Declared { key: key(name) },
        statics: OperationStatics {
            naturals: 0_u8.into(),
            types: vec![],
        },
        parameters,
        reply,
    }
}

/// The type of a seed: slots of bytes.
fn seed(width: Size, capacity: Size) -> Ty {
    let item = Box::new(byte_string(width));
    Ty::Sequence {
        item,
        length: capacity,
    }
}

/// The unit of the line, at the width and the number of the slots of a seed.
pub static TRANSPORT: Unit = Unit {
    name: "transport",
    version: 1,
    declarations: transport_declarations,
    apply: transport,
};

fn transport_declarations(arguments: &[BigUint]) -> Option<Vocabulary> {
    let [width, capacity] = arguments else {
        return None;
    };
    let empty = Ty::Tuple { items: vec![] };
    let found = Ty::Tuple {
        items: vec![Ty::Bytes, Ty::Nat],
    };
    let slot = function(
        "seed.slot",
        2,
        vec![seed(parameter(0), parameter(1)), Ty::Nat],
        Ty::Variant {
            cases: vec![empty, found],
        },
    );
    let line = seed(literal(width), literal(capacity));
    Some(Vocabulary {
        types: vec![],
        functions: vec![slot, function("frames.valid", 0, vec![Ty::Bytes], Ty::Bool)],
        operations: vec![operation("line.hash", vec![Ty::Bytes], line)],
        kinds: vec![],
    })
}

fn transport(name: &[u8], call: Call<'_>) -> Run<Value> {
    match (name, call.arguments.as_slice()) {
        (b"frames.valid", [Value::Bytes(text)]) => Ok(Value::Bool(are_frames(text.as_slice()))),
        (b"seed.slot", [Value::Sequence(seed), Value::Nat(position)]) => {
            let Some(slot) = count(position).ok().and_then(|place| seed.get(place)) else {
                return Ok(Value::none());
            };
            let next = Value::Nat(sum(position.clone(), 1_u8.into()));
            let bytes = Value::Bytes(Text::new(bytes_of(slot)?));
            Ok(Value::some(Value::tuple(vec![bytes, next])))
        }
        _ => Err(End::Fault("no function of the unit, or its arguments")),
    }
}

/// The bytes of a sequence of naturals below 256.
fn bytes_of(value: &Value) -> Run<Vec<u8>> {
    let Value::Sequence(items) = value else {
        return Err(End::Fault("bytes that are no sequence"));
    };
    let byte = |item: &Value| match item {
        Value::Nat(value) => u8::try_from(value).ok(),
        _ => None,
    };
    let bytes = items.iter().map(byte).collect::<Option<_>>();
    bytes.ok_or(End::Fault("a byte that is none"))
}

/// Whether bytes are strings end to end, each its length and then its bytes.
fn are_frames(mut bytes: &[u8]) -> bool {
    while !bytes.is_empty() {
        let after = natural_prefix(bytes)
            .and_then(|(length, rest)| rest.get(usize::try_from(length).ok()?..));
        match after {
            Some(rest) => bytes = rest,
            None => return false,
        }
    }
    true
}

/// The unit of the hash tree, at the width of a digest.
pub static TREE: Unit = Unit {
    name: "tree",
    version: 1,
    declarations: tree_declarations,
    apply: |_, _| Err(End::Fault("a function of a unit that has none")),
};

fn tree_declarations(arguments: &[BigUint]) -> Option<Vocabulary> {
    let [width] = arguments else {
        return None;
    };
    let digest = || byte_string(literal(width));
    Some(Vocabulary {
        types: vec![],
        functions: vec![],
        operations: vec![
            operation("tree.leaf", vec![Ty::Bytes], digest()),
            operation("tree.node", vec![digest(), digest()], digest()),
        ],
        kinds: vec![],
    })
}
