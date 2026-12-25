//! The units of the library: what each declares, and what its functions compute.
//!
//! A unit is known by its name and its version. A program holds the declarations of what it takes
//! from a unit, and so does Lean's record of the unit; the two are compared whole before anything
//! is run, and the tests compare those here with Lean's.

use crate::end::{End, Refused, Run};
use crate::ground::Family;
use crate::natural::{Limit, Natural, at_place};
use crate::value::Value;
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
    pub naturals: &'a [Natural],
    /// The families of types.
    pub families: &'a [Family],
    /// The arguments.
    pub arguments: Vec<Value>,
    /// The limit of the run, which the result is made with.
    pub limit: Limit,
}

/// What computes a function.
pub type Function = fn(Call<'_>) -> Run<Value>;

/// A unit at a version.
#[derive(Debug)]
pub struct Unit {
    /// Its name.
    pub name: &'static str,
    /// Its version.
    pub version: u32,
    /// What it declares at the key of a use, its arguments and the capacity of a block of coins;
    /// nothing where it does not take them.
    pub declares: fn(&Key, &[BigUint], &BigUint) -> Option<Vocabulary>,
    /// Its functions by name: one for each that it declares.
    pub function: fn(&[u8]) -> Option<Function>,
}

/// A use of a unit in a deployment.
#[derive(Debug, Clone)]
pub struct Use {
    /// The key of the use.
    pub key: Key,
    /// The unit.
    pub unit: &'static Unit,
    /// The arguments.
    pub arguments: Vec<BigUint>,
    /// What the unit declares there.
    pub declared: Vocabulary,
}

/// The units that programs are run with. A program takes what a unit declares by its name alone,
/// so no two units here declare one name.
#[derive(Debug)]
pub struct Units {
    uses: Vec<Use>,
}

/// The names that a vocabulary declares, each kind of thing with a number of its own. A kind of
/// oracle message is not among them: no unit computes one.
fn names(declared: &Vocabulary) -> impl Iterator<Item = (u8, &Key)> {
    let types = declared.types.iter().map(|one| (0, &one.key));
    let functions = declared.functions.iter().map(|one| (1, &one.key));
    let operations = declared.operations.iter().filter_map(|one| match &one.key {
        OperationKey::Declared { key } => Some((2, key)),
        OperationKey::OfKind { .. } => None,
    });
    types.chain(functions).chain(operations)
}

impl Units {
    /// Some units, or the name that two of them declare.
    pub fn new(uses: Vec<Use>) -> Result<Self, Refused> {
        let mut seen = vec![];
        for name in uses.iter().flat_map(|one| names(&one.declared)) {
            if seen.contains(&name) {
                return Err(Refused::Twice(name.1.clone()));
            }
            seen.push(name);
        }
        Ok(Self { uses })
    }

    /// Whether each primitive type, function and operation of a vocabulary is declared by a unit
    /// here, and declared alike; the first that is not.
    pub(crate) fn declare(&self, own: &Vocabulary) -> Result<(), Refused> {
        let has = |of: &dyn Fn(&Vocabulary) -> bool| self.uses.iter().any(|one| of(&one.declared));
        for ty in &own.types {
            if !has(&|unit| unit.types.contains(ty)) {
                return Err(Refused::Declaration(ty.key.clone()));
            }
        }
        for function in &own.functions {
            if !has(&|unit| unit.functions.contains(function)) {
                return Err(Refused::Declaration(function.key.clone()));
            }
        }
        for operation in &own.operations {
            if !has(&|unit| unit.operations.contains(operation)) {
                let (OperationKey::Declared { key } | OperationKey::OfKind { kind: key, .. }) =
                    &operation.key;
                return Err(Refused::Declaration(key.clone()));
            }
        }
        Ok(())
    }

    /// The function of a name, of the unit that declares it.
    pub(crate) fn function(&self, key: &Key) -> Option<Function> {
        let declares = |one: &&Use| one.declared.functions.iter().any(|own| own.key == *key);
        let found = self.uses.iter().find(declares)?;
        (found.unit.function)(&key.0.0)
    }
}

impl Unit {
    /// A use of the unit at a key and arguments, in a deployment of a capacity. It is refused where
    /// the unit does not take them.
    pub fn used(
        &'static self,
        key: Key,
        arguments: Vec<BigUint>,
        capacity: &BigUint,
    ) -> Result<Use, Refused> {
        match (self.declares)(&key, &arguments, capacity) {
            Some(declared) => Ok(Use {
                key,
                unit: self,
                arguments,
                declared,
            }),
            None => Err(Refused::Unit {
                name: named(self.name),
                version: self.version.into(),
            }),
        }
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

fn named(name: &str) -> Key {
    Key(Bytes(name.as_bytes().to_vec()))
}

/// The key of a declaration of a use: the key of the use, a slash and the name.
fn within(of: &Key, name: &str) -> Key {
    Key(Bytes([&of.0.0, b"/".as_slice(), name.as_bytes()].concat()))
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
        key: named(name),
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
fn operation(key: Key, parameters: Vec<Ty>, reply: Ty) -> OperationDecl {
    OperationDecl {
        key: OperationKey::Declared { key },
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

/// The unit of the line. Its argument is the width of a slot of a seed, which has as many slots as
/// a block may have coins.
pub static TRANSPORT: Unit = Unit {
    name: "transport",
    version: 1,
    declares: transport,
    function: |name| {
        let found: Function = match name {
            b"seed.slot" => seed_slot,
            b"frames.valid" => frames_valid,
            _ => return None,
        };
        Some(found)
    },
};

fn transport(_: &Key, arguments: &[BigUint], capacity: &BigUint) -> Option<Vocabulary> {
    let [width] = arguments else {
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
        operations: vec![operation(named("line.hash"), vec![Ty::Bytes], line)],
        kinds: vec![],
    })
}

const ARGUMENTS: End = End::Fault("the arguments of a function of a unit");

/// The slot of a seed at a position with the next position; nothing past the last slot.
fn seed_slot(call: Call<'_>) -> Run<Value> {
    let [Value::Sequence(seed), Value::Nat(position)] = call.arguments.as_slice() else {
        return Err(ARGUMENTS);
    };
    let Some(slot) = at_place(seed, position) else {
        return Ok(Value::none());
    };
    let next = position.next(call.limit)?;
    let bytes = Value::bytes(bytes_of(slot)?, call.limit)?;
    Ok(Value::some(Value::tuple(vec![bytes, Value::Nat(next)])))
}

/// Whether bytes are strings end to end, each its length and then its bytes.
fn frames_valid(call: Call<'_>) -> Run<Value> {
    let [Value::Bytes(text)] = call.arguments.as_slice() else {
        return Err(ARGUMENTS);
    };
    let mut left = text.as_slice();
    while !left.is_empty() {
        let after = natural_prefix(left)
            .and_then(|(length, rest)| rest.get(usize::try_from(length).ok()?..));
        match after {
            Some(rest) => left = rest,
            None => return Ok(Value::Bool(false)),
        }
    }
    Ok(Value::Bool(true))
}

/// The bytes of a sequence of naturals below 256.
fn bytes_of(value: &Value) -> Run<Vec<u8>> {
    let Value::Sequence(items) = value else {
        return Err(End::Fault("bytes that are no sequence"));
    };
    let byte = |item: &Value| match item {
        Value::Nat(value) => u8::try_from(&**value).ok(),
        _ => None,
    };
    let bytes = items.iter().map(byte).collect::<Option<_>>();
    bytes.ok_or(End::Fault("a byte that is none"))
}

/// The unit of the hash tree. Its argument is the width of a digest. Its operations are declared
/// under the key of the use, so two uses of it are two trees.
pub static TREE: Unit = Unit {
    name: "tree",
    version: 1,
    declares: tree,
    function: |_| None,
};

fn tree(of: &Key, arguments: &[BigUint], _: &BigUint) -> Option<Vocabulary> {
    let [width] = arguments else {
        return None;
    };
    let digest = || byte_string(literal(width));
    Some(Vocabulary {
        types: vec![],
        functions: vec![],
        operations: vec![
            operation(within(of, "tree.leaf"), vec![Ty::Bytes], digest()),
            operation(within(of, "tree.node"), vec![digest(), digest()], digest()),
        ],
        kinds: vec![],
    })
}
