//! The units of the library: what each declares, and what its functions compute.
//!
//! A unit is known by its name and its version. A program holds the declarations of what it takes
//! from a unit, and so does Lean's record of the unit; the two are compared whole before anything
//! is run, and the tests compare those here with Lean's.

use crate::end::{End, Refused, Run};
use crate::ground::Family;
use crate::natural::{Limit, Natural, at_place};
use crate::primitive::{Basis, Primitive};
use crate::value::Value;
use alloc::{boxed::Box, rc::Rc, vec, vec::Vec};
use erat_code::{
    Atom, Bytes, Digest, FunctionDecl, Key, OperationDecl, OperationKey, OperationStatics, Size,
    StaticSignature, Term, Ty, TypeDecl, Vocabulary, natural_prefix,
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

/// What a unit declares at a use, as its record in Lean says it (`Quod.Datum.UnitData`).
#[derive(Debug, Clone)]
pub struct Declared {
    /// The name that it is declared under: that of the unit, or one under the key of the use where
    /// a deployment can use the unit more than once.
    pub name: Key,
    /// The types, the functions, the operations and the kinds that it declares.
    pub vocabulary: Vocabulary,
    /// All that these are written over: these, in this order, and what other uses are to declare.
    pub fragment: Vocabulary,
    /// Each of the primitive types that it declares, with what its values are.
    pub primitives: Vec<Primitive>,
}

impl Declared {
    /// What is written over nothing else.
    pub fn alone(name: Key, vocabulary: Vocabulary, primitives: Vec<Primitive>) -> Self {
        Self {
            name,
            fragment: vocabulary.clone(),
            vocabulary,
            primitives,
        }
    }

    /// Whether what is declared stands in what it is written over, in the order there.
    fn stands(&self) -> bool {
        fn in_order<T: PartialEq>(own: &[T], all: &[T]) -> bool {
            all.iter().filter(|one| own.contains(one)).eq(own)
        }
        let (own, all) = (&self.vocabulary, &self.fragment);
        in_order(&own.types, &all.types)
            && in_order(&own.functions, &all.functions)
            && in_order(&own.operations, &all.operations)
            && in_order(&own.kinds, &all.kinds)
    }
}

/// What a unit is for in a deployment.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Part {
    /// It carries the proof and draws the coins of the verifier.
    Transport,
    /// It commits to the messages of a kind.
    Commitment,
    /// It declares what the protocol itself computes with or asks.
    Protocol,
}

/// A unit at a version, as its record in Lean has it (`Quod.Datum.UnitRecord`), with what computes
/// its functions.
#[derive(Debug)]
pub struct Unit {
    /// Its name.
    pub name: &'static str,
    /// Its version.
    pub version: u32,
    /// What it is for.
    pub part: Part,
    /// How many functions it leaves open, each of which a use answers by the name of a hash.
    pub opens: usize,
    /// The digest of its meaning in Lean, which the functions here compute and the rule of a hash
    /// asks: a record that has another digest means something else, and is not served. None for a
    /// unit without a record.
    pub meaning: Option<Digest>,
    /// What it declares at the key of a use, its arguments and the capacity of a block of coins;
    /// nothing where it does not take them.
    pub declares: fn(&Key, &[BigUint], &BigUint) -> Option<Declared>,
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
    pub declared: Declared,
}

/// The units that programs are run with. They stand together: each is declared under a name of its
/// own, and what one is written over another declares. A program takes what a unit declares by its
/// name alone, so no two units here declare one name.
#[derive(Debug)]
pub struct Units {
    uses: Vec<Use>,
    primitives: Rc<Vec<Rc<Primitive>>>,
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
    /// Some units that stand together. They are refused at a name that two of them declare or are
    /// declared under, and at something that one of them is written over and none declares alike.
    pub fn new(uses: Vec<Use>) -> Result<Self, Refused> {
        let mut under = vec![];
        for name in uses.iter().map(|one| &one.declared.name) {
            if under.contains(&name) {
                return Err(Refused::Under(name.clone()));
            }
            under.push(name);
        }
        let mut seen = vec![];
        for name in uses.iter().flat_map(|one| names(&one.declared.vocabulary)) {
            if seen.contains(&name) {
                return Err(Refused::Twice(name.1.clone()));
            }
            seen.push(name);
        }
        let primitives = uses.iter().flat_map(|one| &one.declared.primitives);
        let primitives = Rc::new(primitives.cloned().map(Rc::new).collect());
        let units = Self { uses, primitives };
        match units.missing() {
            Some(key) => Err(Refused::Over(key.clone())),
            None => Ok(units),
        }
    }

    /// The first thing that a unit here is written over and that none declares alike.
    fn missing(&self) -> Option<&Key> {
        let declared = self.uses.iter().map(|one| &one.declared.vocabulary);
        let kinds: Vec<_> = declared.flat_map(|unit| &unit.kinds).collect();
        self.uses.iter().find_map(|one| {
            let fragment = &one.declared.fragment;
            let kind = fragment.kinds.iter().find(|kind| !kinds.contains(kind));
            let other = self.undeclared(fragment);
            other.or_else(|| kind.map(|kind| &kind.key))
        })
    }

    /// What the types and the values of a run with a limit are made with.
    pub(crate) fn basis(&self, limit: Limit) -> Basis {
        Basis::new(limit, self.primitives.clone())
    }

    /// The first primitive type, function or operation of a vocabulary that no unit here declares
    /// alike.
    fn undeclared<'a>(&self, own: &'a Vocabulary) -> Option<&'a Key> {
        let declared = self.uses.iter().map(|one| &one.declared.vocabulary);
        let has = |of: &dyn Fn(&Vocabulary) -> bool| declared.clone().any(of);
        for ty in &own.types {
            if !has(&|unit| unit.types.contains(ty)) {
                return Some(&ty.key);
            }
        }
        for function in &own.functions {
            if !has(&|unit| unit.functions.contains(function)) {
                return Some(&function.key);
            }
        }
        for operation in &own.operations {
            if !has(&|unit| unit.operations.contains(operation)) {
                let (OperationKey::Declared { key } | OperationKey::OfKind { kind: key, .. }) =
                    &operation.key;
                return Some(key);
            }
        }
        None
    }

    /// Whether each primitive type, function and operation of a vocabulary is declared by a unit
    /// here, and declared alike; the first that is not.
    pub(crate) fn declare(&self, own: &Vocabulary) -> Result<(), Refused> {
        match self.undeclared(own) {
            Some(key) => Err(Refused::Declaration(key.clone())),
            None => Ok(()),
        }
    }

    /// Whether each primitive type that a type is written with is declared by a unit here; the
    /// first that is not.
    pub(crate) fn provide(&self, ty: &Ty) -> Result<(), Refused> {
        match ty {
            Ty::Primitive { key } if !self.primitives.iter().any(|own| own.key == *key) => {
                Err(Refused::Declaration(key.clone()))
            }
            Ty::Sequence { item, .. } => self.provide(item),
            Ty::Tuple { items: types }
            | Ty::Variant { cases: types }
            | Ty::Handle { types, .. } => types.iter().try_for_each(|ty| self.provide(ty)),
            _ => Ok(()),
        }
    }

    /// The function of a name, of the unit that declares it.
    pub(crate) fn function(&self, key: &Key) -> Option<Function> {
        let found = self.uses.iter().find(|one| {
            let mut declared = one.declared.vocabulary.functions.iter();
            declared.any(|own| own.key == *key)
        })?;
        (found.unit.function)(&key.0.0)
    }
}

impl Unit {
    /// A use of the unit at a key and arguments, in a deployment of a capacity. It is refused where
    /// the unit does not take them, where what it declares there does not stand in what that is
    /// written over, or where a primitive type of it has no value or has one that its bytes do not
    /// hold.
    pub fn used(
        &'static self,
        key: Key,
        arguments: Vec<BigUint>,
        capacity: &BigUint,
    ) -> Result<Use, Refused> {
        let declared = (self.declares)(&key, &arguments, capacity);
        let typed = |declared: &Declared| declared.primitives.iter().all(Primitive::fits);
        match declared.filter(Declared::stands).filter(typed) {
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
pub static LIBRARY: [&Unit; 3] = [&ARITHMETIC, &TRANSPORT, &TREE];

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
/// a block may have coins. It takes no slots of no bytes, of which every coin would be the same.
pub static TRANSPORT: Unit = Unit {
    name: "transport",
    version: 1,
    part: Part::Transport,
    opens: 1,
    meaning: Digest::named("0x23dffe83e62e3d4d9049f10efd205e56c66053ecc7ebc85a1d18266a9fcb7f01"),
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

fn transport(_: &Key, arguments: &[BigUint], capacity: &BigUint) -> Option<Declared> {
    let [width] = arguments else {
        return None;
    };
    if width.bits() == 0 {
        return None;
    }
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
    let vocabulary = Vocabulary {
        types: vec![],
        functions: vec![slot, function("frames.valid", 0, vec![Ty::Bytes], Ty::Bool)],
        operations: vec![operation(named("line.hash"), vec![Ty::Bytes], line)],
        kinds: vec![],
    };
    Some(Declared::alone(named("transport"), vocabulary, vec![]))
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
    part: Part::Commitment,
    opens: 1,
    meaning: None,
    declares: tree,
    function: |_| None,
};

fn tree(of: &Key, arguments: &[BigUint], _: &BigUint) -> Option<Declared> {
    let [width] = arguments else {
        return None;
    };
    let digest = || byte_string(literal(width));
    let vocabulary = Vocabulary {
        types: vec![],
        functions: vec![],
        operations: vec![
            operation(within(of, "tree.leaf"), vec![Ty::Bytes], digest()),
            operation(within(of, "tree.node"), vec![digest(), digest()], digest()),
        ],
        kinds: vec![],
    };
    Some(Declared::alone(within(of, "tree"), vocabulary, vec![]))
}

/// The unit of the integers modulo a number. Its arguments are the modulus and the number of bytes
/// that an integer is written in, which hold each of them. Whether the modulus is a prime is not
/// asked, here or in Lean's library: a theorem over a field proves it of the modulus that it names.
/// A number of bytes that no `usize` holds is refused here, and Lean's library takes it.
pub static ARITHMETIC: Unit = Unit {
    name: "arithmetic",
    version: 1,
    part: Part::Protocol,
    opens: 0,
    meaning: Digest::named("0x911f3af6099abc4ab1a222bc01380f59a1705b1105ac3795febd4ded57fa230f"),
    declares: arithmetic,
    function: |name| {
        let found: Function = match name {
            b"field.add" => |call| elements(&call, Natural::sum_modulo),
            b"field.mul" => |call| elements(&call, Natural::product_modulo),
            _ => return None,
        };
        Some(found)
    },
};

fn arithmetic(_: &Key, arguments: &[BigUint], _: &BigUint) -> Option<Declared> {
    let [modulus, width] = arguments else {
        return None;
    };
    let key = named("field");
    let primitive = Primitive {
        key: key.clone(),
        size: modulus.clone(),
        width: usize::try_from(width).ok()?,
    };
    let field = || Ty::Primitive { key: key.clone() };
    let two = |name| function(name, 0, vec![field(), field()], field());
    let vocabulary = Vocabulary {
        types: vec![TypeDecl {
            key: key.clone(),
            coin: true,
        }],
        functions: vec![two("field.add"), two("field.mul")],
        operations: vec![],
        kinds: vec![],
    };
    let name = named("arithmetic");
    Some(Declared::alone(name, vocabulary, vec![primitive]))
}

/// The value at the rank that two values of one type give, reduced by how many the type has.
fn elements(call: &Call<'_>, give: fn(&Natural, &Natural, &BigUint) -> Run<Natural>) -> Run<Value> {
    match call.arguments.as_slice() {
        [Value::Primitive(ty, left), Value::Primitive(other, right)] if ty == other => {
            let rank = give(left, right, &ty.size)?;
            Ok(Value::Primitive(ty.clone(), rank))
        }
        _ => Err(ARGUMENTS),
    }
}
