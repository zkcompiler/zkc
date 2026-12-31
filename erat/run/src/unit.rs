//! The units of a deployment: what each declares at its use, and what computes that.
//!
//! What a unit declares is data, which Lean's record of the unit gives at a use. A program holds
//! the declarations of what it takes from a unit, and the two are compared whole before anything is
//! run. What no data gives is here: the functions of a unit and the values of its primitive types,
//! in a row for each unit that declares one ([`Unit`]). Any other unit needs no row: a hash answers
//! its operations. A kind of oracle message is no unit's: the commitment that serves it holds it,
//! as data, and nothing computes it.

use crate::core_functions;
use crate::end::{End, Refused, Run};
use crate::ground::Scope;
use crate::natural::{Limit, Natural};
use crate::operation::core_operation;
use crate::primitive::{Basis, Primitive, Values};
use crate::value::Value;
use alloc::{
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
    vec,
    vec::Vec,
};
use erat_code::{
    Bytes, Digest, FunctionDecl, Key, KindDecl, OperationKey, Ty, UnitName, Vocabulary,
    natural_prefix,
};
use num_bigint::BigUint;

/// A function that is called: its static values, its arguments, and the primitive types that it may
/// make values of. All of it is lent, so a call makes nothing but its naturals: a family of types
/// is read by the function that asks for it, and few do.
#[derive(Debug, Clone, Copy)]
pub struct Call<'a> {
    /// The naturals.
    pub naturals: &'a [Natural],
    /// The families of types, as they are written.
    pub families: &'a [Ty],
    /// What the families are read in.
    pub scope: &'a Scope,
    /// The arguments.
    pub arguments: &'a [&'a Value],
    /// The primitive types of the unit that declares the function, in the order in which it declares
    /// them. A function of the core has none.
    pub types: &'a [Rc<Primitive>],
}

impl Call<'_> {
    /// The limit of the run, which the result is made with.
    pub fn limit(&self) -> Limit {
        self.scope.basis.limit
    }
}

/// What computes a function. That of a unit asks whether a value of a primitive type is of the one
/// that the unit declares in its place, so two units of a run never compute with each other's values.
pub type Function = fn(Call<'_>) -> Run<Value>;

/// What a unit declares at a use, as its record in Lean says it (`Quod.Datum.UnitData`).
#[derive(Debug, Clone)]
pub struct Declared {
    /// The types, the functions and the operations that it declares. It declares no kind.
    pub vocabulary: Vocabulary,
    /// All that these are written over: these, in this order, and what other uses are to declare.
    pub fragment: Vocabulary,
}

impl Declared {
    /// Whether what is declared stands in what it is written over, in the order there, and is no
    /// kind.
    fn stands(&self) -> bool {
        fn in_order<T: PartialEq>(own: &[T], all: &[T]) -> bool {
            all.iter().filter(|one| own.contains(one)).eq(own)
        }
        let (own, all) = (&self.vocabulary, &self.fragment);
        in_order(&own.types, &all.types)
            && in_order(&own.functions, &all.functions)
            && in_order(&own.operations, &all.operations)
            && own.kinds.is_empty()
    }
}

/// What a unit is for in a deployment, whose uses stand in this order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    /// It carries the proof and draws the coins of the verifier.
    Transport,
    /// It commits to the messages of a kind.
    Commitment,
    /// It declares what the protocol itself computes with or asks.
    Protocol,
}

/// What computes a unit that declares functions or primitive types. The name, the version, the part
/// and the meaning are those of the unit's record in Lean (`Quod.Datum.UnitRecord`).
#[derive(Debug)]
pub struct Unit {
    /// Its name.
    pub name: &'static str,
    /// Its version.
    pub version: u32,
    /// What it is for.
    pub part: Part,
    /// The digest of its meaning in Lean, which is computed here: a record that has another digest
    /// means something else. None for a unit without a record.
    pub meaning: Option<Digest>,
    /// The primitive types that it declares at the key and the arguments of a use, in the order in
    /// which it declares them; nothing where it does not take the arguments.
    pub types: fn(&Key, &[BigUint]) -> Option<Vec<Primitive>>,
    /// Its functions at the key of a use, by name: one for each that it declares there.
    pub function: fn(&Key, &[u8]) -> Option<Function>,
}

/// A use of a unit in a deployment. All that the unit declares there is computed here, or is an
/// operation.
#[derive(Debug, Clone)]
pub struct Use {
    /// The key of the use.
    pub key: Key,
    /// The unit.
    pub unit: UnitName,
    /// The arguments.
    pub arguments: Vec<BigUint>,
    /// What the unit declares there.
    pub declared: Declared,
    computed: Option<&'static Unit>,
    primitives: Vec<Rc<Primitive>>,
}

impl Use {
    /// The use of a unit that declares some things there. It is refused:
    ///
    /// - where the unit has a row among some, and the row does not take the arguments, computes
    ///   other primitive types than are declared, or lacks a function that is declared;
    /// - where it has none, and a function or a primitive type is declared;
    /// - where no natural is below the size of a primitive type, or its bytes do not hold each that
    ///   is, whether or not it is a value;
    /// - where what is declared does not stand in what it is written over, or is a kind.
    pub fn new(
        units: &[&'static Unit],
        key: Key,
        unit: UnitName,
        arguments: Vec<BigUint>,
        declared: Declared,
    ) -> Result<Self, Refused> {
        let is_named =
            |row: &&Unit| row.name.as_bytes() == unit.key.0.0 && unit.version == row.version.into();
        let computed = units.iter().copied().find(is_named);
        let types = computed.map_or(Some(vec![]), |row| (row.types)(&key, &arguments));
        let whole = |types: &Vec<Primitive>| {
            let given = types.iter().map(|ty| (&ty.key, ty.ranks().is_some()));
            let own = &declared.vocabulary;
            let function = |one: &FunctionDecl| (computed?.function)(&key, &one.key.0.0);
            own.types.iter().map(|ty| (&ty.key, ty.coin)).eq(given)
                && own.functions.iter().all(|one| function(one).is_some())
                && types.iter().all(Primitive::fits)
                && declared.stands()
        };
        match types.filter(whole) {
            Some(primitives) => Ok(Self {
                key,
                unit,
                arguments,
                declared,
                computed,
                primitives: primitives.into_iter().map(Rc::new).collect(),
            }),
            None => Err(Refused::Unit {
                name: unit.key,
                version: unit.version,
            }),
        }
    }

    /// The row that computes the functions and the primitive types of the unit, if it has one.
    pub fn computed(&self) -> Option<&'static Unit> {
        self.computed
    }
}

/// The units that programs are run with, and the kinds of messages that commitments serve. They
/// stand together: what a unit is written over is declared by another, or is one of the kinds. A
/// program takes what a unit declares by its name alone, so no two units here declare one name, and
/// none declares a name of the core.
#[derive(Debug)]
pub struct Units {
    kinds: Vec<KindDecl>,
    uses: Vec<Use>,
    primitives: Rc<Vec<Rc<Primitive>>>,
    /// What computes each function that a unit declares, with the place of its use.
    functions: BTreeMap<Key, (Function, usize)>,
}

/// The sorts of things that a unit declares by a name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Sort {
    Type,
    Function,
    Operation,
}

/// The names that a vocabulary declares. Things of two sorts may have one name.
fn names(declared: &Vocabulary) -> impl Iterator<Item = (Sort, &Key)> {
    let types = declared.types.iter().map(|one| (Sort::Type, &one.key));
    let functions = declared.functions.iter();
    let functions = functions.map(|one| (Sort::Function, &one.key));
    let operations = declared.operations.iter().filter_map(|one| match &one.key {
        OperationKey::Declared { key } => Some((Sort::Operation, key)),
        OperationKey::OfKind { .. } => None,
    });
    types.chain(functions).chain(operations)
}

/// Whether the core has a thing of a sort with a name. It has no primitive type.
fn in_core((sort, Key(Bytes(name))): (Sort, &Key)) -> bool {
    match sort {
        Sort::Type => false,
        Sort::Function => core_functions::function(name).is_some(),
        Sort::Operation => core_operation(name).is_some(),
    }
}

impl Units {
    /// Some units that stand together beside some kinds. They are refused at a name of the core
    /// that one of them declares, at a name that two of them declare, and at something that one of
    /// them is written over and that neither a unit declares alike nor is one of the kinds.
    pub fn new(kinds: Vec<KindDecl>, uses: Vec<Use>) -> Result<Self, Refused> {
        let mut seen = BTreeSet::new();
        for name in uses.iter().flat_map(|one| names(&one.declared.vocabulary)) {
            if in_core(name) {
                return Err(Refused::Core(name.1.clone()));
            }
            if !seen.insert(name) {
                return Err(Refused::Twice(name.1.clone()));
            }
        }
        let primitives = uses.iter().flat_map(|one| &one.primitives);
        let primitives = Rc::new(primitives.cloned().collect());
        let functions = uses.iter().enumerate().flat_map(|(place, one)| {
            let declared = one.declared.vocabulary.functions.iter();
            declared.filter_map(move |own| {
                let function = (one.computed?.function)(&one.key, &own.key.0.0)?;
                Some((own.key.clone(), (function, place)))
            })
        });
        let functions = functions.collect();
        let units = Self {
            kinds,
            uses,
            primitives,
            functions,
        };
        for one in &units.uses {
            units.declare(&one.declared.fragment, Refused::Over)?;
        }
        Ok(units)
    }

    /// What the types and the values of a run with a limit are made with. The limit is asked of the
    /// arguments of each unit, whether or not the program takes anything from it: a function of a
    /// unit and the test of a value compute with them.
    pub(crate) fn basis(&self, limit: Limit) -> Run<Basis> {
        let mut arguments = self.uses.iter().flat_map(|one| &one.arguments);
        arguments.try_for_each(|number| limit.admit_bits(number.bits()))?;
        Ok(Basis::new(limit, self.primitives.clone()))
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
    /// here, and declared alike, and each of its kinds is one of those here. The first that is not
    /// is refused: a kind as one that no commitment serves, and another thing as is given.
    pub(crate) fn declare(
        &self,
        own: &Vocabulary,
        undeclared: fn(Key) -> Refused,
    ) -> Result<(), Refused> {
        if let Some(key) = self.undeclared(own) {
            return Err(undeclared(key.clone()));
        }
        match own.kinds.iter().find(|kind| !self.kinds.contains(kind)) {
            Some(kind) => Err(Refused::Kind(kind.key.clone())),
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

    /// The function of a name, of the unit that declares it, with the primitive types of that unit.
    pub(crate) fn function(&self, key: &Key) -> Option<(Function, &[Rc<Primitive>])> {
        let (function, place) = self.functions.get(key)?;
        Some((*function, &self.uses.get(*place)?.primitives))
    }
}

/// What computes the units of the library.
pub static LIBRARY: [&Unit; 5] = [&ARITHMETIC, &FLAT, &PRIME_GROUP, &TRANSPORT, &TREE];

/// The unit of the line. Its argument is the width of a slot of a seed. It takes no slots of no
/// bytes, of which every coin would be the same.
pub static TRANSPORT: Unit = Unit {
    name: "transport",
    version: 1,
    part: Part::Transport,
    meaning: Digest::named("0x70e839269ce6b4d14c366e550ccff8c1ab89ff1b5d84446210b3fd01f6032e0b"),
    types: |_, arguments| match arguments {
        [width] if width.bits() > 0 => Some(vec![]),
        _ => None,
    },
    function: |_, name| {
        let found: Function = match name {
            b"seed.slot" => seed_slot,
            b"frames.valid" => frames_valid,
            _ => return None,
        };
        Some(found)
    },
};

const ARGUMENTS: End = End::Fault("the arguments of a function of a unit");

/// The slot of a seed at a position with the next position; nothing past the last slot.
fn seed_slot(call: Call<'_>) -> Run<Value> {
    let [Value::Sequence(seed), Value::Nat(position)] = call.arguments else {
        return Err(ARGUMENTS);
    };
    let Some(slot) = seed.at(position) else {
        return Ok(Value::none());
    };
    let next = position.next(call.limit())?;
    Ok(Value::some(Value::tuple(vec![
        Value::bytes(bytes_of(&slot)?.to_vec(), call.limit())?,
        Value::Nat(next),
    ])))
}

/// Whether bytes are strings end to end, each its length and then its bytes.
fn frames_valid(call: Call<'_>) -> Run<Value> {
    let [Value::Bytes(text)] = call.arguments else {
        return Err(ARGUMENTS);
    };
    let bytes = text.bytes();
    let mut left = &*bytes;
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
fn bytes_of(value: &Value) -> Run<Rc<Vec<u8>>> {
    let Value::Sequence(items) = value else {
        return Err(End::Fault("bytes that are no sequence"));
    };
    items.bytes().ok_or(End::Fault("a byte that is none"))
}

/// The unit of a hash tree as a commitment. Its argument is the number of bytes of a digest, one at
/// least. A program hashes with digests as sequences of bytes, and says them as values of a type of
/// the unit, whose format is the bytes. So the unit has that type and the two functions between
/// them. A number of bytes that no `usize` holds is refused here, and Lean's library takes it.
pub static TREE: Unit = Unit {
    name: "tree",
    version: 1,
    part: Part::Commitment,
    meaning: Digest::named("0x8e9260cf22619c02c87d5fc10a09b8e4f1a50e01e042d62fc7312fab07ffb369"),
    types: |key, arguments| digest(within(key, "tree.digest"), arguments),
    function: |key, name| match under(key, name)? {
        b"tree.pack" => Some(packed),
        b"tree.unpack" => Some(unpacked),
        _ => None,
    },
};

/// The unit of a hash of the whole payload as a commitment, whose digest is as that of the tree.
pub static FLAT: Unit = Unit {
    name: "flat",
    meaning: Digest::named("0x62b8141ae3350771a480eafe6abbff89f4970bdd6894d2b81b5115bebacd8766"),
    types: |key, arguments| digest(within(key, "flat.digest"), arguments),
    function: |key, name| match under(key, name)? {
        b"flat.pack" => Some(packed),
        b"flat.unpack" => Some(unpacked),
        _ => None,
    },
    ..TREE
};

/// The name of a declaration of a use, under the key of the use (`Quod.Datum.Key.within`).
fn within(key: &Key, name: &str) -> Key {
    Key(Bytes([&key.0.0, &b"/"[..], name.as_bytes()].concat()))
}

/// The name that stands under the key of a use, if this one does.
fn under<'n>(key: &Key, name: &'n [u8]) -> Option<&'n [u8]> {
    name.strip_prefix(&key.0.0[..])?.strip_prefix(b"/")
}

/// The type of the digests of so many bytes, each string of them one digest.
fn digest(key: Key, arguments: &[BigUint]) -> Option<Vec<Primitive>> {
    let [width] = arguments else {
        return None;
    };
    let width = usize::try_from(width).ok()?;
    let values = Values::Strings;
    (width > 0).then(|| vec![Primitive { key, width, values }])
}

/// The digest that has some bytes, which are as many as it has.
fn packed(call: Call<'_>) -> Run<Value> {
    let ([bytes], [ty]) = (call.arguments, call.types) else {
        return Err(ARGUMENTS);
    };
    let bytes = bytes_of(bytes)?;
    if bytes.len() != ty.width {
        return Err(ARGUMENTS);
    }
    Value::primitive(ty, BigUint::from_bytes_le(&bytes), call.limit())
}

/// The bytes of a digest.
fn unpacked(call: Call<'_>) -> Run<Value> {
    let [Value::Primitive(ty, digest)] = call.arguments else {
        return Err(ARGUMENTS);
    };
    if !call.types.iter().eq([ty]) {
        return Err(ARGUMENTS);
    }
    let mut bytes = digest.to_bytes_le();
    bytes.resize(ty.width, 0);
    Value::byte_sequence(bytes, call.limit())
}

/// The unit of the integers modulo a number. Its arguments are the modulus and the number of bytes
/// that an integer is written in, which hold each of them. Whether the modulus is a prime is not
/// asked, here or in Lean's library: a theorem over a field proves it of the modulus that it names.
/// So an integer may have no inverse, and there `field.inv` gives zero. A number of bytes that no
/// `usize` holds is refused here, and Lean's library takes it.
pub static ARITHMETIC: Unit = Unit {
    name: "arithmetic",
    version: 1,
    part: Part::Protocol,
    meaning: Digest::named("0xd097c45e5b3eb3637fe558c5e740bdaeaebd37aa9617506e8155cfc44f31b891"),
    types: |_, arguments| {
        let [modulus, width] = arguments else {
            return None;
        };
        Some(vec![Primitive {
            key: Key(Bytes(b"field".to_vec())),
            width: usize::try_from(width).ok()?,
            values: Values::Ranked(modulus.clone()),
        }])
    },
    function: |_, name| {
        let found: Function = match name {
            b"field.of" => |call| match call.arguments {
                [Value::Nat(natural)] => element(&call, natural, Natural::modulo),
                _ => Err(ARGUMENTS),
            },
            b"field.add" => |call| elements(&call, 0, Natural::sum_modulo),
            b"field.inv" => |call| match call.arguments {
                [Value::Primitive(ty, natural)] if call.types.first() == Some(ty) => {
                    element(&call, natural, Natural::inverse_modulo)
                }
                _ => Err(ARGUMENTS),
            },
            b"field.mul" => |call| elements(&call, 0, Natural::product_modulo),
            b"field.sub" => |call| elements(&call, 0, Natural::difference_modulo),
            _ => return None,
        };
        Some(found)
    },
};

/// The unit of a group of residues with its scalars. Its arguments are a modulus, an order, and the
/// numbers of bytes that an element and a scalar are written in. An element is a residue whose
/// power by the order is one; the sum of two elements is the product of the residues, and the
/// multiple by a scalar is the power. A scalar is an integer modulo the order.
///
/// Not asked, here or in Lean's library: whether the modulus and the order are primes, and whether
/// the order divides the modulus less one. A theorem over the group proves it of the numbers that
/// it names. A number of bytes that no `usize` holds is refused here, and Lean's library takes it.
pub static PRIME_GROUP: Unit = Unit {
    name: "prime_group",
    version: 1,
    part: Part::Protocol,
    meaning: Digest::named("0x1c703b51fb9fd33cbe2e6a7ff53b029e12d9f121e432b4c995514cb1b6bb6ca7"),
    types: |_, arguments| {
        let [modulus, order, width, scalar_width] = arguments else {
            return None;
        };
        // Modulo one there is no element: the one residue is zero.
        if modulus.bits() < 2 {
            return None;
        }
        let scalars = Primitive {
            key: Key(Bytes(b"field".to_vec())),
            width: usize::try_from(scalar_width).ok()?,
            values: Values::Ranked(order.clone()),
        };
        let group = Primitive {
            key: Key(Bytes(b"group".to_vec())),
            width: usize::try_from(width).ok()?,
            values: Values::Tested(modulus.clone(), is_element, arguments.to_vec()),
        };
        Some(vec![scalars, group])
    },
    function: |_, name| {
        let found: Function = match name {
            b"field.add" => |call| elements(&call, 0, Natural::sum_modulo),
            b"field.mul" => |call| elements(&call, 0, Natural::product_modulo),
            b"group.add" => |call| elements(&call, 1, Natural::product_modulo),
            b"group.scale" => multiple,
            _ => return None,
        };
        Some(found)
    },
};

/// Whether the power of a residue by the order is one, at the arguments of a use of the group.
fn is_element(residue: &BigUint, arguments: &[BigUint]) -> bool {
    match arguments {
        [modulus, order, ..] => residue.modpow(order, modulus) == BigUint::from(1_u8),
        _ => false,
    }
}

/// The multiple of an element of the group by a scalar.
fn multiple(call: Call<'_>) -> Run<Value> {
    match call.arguments {
        [Value::Primitive(by, scalar), Value::Primitive(ty, residue)]
            if call.types.iter().eq([by, ty]) =>
        {
            let power = residue.power_modulo(scalar, ty.size().ok_or(ARGUMENTS)?)?;
            Ok(Value::Primitive(ty.clone(), power))
        }
        _ => Err(ARGUMENTS),
    }
}

/// The value of the first type of the unit whose natural one natural gives, reduced by the size of
/// the type.
fn element(
    call: &Call<'_>,
    natural: &Natural,
    give: fn(&Natural, &BigUint) -> Run<Natural>,
) -> Run<Value> {
    let ty = call.types.first().ok_or(ARGUMENTS)?;
    let natural = give(natural, ty.size().ok_or(ARGUMENTS)?)?;
    Ok(Value::Primitive(ty.clone(), natural))
}

/// The value whose natural two values give, reduced by the size of their type, which is the one at
/// a position among those of the unit.
fn elements(
    call: &Call<'_>,
    of: usize,
    give: fn(&Natural, &Natural, &BigUint) -> Run<Natural>,
) -> Run<Value> {
    match call.arguments {
        [Value::Primitive(ty, left), Value::Primitive(other, right)]
            if ty == other && call.types.get(of) == Some(ty) =>
        {
            let natural = give(left, right, ty.size().ok_or(ARGUMENTS)?)?;
            Ok(Value::Primitive(ty.clone(), natural))
        }
        _ => Err(ARGUMENTS),
    }
}
