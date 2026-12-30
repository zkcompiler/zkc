//! The data of code in hand with its canonical bytes: `Quod.Datum` and `Quod.Codec` in Lean, a
//! table for each type.
//!
//! A position names a value in scope from the nearest one, and a slot, a package or a parameter
//! from the first. It has no bound here, as in Lean: that something stands at it is asked by the
//! check of code and by what runs it. The order of the fields is the order of the bytes.

use crate::bytes::{Bytes, Canonical, ItemKind, Reader, Result};
use crate::table::canonical;
use alloc::{boxed::Box, vec::Vec};
#[cfg(feature = "words")]
use alloc::{format, string::String};
use core::fmt;
use num_bigint::BigUint;

/// The name of something that a vocabulary declares, by its bytes. They need not be text.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Key(pub Bytes);

/// The key as it is said to a person: in quotes, each byte that is no seen character of ASCII
/// written out, and a quote too. So no key says anything in the place of what stands beside it.
impl fmt::Display for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "\"{}\"", self.0.0.escape_ascii())
    }
}

impl Canonical for Key {
    fn read(from: &mut Reader<'_>) -> Result<Self> {
        Bytes::read(from).map(Self)
    }
    fn write(&self, out: &mut Vec<u8>) {
        self.0.write(out);
    }
}

canonical! {
    /// A natural that code computes.
    enum NatExpr: "static expression" {
        /// A literal, which has no bound.
        0 Literal { value: BigUint },
        /// A natural parameter of the definition.
        1 Parameter { position: BigUint },
        /// A public natural in scope, the innermost first.
        2 Index { depth: BigUint },
        /// A sum.
        3 Add { left: Box<NatExpr>, right: Box<NatExpr> },
        /// A difference that stops at zero.
        4 Sub { left: Box<NatExpr>, right: Box<NatExpr> },
        /// A product.
        5 Mul { left: Box<NatExpr>, right: Box<NatExpr> },
        /// A quotient.
        6 Div { left: Box<NatExpr>, right: Box<NatExpr> },
        /// A power.
        7 Pow { base: Box<NatExpr>, exponent: Box<NatExpr> },
        /// The number of bits of a natural.
        8 BitLength { value: Box<NatExpr> },
    }
}

canonical! {
    /// A size in a type: the sum of its terms.
    struct Size mk {
        /// The terms.
        terms: Vec<Term>,
    }
}

canonical! {
    /// A coefficient, times its atoms, times two to its exponent.
    struct Term mk {
        /// The coefficient.
        coefficient: BigUint,
        /// The atoms.
        atoms: Vec<Atom>,
        /// The exponent of two.
        exponent: Size,
    }
}

canonical! {
    /// What a size does not open.
    enum Atom: "atom of a size" {
        /// A natural parameter of the definition.
        0 Parameter { position: BigUint },
        /// A public natural in scope, the innermost first.
        1 Index { depth: BigUint },
        /// The entry of a literal table at a position.
        2 Select { values: Vec<BigUint>, position: Size },
        /// The sum of a body at each position below a count.
        3 Sum { body: Size, count: Size },
    }
}

canonical! {
    /// A written type.
    enum Ty: "type" {
        /// The Booleans.
        0 Bool,
        /// The naturals.
        1 Nat,
        /// The naturals below a bound.
        2 Bounded { bound: Size },
        /// Sequences of bytes.
        3 Bytes,
        /// A type that the vocabulary declares.
        4 Primitive { key: Key },
        /// Sequences of a length.
        5 Sequence { item: Box<Ty>, length: Size },
        /// Tuples.
        6 Tuple { items: Vec<Ty> },
        /// Variants, a case for each type.
        7 Variant { cases: Vec<Ty> },
        /// A family of types of the definition, at arguments.
        8 Parameter { position: BigUint, arguments: Vec<Size> },
        /// Handles of a kind of oracle message, at the naturals and types of the kind.
        9 Handle { kind: Key, naturals: Vec<Size>, types: Vec<Ty> },
    }
}

canonical! {
    /// What a type that is given for a parameter is asked to be.
    enum TypeClass: "class of a type" {
        /// Any type.
        0 Any,
        /// A type of data.
        1 Data,
        /// A type that a coin can be of.
        2 Coin,
    }
}

canonical! {
    /// A family of types among static parameters.
    struct FamilySignature {
        /// The number of its natural arguments.
        arity: BigUint,
        /// Its class.
        bound: TypeClass,
    }
}

canonical! {
    /// The static parameters of a function.
    struct StaticSignature {
        /// The number of naturals.
        naturals: BigUint,
        /// The families of types.
        families: Vec<FamilySignature>,
    }
}

canonical! {
    /// The static parameters of an operation or of a kind.
    struct OperationStatics {
        /// The number of naturals.
        naturals: BigUint,
        /// The class of each type.
        types: Vec<TypeClass>,
    }
}

canonical! {
    /// Static arguments at a use.
    struct StaticArgs {
        /// The naturals.
        naturals: Vec<Size>,
        /// The types, each written over the arguments of its family.
        families: Vec<Ty>,
    }
}

canonical! {
    /// The declaration of a primitive type.
    struct TypeDecl {
        /// Its name.
        key: Key,
        /// Whether a coin can be of it.
        coin: bool,
    }
}

canonical! {
    /// The declaration of a primitive function.
    struct FunctionDecl {
        /// Its name.
        key: Key,
        /// Its static parameters.
        statics: StaticSignature,
        /// The types of its arguments.
        parameters: Vec<Ty>,
        /// The type of its result.
        result: Ty,
        /// Whether it has a domain, outside which the run stops.
        guarded: bool,
        /// Whether nothing implements it, so that only a statement may use it.
        statement_only: bool,
    }
}

canonical! {
    /// An operation of a kind of oracle message.
    enum KindOperation: "operation of a kind" {
        /// Send a message of the kind.
        0 Send,
        /// Receive a message of the kind.
        1 Receive,
        /// Ask a message of the kind at an index.
        2 Query,
    }
}

canonical! {
    /// The name of an operation.
    enum OperationKey: "name of an operation" {
        /// An operation that a vocabulary declares.
        0 Declared { key: Key },
        /// An operation of a kind.
        1 OfKind { kind: Key, operation: KindOperation },
    }
}

canonical! {
    /// The declaration of an operation.
    struct OperationDecl {
        /// Its name.
        key: OperationKey,
        /// Its static parameters.
        statics: OperationStatics,
        /// The types of its arguments.
        parameters: Vec<Ty>,
        /// The type of its reply.
        reply: Ty,
    }
}

canonical! {
    /// The declaration of a kind of oracle message.
    struct KindDecl {
        /// Its name.
        key: Key,
        /// Its static parameters.
        statics: OperationStatics,
        /// The type of a message.
        payload: Ty,
        /// The type of what a query asks.
        index: Ty,
        /// The type of what a query is answered.
        answer: Ty,
        /// The function that reads a message at an index.
        read: Key,
        /// The static arguments of that function.
        read_args: StaticArgs,
    }
}

canonical! {
    /// The declarations that code mentions.
    struct Vocabulary {
        /// The primitive types.
        types: Vec<TypeDecl>,
        /// The primitive functions.
        functions: Vec<FunctionDecl>,
        /// The operations.
        operations: Vec<OperationDecl>,
        /// The kinds of oracle message.
        kinds: Vec<KindDecl>,
    }
}

canonical! {
    /// What a parameter of an interface may be bound to.
    enum InterfaceBound: "bound of an interface" {
        /// Queries alone.
        0 Queries,
        /// Operations that are no communication.
        1 LocalOnly,
        /// Sending.
        2 Sent,
        /// Any operation.
        3 Any,
    }
}

canonical! {
    /// A use of a parameter of an interface, by its position.
    enum InterfaceUse: "use of an interface" {
        /// The operations that it is bound to.
        0 Direct { index: BigUint },
        /// The hearing of what it sends.
        1 Hear { index: BigUint },
    }
}

canonical! {
    /// The operations that something leaves unbound.
    struct Interface {
        /// Operations by name.
        keys: Vec<OperationKey>,
        /// Parameters.
        parameters: Vec<InterfaceUse>,
    }
}

canonical! {
    /// The type of a definition or of a slot for one.
    struct Signature {
        /// The number of its natural parameters.
        naturals: BigUint,
        /// The types of its values.
        parameters: Vec<Ty>,
        /// The type of its result.
        result: Ty,
        /// The operations that it leaves unbound.
        interface: Interface,
    }
}

canonical! {
    /// The type of a package or of a slot for one.
    struct PackageSignature {
        /// The number of its natural parameters.
        naturals: BigUint,
        /// The types of its values.
        parameters: Vec<Ty>,
        /// The type of its state.
        state: Ty,
        /// The operations that it provides.
        provides: Vec<OperationKey>,
        /// The operations that it leaves unbound.
        uses: Interface,
        /// The kinds of whose handles it holds a value.
        holds: Vec<Key>,
    }
}

canonical! {
    /// A value that is computed with no operation. A part that is a position names a value in
    /// scope, but for the position of an item or of a case.
    enum Expression: "expression" {
        /// A function at static arguments and values.
        0 Function { key: Key, statics: StaticArgs, arguments: Vec<BigUint> },
        /// A natural.
        1 Natural { value: NatExpr },
        /// A Boolean.
        2 Boolean { value: bool },
        /// A sequence of bytes.
        3 Bytes { value: Bytes },
        /// A tuple.
        4 Tuple { items: Vec<BigUint> },
        /// The item of a tuple at a position.
        5 Project { tuple: BigUint, position: BigUint },
        /// A value of a variant: the case at a position, with its payload.
        6 Inject { position: BigUint, payload: BigUint },
        /// A sequence.
        7 Sequence { items: Vec<BigUint> },
        /// The natural that names a handle.
        8 HandleName { handle: BigUint },
        /// The handle of a kind that a natural names.
        9 NamedHandle { kind: Key, statics: StaticArgs, name: BigUint },
    }
}

canonical! {
    /// An exit, which ends the run.
    enum Exit: "exit" {
        /// A domain condition failed.
        0 Stop,
        /// The verifier rejects.
        1 Reject,
    }
}

canonical! {
    /// How a branch reads its subject.
    enum BranchForm: "form of a branch" {
        /// A Boolean, the arm of false first.
        0 Boolean,
        /// A natural, the last arm for all that have none.
        1 Natural,
        /// A variant, whose payload the arm has in scope.
        2 Variant,
    }
}

canonical! {
    /// A statement, which binds one value of the type that stands first in it.
    enum Statement: "statement" {
        /// A computed value.
        0 Compute { r#type: Ty, value: Expression },
        /// A call of the definition in a slot.
        1 Call { r#type: Ty, slot: BigUint, naturals: Vec<Size>, arguments: Vec<BigUint> },
        /// An operation.
        2 Op { r#type: Ty, key: OperationKey, statics: StaticArgs, arguments: Vec<BigUint> },
        /// An exit.
        3 Exit { which: Exit },
        /// A branch.
        4 Branch { r#type: Ty, form: BranchForm, subject: BigUint, arms: Vec<Body> },
        /// As many rounds as the bound says, over a carried state and sequences.
        5 Loop {
            r#type: Ty, bound: Size, state: Ty, initial: BigUint, over: Vec<BigUint>, item: Ty,
            body: Body,
        },
        /// At most as many rounds as the bound says, until one gives a result.
        6 Search {
            r#type: Ty, bound: Size, state: Ty, initial: BigUint, over: Vec<BigUint>, result: Ty,
            body: Body,
        },
        /// A body with the operations of a package bound in it.
        7 Run {
            r#type: Ty, body: Body, package: BigUint, naturals: Vec<Size>, arguments: Vec<BigUint>,
            state: BigUint,
        },
    }
}

canonical! {
    /// Statements, and the position of the result after them.
    struct Body mk {
        /// The statements.
        statements: Vec<Statement>,
        /// The position of the result.
        result: BigUint,
    }
}

canonical! {
    /// What a definition and a package share.
    struct Header {
        /// The declarations that it mentions.
        vocabulary: Vocabulary,
        /// The families of types that are bound at linking.
        families: Vec<FamilySignature>,
        /// The parameters of its interfaces, which are bound at linking.
        interfaces: Vec<InterfaceBound>,
        /// The definitions that it calls.
        slots: Vec<Signature>,
        /// The packages that it runs bodies under.
        packages: Vec<PackageSignature>,
    }
}

canonical! {
    /// A definition.
    struct Def {
        /// What it shares with a package.
        header: Header,
        /// Its type.
        signature: Signature,
        /// Its body, with its parameters in scope, the last one nearest.
        body: Body,
    }
}

canonical! {
    /// A package: a state, and a body for each operation that it provides.
    struct Package {
        /// What it shares with a definition.
        header: Header,
        /// The number of its natural parameters.
        naturals: BigUint,
        /// The types of its values.
        parameters: Vec<Ty>,
        /// The type of its state.
        state: Ty,
        /// The operations that it leaves unbound.
        uses: Interface,
        /// Each operation that it provides, with its body.
        operations: Vec<(OperationKey, Body)>,
        /// Each kind that it holds a value of, with the type of the value.
        holds: Vec<(Key, Ty)>,
    }
}

/// A part of a program: a definition or a package.
pub trait Part: Canonical {
    /// The kind of an item that is such a part.
    const ITEM: ItemKind;
    /// The kind of an item that is such a part in use, as a [`Node`](crate::Node).
    const NODE: ItemKind;
    /// The name in Lean of the constructor of such a part in hand.
    #[cfg(feature = "words")]
    const IN_HAND: &'static str;

    /// What a definition and a package share.
    fn header(&self) -> &Header;
}

impl Part for Def {
    const ITEM: ItemKind = ItemKind::Definition;
    const NODE: ItemKind = ItemKind::DefinitionNode;
    #[cfg(feature = "words")]
    const IN_HAND: &'static str = "Resolved.mk";

    fn header(&self) -> &Header {
        &self.header
    }
}

impl Part for Package {
    const ITEM: ItemKind = ItemKind::Package;
    const NODE: ItemKind = ItemKind::PackageNode;
    #[cfg(feature = "words")]
    const IN_HAND: &'static str = "ResolvedPackage.mk";

    fn header(&self) -> &Header {
        &self.header
    }
}

canonical! {
    /// A part in hand: a definition or a package with everything that it leaves to linking.
    struct InHand<P> mk {
        /// The definition or the package.
        code: P,
        /// The number of the naturals of the instance.
        naturals: BigUint,
        /// What its families are bound to.
        families: Vec<Ty>,
        /// What the parameters of its interfaces are bound to.
        interfaces: Vec<Vec<OperationKey>>,
        /// What fills its slots, each at its leading naturals.
        slots: Vec<(Resolved, Vec<Size>)>,
        /// What fills its slots for packages, each at its leading naturals.
        packages: Vec<(ResolvedPackage, Vec<Size>)>,
    }
}

/// Code in hand: a definition with everything that it leaves to linking.
pub type Resolved = InHand<Def>;

/// A package in hand.
pub type ResolvedPackage = InHand<Package>;
