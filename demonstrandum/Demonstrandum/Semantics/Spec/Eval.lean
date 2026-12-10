module

public import Demonstrandum.Semantics.Spec.Signature
public import Quod.Datum.Resolved

/-!
# The interpreter

One interpreter gives code its meaning. The meaning of a definition is a function of the
meanings of what fills its slots: nothing is looked up. The meaning of code in hand, a
definition with its fillers, is that function along the tree of fillers. A call is the meaning of its slot; an
operation is a node; running a body under a package is the fold of the package's handler.

A body runs at naturals, public naturals and values. A statement's
meaning is a process of the value that it binds, on universal values. Where code is not what
its check would accept (a position out of scope, a value of another form, an operation that
is no node, a slot that the environment lacks) the interpreter stops: a stop is an outcome,
and no statement about code holds by it. A loop is the one function of the rounds of a loop,
a search the one of a search, and a body under a package the library's fold of the package's
handler.

The interpreter is by structural recursion on the code, so it unfolds by evaluation: the
meaning of a closed program at an interpretation is a process that the kernel computes.

SKELETON: real, except the cost, a hole. Owed: the decision of a node's fact on the written
types of a statement, for a node whose reply is a long sequence (a node is built here by
deciding the fact on its ground types, which goes through a sequence); the law that the
meaning of checked code never stops by the interpreter's own conditions.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- The meaning of a definition with its families and slots bound: naturals and values to a
process of a value. -/
abbrev Meaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) :=
  List Nat → List (Val I.carrier) → Process I (Val I.carrier)

/-- The meaning of a package with its families and slots bound: at naturals and values, a
handler of the operations with the package's state, which performs operations itself. It
answers the operations that the package provides and passes every other one through. It is no
handler of an exit: a package cannot answer one, so a rejection or a stop under a package
ends the run. It is the library's handler with a state, as a world and a peer are. -/
abbrev PackageMeaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) :=
  List Nat → List (Val I.carrier) →
    QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)

/-- A handler of the operations on the whole signature: an exit passes through. -/
def underPackage {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)) :
    QueryImpl.Stateful (signature I) (signature I) (Val I.carrier) :=
  let exits : QueryImpl control (StateT (Val I.carrier) (Process I)) :=
    ⟨fun exit => liftM (liftM ((signature I).query (.inr exit)) : Process I (control.Range exit))⟩
  handler + exits

/-- What linking binds. -/
structure Environment {vocabulary : Vocabulary} (I : Interpretation vocabulary) where
  /-- The families: the ground type at each list of arguments. -/
  families : List (List Nat → GroundTy)
  slots : List (Meaning I)
  packages : List (PackageMeaning I)

/-! ## Where a body runs

A body runs at the naturals of its definition, the public naturals in scope, the innermost
first, and the values in scope, the latest first. The three are apart, and not one record:
the naturals of a run are numbers where its values are not known, and an expression over
them alone computes. -/

/-- The values at positions, in order; none where a position is out of scope. -/
def valuesAt {α : Type} (values : List α) : List Nat → Option (List α)
  | [] => some []
  | position :: rest =>
    match values[position]?, valuesAt values rest with
    | some value, some others => some (value :: others)
    | _, _ => none

/-- A value, or a stop where there is none. -/
def orStop {vocabulary : Vocabulary} {I : Interpretation vocabulary} {α : Type} :
    Option α → Process I α
  | some value => pure value
  | none => exit .stop

/-- The value of an expression that is bound at `type`; none where a position is out of
scope, a value has not the form that the expression reads, a function has no value, a natural
has no strict value, or a recast is between types that are not one type here. -/
def evalExpression {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals indices : List Nat) (values : List (Val I.carrier))
    (type : Ty) : Expression → Option (Val I.carrier)
  | .function key statics arguments =>
    (statics.naturals.mapM (NatExpr.eval? naturals indices)).bind fun sizes =>
      (valuesAt values arguments).bind
        (I.apply key ⟨sizes, statics.families.map (Ty.family naturals environment.families indices)⟩)
  | .natural value => (value.eval? naturals indices).map .nat
  | .boolean value => some (.bool value)
  | .bytes value => some (.bytes value)
  | .tuple items => (valuesAt values items).map .tuple
  | .project tuple position =>
    match values[tuple]? with
    | some (.tuple items) => items[position]?
    | _ => none
  | .inject position payload => values[payload]?.map (.inject position)
  | .sequence items => (valuesAt values items).map fun found => .sequence found.toArray
  | .recast source value => if source.sameAt naturals type indices then values[value]? else none

/-- The node of an operation of the code at static arguments and values, performed, with its
reply in the universal form; a stop where there is no such node. A natural among the static
arguments is evaluated strictly, as every natural is that code gives: to an operation, a
function, a call, a package or the bound of a loop. A natural with no value is a stop and not
a zero. Total evaluation is of what is written inside a type alone. -/
def evalOperation {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals indices : List Nat) (values : List (Val I.carrier))
    (key : OperationKey) (statics : StaticArgs) (arguments : List Nat) :
    Process I (Val I.carrier) :=
  match (statics.naturals.mapM (NatExpr.eval? naturals indices)).bind fun sizes =>
      (valuesAt values arguments).bind
        (Operation.ofValues? I key sizes
          (statics.families.map (·.eval naturals environment.families indices))) with
  | some operation => encode I.carrier _ <$> perform operation
  | none => exit .stop

mutual

/-- The meaning of a statement where it stands: a process of the value that it binds. -/
def evalStatement {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals : List Nat) :
    Statement → List Nat → List (Val I.carrier) → Process I (Val I.carrier)
  | .compute type value, indices, values =>
    orStop (evalExpression I environment naturals indices values type value)
  | .call _ slot given arguments, indices, values =>
    match environment.slots[slot]?, given.mapM (NatExpr.eval? naturals indices),
        valuesAt values arguments with
    | some callee, some sizes, some found => callee sizes found
    | _, _, _ => exit .stop
  | .op _ key statics arguments, indices, values =>
    evalOperation I environment naturals indices values key statics arguments
  | .exit which, _, _ => exit which
  | .branch _ form subject arms, indices, values =>
    match form, values[subject]? with
    | .boolean, some (.bool false) => evalArm I environment naturals arms 0 indices values
    | .boolean, some (.bool true) => evalArm I environment naturals arms 1 indices values
    | .natural, some (.nat chosen) =>
      evalArm I environment naturals arms (min chosen (arms.length - 1)) indices values
    | .variant, some (.inject position payload) =>
      evalArm I environment naturals arms position indices (payload :: values)
    | _, _ => exit .stop
  | .loop _ bound _ initial _ body, indices, values =>
    match values[initial]?, bound.eval? naturals indices with
    | some start, some count =>
      (fun result => Val.tuple [result.1, .sequence (Array.ofFn result.2)]) <$>
        rounds count (fun index carried =>
          evalBody I environment naturals body (index.val :: indices) (carried :: values) >>= fun
            | .tuple [next, item] => pure (next, item)
            | _ => exit .stop) start
    | _, _ => exit .stop
  | .search _ bound _ initial _ body, indices, values =>
    match values[initial]?, bound.eval? naturals indices with
    | some start, some count =>
      (fun
        | .inl last => Val.inject 0 last
        | .inr result => Val.inject 1 result) <$>
        search count (fun index carried =>
          evalBody I environment naturals body (index :: indices) (carried :: values) >>= fun
            | .inject 0 next => pure (.inl next)
            | .inject 1 result => pure (.inr result)
            | _ => exit .stop) start
    | _, _ => exit .stop
  | .run _ body package given arguments state, indices, values =>
    match environment.packages[package]?, given.mapM (NatExpr.eval? naturals indices),
        valuesAt values arguments, values[state]? with
    | some handler, some sizes, some found, some start =>
      (fun result => Val.tuple [result.1, result.2]) <$>
        (simulateQ (underPackage I (handler sizes found))
          (evalBody I environment naturals body indices values)).run start
    | _, _, _, _ => exit .stop
termination_by structural statement => statement

/-- The meaning of a body where it stands: its statements in order, each value bound for the
ones after it, and then the value at the position of the result. -/
def evalBody {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals : List Nat) :
    Body → List Nat → List (Val I.carrier) → Process I (Val I.carrier)
  | .mk statements result, indices, values =>
    evalStatements I environment naturals statements result indices values
termination_by structural body => body

/-- The meaning of statements in order, and then the value at a position. -/
def evalStatements {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals : List Nat) :
    List Statement → Nat → List Nat → List (Val I.carrier) → Process I (Val I.carrier)
  | [], result, _, values => orStop values[result]?
  | statement :: rest, result, indices, values =>
    evalStatement I environment naturals statement indices values >>= fun value =>
      evalStatements I environment naturals rest result indices (value :: values)
termination_by structural statements => statements

/-- The meaning of the arm at a position; a stop where there is no such arm. -/
def evalArm {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals : List Nat) :
    List Body → Nat → List Nat → List (Val I.carrier) → Process I (Val I.carrier)
  | [], _, _, _ => exit .stop
  | arm :: _, 0, indices, values => evalBody I environment naturals arm indices values
  | _ :: rest, position + 1, indices, values =>
    evalArm I environment naturals rest position indices values
termination_by structural arms => arms

end

/-- The meaning of a definition: its body at its naturals and its parameters, the last one
nearest. A function and an operation are taken by key from the vocabulary of the
interpretation. The definition's own vocabulary is what it assumes of the keys: where the
vocabulary of the interpretation does not hold it, the definition stops. -/
def eval {vocabulary : Vocabulary} (I : Interpretation vocabulary) (environment : Environment I)
    (definition : Def) : Meaning I :=
  fun naturals values =>
    if vocabulary.holds definition.vocabulary then
      evalBody I environment naturals definition.body [] values.reverse
    else exit .stop

/-- The meaning of a package: a handler with the package's state. An operation that the
package provides is answered by the body of that operation: its naturals are the package's
and then the operation's, its families the package's and then the operation's types, and its
values the package's parameters, the state and the operation's arguments. The body gives the
new state and the reply; a reply that does not read at the operation's reply type is a stop.
Every other operation is passed on. -/
def evalPackage {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (package : Package) : PackageMeaning I :=
  fun naturals values =>
    ⟨fun operation => StateT.mk fun state =>
      match package.body? operation.declaration.key with
      | none => (·, state) <$> perform operation
      | some body =>
        if vocabulary.holds package.vocabulary then
          evalBody I { environment with
              families := environment.families ++ operation.statics.families }
            (naturals ++ operation.naturals) body []
            (values ++ state :: encodeAll I.carrier _ operation.arguments).reverse >>= fun
            | .tuple [next, reply] =>
              (·, next) <$> orStop (decode I.carrier operation.reply reply)
            | _ => exit .stop
        else exit .stop⟩

mutual

/-- The meaning of code in hand, an instance: the naturals that it is given are the
instance's own and then the definition's. The meaning is the definition's at its own
naturals, in the environment of the instance's families at the instance's naturals and of
the meanings of what fills its slots and packages, each at its leading naturals there. What
the instance binds its interfaces' parameters to is no part of a meaning: an interface says
which operations a process may hold, and a process holds its operations itself. -/
def meaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) : Resolved → Meaning I
  | .mk code naturals families _ slots packages => fun given =>
    eval I
      ⟨families.map (Ty.family (given.take naturals) [] []),
        meanings I (given.take naturals) slots,
        packageMeanings I (given.take naturals) packages⟩
      code (given.drop naturals)

/-- The meaning of a package in hand. -/
def packageMeaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) : ResolvedPackage → PackageMeaning I
  | .mk code naturals families _ slots packages => fun given =>
    evalPackage I
      ⟨families.map (Ty.family (given.take naturals) [] []),
        meanings I (given.take naturals) slots,
        packageMeanings I (given.take naturals) packages⟩
      code (given.drop naturals)

/-- The meanings of what fills the slots of an instance at the naturals `own`: each filler's
meaning with its leading naturals, at `own`, before the naturals of the call. -/
def meanings {vocabulary : Vocabulary} (I : Interpretation vocabulary) (own : List Nat) :
    List (Resolved × List NatExpr) → List (Meaning I)
  | [] => []
  | (filler, leading) :: rest =>
    (fun given values =>
      match leading.mapM (NatExpr.eval? own []) with
      | some sizes => meaning I filler (sizes ++ given) values
      | none => exit .stop) :: meanings I own rest

/-- The meanings of what fills the packages. -/
def packageMeanings {vocabulary : Vocabulary} (I : Interpretation vocabulary) (own : List Nat) :
    List (ResolvedPackage × List NatExpr) → List (PackageMeaning I)
  | [] => []
  | (filler, leading) :: rest =>
    (fun given values =>
      match leading.mapM (NatExpr.eval? own []) with
      | some sizes => packageMeaning I filler (sizes ++ given) values
      | none => ⟨fun _ => liftM (exit .stop : Process I _)⟩) ::
      packageMeanings I own rest

end

/-- What a cost counts: an operation, or a call of a primitive function. -/
inductive Counted where
  | operation (key : OperationKey)
  | function (key : Key)

set_option warn.sorry false in
/-- The cost of code in hand at naturals: for each thing counted, the most of it on any path
through the code. It is a bound read off the code, with no interpretation and no value: a
loop and a search count their bound and a branch its largest arm. So the cost of a search is
that of every round it may make; how many it makes is a fact about its meaning. It cannot be
a function of the meaning:
two definitions with one meaning may differ in the work they do without an operation.

HOLE(semantics.cost): the body. -/
@[no_expose] def cost (code : Resolved) (naturals : List Nat) : Counted → Nat :=
  sorry

end

end Demonstrandum
