module

public import Demonstrandum.Semantics.Spec.Kind
public import Demonstrandum.Semantics.Spec.Turns
public import Quod.Datum.Resolved

/-!
# The interpreter

One interpreter gives code its meaning. The meaning of a definition is a function of the
meanings of what fills its slots: nothing is looked up. The meaning of code in hand, a
definition with its fillers, is that function along the tree of fillers. A call is the
meaning of its slot; an operation is a node; running a body under a package is the fold of
the package's handler. What each construct that holds code does is one function of the
meanings of that code, and the recursion on the code hands each construct those meanings and
does nothing else.

A body runs at naturals, public naturals and values. A statement's meaning is a process of
the value that it binds, on universal values. Where code is not what its check would accept
(a position out of scope, a value of another form, a key with no declaration, static values
that are no node's, a slot that the environment lacks, a count of naturals or of values that
is not the declared one) the run ends with a *fault*. Where a domain condition of the run
fails (a guarded function outside its domain, a natural with no strict value over what is in
scope) it ends with a *stop*, as it does where code asks for one. Both are outcomes, and no
statement about code holds by either. Each refusal is classed where it is made: a fault is
what a check of the written code and its instance is to exclude, and a refusal of which that
is not known is a stop. A loop is the one function of the rounds of a loop, a search the one
of a search, and a body under a package the library's fold of the package's handler.

A package is installed where a body is run under it: at naturals that have no value, at a
count that is not its own, or where the interpretation's vocabulary does not hold the
package's, there is no handler and the run ends there, whether or not the body performs an
operation. What fills a slot is used at its call, and ends the run there.

The interpreter is by structural recursion on the code, so it unfolds by evaluation: the
meaning of a closed program at an interpretation is a process that the kernel computes.

SKELETON: real. Owed: the decision of a node's fact on the written types of a statement, for
a node whose reply is a long sequence: a node is built here by deciding the fact on its ground
types, which goes through a sequence, while every use of an operation in checked code is a
node at every run (`Demonstrandum.admits_of_check`). The law that the meaning of checked code
in hand (`Resolved.checked`) never ends with a fault is `Demonstrandum.meaning_safe`
(`Demonstrandum.Semantics.Checked.Law`), in the terms of
`Demonstrandum.Semantics.Checked.Safe`.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- The meaning of a definition with its families and slots bound: naturals and values to a
process of a value. -/
abbrev Meaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) :=
  List Nat → List (Val I.carrier) → Process I (Val I.carrier)

/-- The table of a package: a label and a value for each handle that was made of a kind that
the package holds, in the order in which they were made. The name of such a handle is its
place in the table, over all the kinds that the package holds. The table is no value of code. -/
abbrev HeldTable {vocabulary : Vocabulary} (I : Interpretation vocabulary) :=
  List (OracleLabel × Val I.carrier)

/-- The value held at a name for a label; none past the end of the table and none at a handle of
another label. -/
def HeldTable.at? {vocabulary : Vocabulary} {I : Interpretation vocabulary} (table : HeldTable I)
    (label : OracleLabel) (name : Nat) : Option (Val I.carrier) :=
  match table[name]? with
  | some (found, value) => if found = label then some value else none
  | none => none

/-- What is held at a name for a label is the value of the table's entry there, where that entry is
of the label. -/
theorem HeldTable.at?_eq_some {vocabulary : Vocabulary} {I : Interpretation vocabulary}
    {table : HeldTable I} {label : OracleLabel} {name : Nat} {value : Val I.carrier} :
    table.at? label name = some value ↔ table[name]? = some (label, value) := by
  unfold HeldTable.at?
  split
  · rename_i found held here
    rw [here]
    by_cases same : found = label <;> simp [same]
  · rename_i here
    simp [here]

/-- What is held at a name in a table that is written item by item: the value written of the item
there, where its label is the one asked. -/
theorem HeldTable.at?_map {vocabulary : Vocabulary} {I : Interpretation vocabulary} {α : Type}
    (entry : α → OracleLabel × Val I.carrier) (items : List α) (label : OracleLabel) (name : Nat) :
    HeldTable.at? (items.map entry) label name = (items[name]?).bind fun item =>
      if (entry item).1 = label then some (entry item).2 else none := by
  unfold HeldTable.at?
  rw [List.getElem?_map]
  cases items[name]? <;> rfl

/-- What the interpreter keeps of a package while a body runs under it: the package's state, a
value of code, and the table of what the package holds. -/
abbrev PackageState {vocabulary : Vocabulary} (I : Interpretation vocabulary) :=
  Val I.carrier × HeldTable I

/-- The meaning of a package with its families and slots bound: at naturals and values, a
handler of the operations with the package's state and its table, which performs operations
itself; or the end of the run where the package cannot be installed there. The handler answers the
operations that the package provides and passes every other one through. It is no handler of
an end: a package cannot answer one, so a rejection, a stop or a fault under a package ends
the run. It is the library's handler with a state, as a world and a peer are. -/
abbrev PackageMeaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) :=
  List Nat → List (Val I.carrier) →
    Except Ending (QueryImpl.Stateful (signature I) (operations I) (PackageState I))

/-- A handler of the operations on the whole signature: an exit passes through. The handler may
have a state of any type. -/
def underPackage {vocabulary : Vocabulary} (I : Interpretation vocabulary) {σ : Type}
    (handler : QueryImpl.Stateful (signature I) (operations I) σ) :
    QueryImpl.Stateful (signature I) (signature I) σ :=
  let exits : QueryImpl control (StateT σ (Process I)) :=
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

/-- A value, or the end of the run where there is none. -/
def orEnd {vocabulary : Vocabulary} {I : Interpretation vocabulary} {α : Type} :
    Except Ending α → Process I α
  | .ok value => pure value
  | .error which => exit which

/-- The strict value of a natural that code gives. Where it has none, the end is a fault if a
position of the expression is out of scope, which is read off the code, and a stop otherwise:
a subtraction below zero or a division by zero, at the naturals of this run. -/
def strict (naturals indices : List Nat) (value : NatExpr) : Except Ending Nat :=
  match value.eval? naturals indices with
  | some size => .ok size
  | none => .error (if value.wellScoped naturals.length indices.length then .stop else .fault)

/-- The value of a size that code gives: a static natural of a use, the bound of a loop. It is
the reading of a size (`Quod.Datum.Size.at?`); a size has a value at every natural, so the one
end is a fault, where a position of the size is out of scope, which is read off the code. -/
def sized (naturals indices : List Nat) (size : Size) : Except Ending Nat :=
  match size.at? naturals indices with
  | some value => .ok value
  | none => .error .fault

/-- The value of an expression. A fault where a position is out of
scope, a value has not the form that the expression reads, or a function has no declaration
or is given what does not read; a stop where a guarded function has no value or a natural
has no strict value over what is in scope. The two expressions of a provider convert between
a handle and the natural that names it: the name of a handle, and the handle of the written
kind at the written static arguments, read where the body runs, that a natural names. -/
def evalExpression {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals indices : List Nat) (values : List (Val I.carrier)) :
    Expression → Except Ending (Val I.carrier)
  | .function key statics arguments => do
    let sizes ← statics.naturals.mapM (sized naturals indices)
    let found ← inScope (valuesAt values arguments)
    I.apply key ⟨sizes, statics.families.map (Ty.family naturals environment.families indices)⟩
      found
  | .natural value => .nat <$> strict naturals indices value
  | .boolean value => .ok (.bool value)
  | .bytes value => .ok (.bytes value)
  | .tuple items => .tuple <$> inScope (valuesAt values items)
  | .project tuple position =>
    match values[tuple]? with
    | some (.tuple items) => inScope items[position]?
    | _ => .error .fault
  | .inject position payload => .inject position <$> inScope values[payload]?
  | .sequence items => (fun found => .sequence found.toArray) <$> inScope (valuesAt values items)
  | .handleName handle =>
    match values[handle]? with
    | some (.handle _ _ _ name) => .ok (.nat name)
    | _ => .error .fault
  | .namedHandle kind statics name => do
    let sizes ← statics.naturals.mapM (sized naturals indices)
    match values[name]? with
    | some (.nat named) =>
      .ok (.handle kind sizes (statics.families.map (·.eval naturals environment.families indices))
        named)
    | _ => .error .fault

/-- The node of an operation of the code at static arguments and values, performed, with its
reply in the universal form; the end of the run where there is no such node. A natural among
the static arguments is a size, as every natural is that code gives to an operation, a
function, a call, a package or the bound of a loop: it has its value where it is in scope,
and out of scope it is an end and not a zero. -/
def evalOperation {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals indices : List Nat) (values : List (Val I.carrier))
    (key : OperationKey) (statics : StaticArgs) (arguments : List Nat) :
    Process I (Val I.carrier) :=
  match (do
      let sizes ← statics.naturals.mapM (sized naturals indices)
      let found ← inScope (valuesAt values arguments)
      Operation.ofValues I key sizes
        (statics.families.map (·.eval naturals environment.families indices)) found :
      Except Ending (Operation I)) with
  | .ok operation => encode I.carrier _ <$> perform operation
  | .error which => exit which

/-! ## The meaning of a construct, of the meanings of its parts

Each construct that holds code has its meaning as a function of the meanings of the code that
it holds: a call of the callee's, a branch of its arms', a loop and a search of one round's, a
body under a package of the body's. The interpreter below is the recursion that hands each
of them the meanings of the parts; what a construct does is said here once, and a law of a
construct is a law of its function, whatever the parts are. -/

/-- The meaning of a call: the meaning that fills the slot, at the naturals and the values
that the call gives. -/
def callMeaning {vocabulary : Vocabulary} {I : Interpretation vocabulary}
    (environment : Environment I) (naturals indices : List Nat) (values : List (Val I.carrier))
    (position : Nat) (static : List Size) (arguments : List Nat) :
    Process I (Val I.carrier) :=
  match (do
      let callee ← inScope environment.slots[position]?
      let sizes ← static.mapM (sized naturals indices)
      let found ← inScope (valuesAt values arguments)
      pure (callee, sizes, found) : Except Ending _) with
  | .ok (callee, sizes, found) => callee sizes found
  | .error which => exit which

/-- The meaning of a branch, of the meaning of the arm at each position: a boolean takes the
first arm when false and the second when true; a natural takes its arm, and the last of
`count` arms beyond them; a variant takes the arm of its case, with the payload bound. -/
def branchMeaning {vocabulary : Vocabulary} {I : Interpretation vocabulary}
    (form : BranchForm) (subject : Option (Val I.carrier)) (count : Nat)
    (values : List (Val I.carrier))
    (arm : Nat → List (Val I.carrier) → Process I (Val I.carrier)) : Process I (Val I.carrier) :=
  match form, subject with
  | .boolean, some (.bool false) => arm 0 values
  | .boolean, some (.bool true) => arm 1 values
  | .natural, some (.nat chosen) => arm (min chosen (count - 1)) values
  | .variant, some (.inject position payload) => arm position (payload :: values)
  | _, _ => exit .fault

/-- The items at a position of values that are sequences, in order; none where a value is no
sequence or has no item there. -/
def itemsAt {carrier : Key → Type} (sequences : List (Val carrier)) (position : Nat) :
    Option (List (Val carrier)) :=
  sequences.mapM fun
    | .sequence items => items[position]?
    | _ => none

/-- The meaning of a loop, of the meaning of one round at the rounds done, the rounds after,
a carried value and the items at the round of the sequences that the loop reads: the rounds
in order from the initial value, each giving the next carried value and an item; the last
carried value and the items. A fault where a value that the loop reads is no sequence or has
no item at a round. -/
def loopMeaning {vocabulary : Vocabulary} {I : Interpretation vocabulary}
    (naturals indices : List Nat) (values : List (Val I.carrier)) (bound : Size)
    (initial : Nat) (over : List Nat)
    (round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)) :
    Process I (Val I.carrier) :=
  match (do
      let start ← inScope values[initial]?
      let count ← sized naturals indices bound
      let read ← inScope (valuesAt values over)
      pure (start, count, read) : Except Ending _) with
  | .ok (start, count, read) =>
    (fun result => Val.tuple [result.1, .sequence (Array.ofFn result.2)]) <$>
      rounds count (fun index carried =>
        match itemsAt read index.val with
        | some items =>
          round index.val (count - index.val - 1) carried items >>= fun
            | .tuple [next, item] => pure (next, item)
            | _ => exit .fault
        | none => exit .fault) start
  | .error which => exit which

/-- The meaning of a search, of the meaning of one round at the rounds done, the rounds
after, a carried value and the items at the round of the sequences that the search reads:
the rounds in order until one gives a result; the result, or the last carried value where
none does. -/
def searchMeaning {vocabulary : Vocabulary} {I : Interpretation vocabulary}
    (naturals indices : List Nat) (values : List (Val I.carrier)) (bound : Size)
    (initial : Nat) (over : List Nat)
    (round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)) :
    Process I (Val I.carrier) :=
  match (do
      let start ← inScope values[initial]?
      let count ← sized naturals indices bound
      let read ← inScope (valuesAt values over)
      pure (start, count, read) : Except Ending _) with
  | .ok (start, count, read) =>
    (fun
      | .inl last => Val.inject 0 last
      | .inr result => Val.inject 1 result) <$>
      search count (fun index carried =>
        match itemsAt read index with
        | some items =>
          round index (count - index - 1) carried items >>= fun
            | .inject 0 next => pure (.inl next)
            | .inject 1 result => pure (.inr result)
            | _ => exit .fault
        | none => exit .fault) start
  | .error which => exit which

/-! ### A loop and a search, as compiled code computes them

Each of the two has its rounds by `loopTurns` or by `turns`, so a program keeps nothing of a round
that performs no operation, and a theorem says that it is the function above. The two theorems stand
before the interpreter, since the compiler uses them in what it compiles after them alone. -/

/-- The meaning of a loop, as compiled code computes it. -/
def loopMeaningCompiled {vocabulary : Vocabulary} {I : Interpretation vocabulary}
    (naturals indices : List Nat) (values : List (Val I.carrier)) (bound : Size)
    (initial : Nat) (over : List Nat)
    (round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)) :
    Process I (Val I.carrier) :=
  match (do
      let start ← inScope values[initial]?
      let count ← sized naturals indices bound
      let read ← inScope (valuesAt values over)
      pure (start, count, read) : Except Ending _) with
  | .ok (start, count, read) =>
    (fun result => Val.tuple [result.1, .sequence result.2]) <$>
      loopTurns count (fun index carried =>
        match itemsAt read index with
        | some items =>
          round index (count - index - 1) carried items >>= fun
            | .tuple [next, item] => pure (next, item)
            | _ => exit .fault
        | none => exit .fault) start
  | .error which => exit which

/-- The kernel and compiled code have one meaning of a loop. -/
@[csimp] theorem loopMeaning_eq : @loopMeaning = @loopMeaningCompiled := by
  funext vocabulary I naturals indices values bound initial over round
  unfold loopMeaning loopMeaningCompiled
  split
  · rw [← rounds_eq_loopTurns, Functor.map_map]
  · rfl

/-- The meaning of a search, as compiled code computes it. -/
def searchMeaningCompiled {vocabulary : Vocabulary} {I : Interpretation vocabulary}
    (naturals indices : List Nat) (values : List (Val I.carrier)) (bound : Size)
    (initial : Nat) (over : List Nat)
    (round : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)) :
    Process I (Val I.carrier) :=
  match (do
      let start ← inScope values[initial]?
      let count ← sized naturals indices bound
      let read ← inScope (valuesAt values over)
      pure (start, count, read) : Except Ending _) with
  | .ok (start, count, read) =>
    (fun
      | .inl last => Val.inject 0 last
      | .inr result => Val.inject 1 result) <$>
      turns (fun index carried =>
        match itemsAt read index with
        | some items =>
          round index (count - index - 1) carried items >>= fun
            | .inject 0 next => pure (.inl next)
            | .inject 1 result => pure (.inr result)
            | _ => exit .fault
        | none => exit .fault) count 0 start
  | .error which => exit which

/-- The kernel and compiled code have one meaning of a search. -/
@[csimp] theorem searchMeaning_eq : @searchMeaning = @searchMeaningCompiled := by
  funext vocabulary I naturals indices values bound initial over round
  unfold searchMeaning searchMeaningCompiled
  split
  · rw [search_eq_turns]
  · rfl

/-- The meaning of a body under a package, of the meaning of the body: the package installed
at the naturals and the values that the statement gives, the body's operations answered by
its handler from the initial state and an empty table; the body's value and the last state. The
table ends with the run. -/
def runMeaning {vocabulary : Vocabulary} {I : Interpretation vocabulary}
    (environment : Environment I) (naturals indices : List Nat) (values : List (Val I.carrier))
    (position : Nat) (static : List Size) (arguments : List Nat) (state : Nat)
    (body : Process I (Val I.carrier)) : Process I (Val I.carrier) :=
  match (do
      let install ← inScope environment.packages[position]?
      let sizes ← static.mapM (sized naturals indices)
      let found ← inScope (valuesAt values arguments)
      let start ← inScope values[state]?
      let handler ← install sizes found
      pure (handler, start) : Except Ending _) with
  | .ok (handler, start) =>
    (fun result => Val.tuple [result.1, result.2.1]) <$>
      (simulateQ (underPackage I handler) body).run (start, [])
  | .error which => exit which

/-! ## The interpreter -/

mutual

/-- The meaning of a statement where it stands: a process of the value that it binds. -/
def evalStatement {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals : List Nat) :
    Statement → List Nat → List (Val I.carrier) → Process I (Val I.carrier)
  | .compute _ value, indices, values =>
    orEnd (evalExpression I environment naturals indices values value)
  | .call _ slot given arguments, indices, values =>
    callMeaning environment naturals indices values slot given arguments
  | .op _ key statics arguments, indices, values =>
    evalOperation I environment naturals indices values key statics arguments
  | .exit which, _, _ => exit (.ofExit which)
  | .branch _ form subject arms, indices, values =>
    branchMeaning form values[subject]? arms.length values fun position values =>
      evalArm I environment naturals arms position indices values
  | .loop _ bound _ initial over _ body, indices, values =>
    loopMeaning naturals indices values bound initial over fun done after carried items =>
      evalBody I environment naturals body (done :: after :: indices)
        (carried :: items.reverse ++ values)
  | .search _ bound _ initial over _ body, indices, values =>
    searchMeaning naturals indices values bound initial over fun done after carried items =>
      evalBody I environment naturals body (done :: after :: indices)
        (carried :: items.reverse ++ values)
  | .run _ body package given arguments state, indices, values =>
    runMeaning environment naturals indices values package given arguments state
      (evalBody I environment naturals body indices values)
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
  | [], result, _, values => orEnd (inScope values[result]?)
  | statement :: rest, result, indices, values =>
    evalStatement I environment naturals statement indices values >>= fun value =>
      evalStatements I environment naturals rest result indices (value :: values)
termination_by structural statements => statements

/-- The meaning of the arm at a position; a fault where there is no such arm. -/
def evalArm {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals : List Nat) :
    List Body → Nat → List Nat → List (Val I.carrier) → Process I (Val I.carrier)
  | [], _, _, _ => exit .fault
  | arm :: _, 0, indices, values => evalBody I environment naturals arm indices values
  | _ :: rest, position + 1, indices, values =>
    evalArm I environment naturals rest position indices values
termination_by structural arms => arms

end

/-- The meaning of a definition: its body at its naturals and its parameters, the last one
nearest. A function and an operation are taken by key from the vocabulary of the
interpretation. The definition's own vocabulary is what it assumes of the keys: where the
vocabulary of the interpretation does not hold it, the run ends with a fault, as it does
where the naturals or the values are not as many as the definition declares. -/
def eval {vocabulary : Vocabulary} (I : Interpretation vocabulary) (environment : Environment I)
    (definition : Def) : Meaning I :=
  fun naturals values =>
    if vocabulary.holds definition.vocabulary &&
        naturals.length == definition.signature.naturals &&
        values.length == definition.signature.parameters.length then
      evalBody I environment naturals definition.body [] values.reverse
    else exit .fault

/-! ## A package

An operation that a package provides is answered by the body of that operation, and every other
one is passed on. The meaning of a body here is a function `run` of the values after the package's
parameters: the state, and what the body has in scope after it. Where the package does not hold
the operation's kind, or the operation is a declared one, the step is of the state alone
(`stateStep`) and the table stays as it was; where the package holds the kind, the step also
reads or extends the table (`heldStep`). -/

/-- The step of a package at an operation, from a state, where no value is held: the operation
performed and the state kept where the package has no body for it; otherwise the body run at the
state and the operation's arguments, giving the next state and a reply that reads at the
operation's reply type, and a fault where the body gives anything else. -/
def stateStep {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (body? : Option Body) (run : Body → List (Val I.carrier) → Process I (Val I.carrier))
    (operation : Operation I) (state : Val I.carrier) :
    Process I (El I.carrier operation.reply × Val I.carrier) :=
  match body? with
  | none => (·, state) <$> perform operation
  | some body =>
    run body (state :: encodeAll I.carrier _ operation.arguments) >>= fun
      | .tuple [next, reply] =>
        (·, next) <$> orEnd (inScope (decode I.carrier operation.reply reply))
      | _ => exit .fault

/-- The step of a package at an operation of a kind that it holds, from a state and a table,
where `run` is the meaning of the operation's body. A query is answered by its body at the
state, the value held of the handle asked and the index: the body gives the next state and the
answer, and the table stays. A query of a handle that is not in the table at the operation's
label is a rejection. A `receive` or a `send` is answered by its body at the state and the
arguments: the body gives the next state and the value held of the new handle, which goes to the
end of the table, and the reply is the handle that names its place. -/
def heldStep {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (run : List (Val I.carrier) → Process I (Val I.carrier))
    (kind : Key) (action : KindOperation) (operation : Operation I) (state : PackageState I) :
    Process I (El I.carrier operation.reply × PackageState I) :=
  let arguments := encodeAll I.carrier _ operation.arguments
  match action with
  | .query =>
    match arguments with
    | [.handle _ _ _ name, index] =>
      match state.2.at? (operation.label kind) name with
      | none => exit .reject
      | some found =>
        run [state.1, found, index] >>= fun
          | .tuple [next, reply] =>
            (·, (next, state.2)) <$> orEnd (inScope (decode I.carrier operation.reply reply))
          | _ => exit .fault
    | _ => exit .fault
  | _ =>
    run (state.1 :: arguments) >>= fun
      | .tuple [next, found] =>
        (·, (next, state.2 ++ [(operation.label kind, found)])) <$>
          orEnd (inScope (decode I.carrier operation.reply
            (.handle kind operation.naturals operation.types state.2.length)))
      | _ => exit .fault

/-- The step of a package at an operation, from a state and a table: `heldStep` where the package
holds the operation's kind and has a body for it, and `stateStep` with the table as it was
everywhere else. -/
def tableStep {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (holds : Key → Bool) (body? : Option Body)
    (run : Body → List (Val I.carrier) → Process I (Val I.carrier))
    (operation : Operation I) (state : PackageState I) :
    Process I (El I.carrier operation.reply × PackageState I) :=
  let unheld := (fun result => (result.1, (result.2, state.2))) <$>
    stateStep I body? run operation state.1
  match body? with
  | none => unheld
  | some body =>
    match operation.declaration.key with
    | .declared _ => unheld
    | .ofKind kind action =>
      if holds kind then heldStep I (run body) kind action operation state else unheld

/-- The meaning of the body of an operation that a package provides, at the values after the
package's parameters: its naturals are the package's and then the operation's, its families the
package's and then the operation's types, and its values the package's parameters and those. -/
def operationBody {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals : List Nat) (values : List (Val I.carrier))
    (operation : Operation I) (body : Body) (scope : List (Val I.carrier)) :
    Process I (Val I.carrier) :=
  evalBody I { environment with
      families := environment.families ++ operation.statics.families }
    (naturals ++ operation.naturals) body [] (values ++ scope).reverse

/-- **The step of a package of code at an operation, from a state and a table**, whatever the
package holds: `tableStep` at the kinds that the package holds, at its body for the operation and at
the meaning of that body at the package's naturals and values. -/
def packageTableStep {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (package : Package) (naturals : List Nat)
    (values : List (Val I.carrier)) (operation : Operation I) (state : PackageState I) :
    Process I (El I.carrier operation.reply × PackageState I) :=
  tableStep I (fun kind => (package.held? kind).isSome) (package.body? operation.declaration.key)
    (operationBody I environment naturals values operation) operation state

/-- The meaning of a package: the handler with the package's state and its table that answers each
operation by the package's step (`packageTableStep`). An operation that the package provides is
answered by the body of that operation, whose result is read as `tableStep` says; a reply that does
not read at the operation's reply type is a fault. Every other operation is passed on. There is no
handler, and a fault, where the vocabulary of the interpretation does not hold the package's, or the
naturals or the values are not as many as the package declares. -/
def evalPackage {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (package : Package) : PackageMeaning I :=
  fun naturals values =>
    if vocabulary.holds package.vocabulary && naturals.length == package.naturals &&
        values.length == package.parameters.length then
      .ok ⟨fun operation => StateT.mk fun state =>
        packageTableStep I environment package naturals values operation state⟩
    else .error .fault

mutual

/-- The meaning of code in hand, an instance: the naturals that it is given are the
instance's own and then the definition's; fewer than the instance's own is a fault. The
meaning is the definition's at its own naturals, in the environment of the instance's
families at the instance's naturals and of the meanings of what fills its slots and
packages, each at its leading naturals there. What the instance binds its interfaces'
parameters to is no part of a meaning: an interface says which operations a process may
hold, and a process holds its operations itself. -/
def meaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) : Resolved → Meaning I
  | .mk code naturals families _ slots packages => fun given values =>
    if naturals ≤ given.length then
      eval I
        ⟨families.map (Ty.family (given.take naturals) [] []),
          meanings I (given.take naturals) slots,
          packageMeanings I (given.take naturals) packages⟩
        code (given.drop naturals) values
    else exit .fault

/-- The meaning of a package in hand. -/
def packageMeaning {vocabulary : Vocabulary} (I : Interpretation vocabulary) : ResolvedPackage → PackageMeaning I
  | .mk code naturals families _ slots packages => fun given values =>
    if naturals ≤ given.length then
      evalPackage I
        ⟨families.map (Ty.family (given.take naturals) [] []),
          meanings I (given.take naturals) slots,
          packageMeanings I (given.take naturals) packages⟩
        code (given.drop naturals) values
    else .error .fault

/-- The meanings of what fills the slots of an instance at the naturals `own`: each filler's
meaning with its leading naturals, at `own`, before the naturals of the call. -/
def meanings {vocabulary : Vocabulary} (I : Interpretation vocabulary) (own : List Nat) :
    List (Resolved × List Size) → List (Meaning I)
  | [] => []
  | (filler, leading) :: rest =>
    (fun given values =>
      match leading.mapM (sized own []) with
      | .ok sizes => meaning I filler (sizes ++ given) values
      | .error which => exit which) :: meanings I own rest

/-- The meanings of what fills the packages: each package's meaning with its leading
naturals, at `own`; where a leading natural has no value there is no handler. -/
def packageMeanings {vocabulary : Vocabulary} (I : Interpretation vocabulary) (own : List Nat) :
    List (ResolvedPackage × List Size) → List (PackageMeaning I)
  | [] => []
  | (filler, leading) :: rest =>
    (fun given values =>
      (leading.mapM (sized own [])).bind fun sizes =>
        packageMeaning I filler (sizes ++ given) values) ::
      packageMeanings I own rest

end

end

end Demonstrandum
