module

public import Quod.Datum.Binders
public import Demonstrandum.Semantics.Spec.Eval

/-!
# The run of code with binders

Code with binders (`Quod.Datum.Binders.Code`) at values is run: each statement gives the value
that its variable is bound to, and the code after it runs at that value. An expression is
evaluated at the values of its variables (`Binders.Expression.value`); an operation, a call of
a slot and code under a package are what the interpreter does at the same values (`performAt`,
`callAt`, `underAt`); a loop and a search are the interpreter's own (`loopMeaning`,
`searchMeaning`) at the run of the round.

The run reads no position. That the interpreter at the body of the code is this run is the
theorem of adequacy.
-/

namespace Quod.Datum.Binders

open Demonstrandum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary) (environment : Environment I)
  (naturals : List Nat)

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary) (environment : Environment I)
  (naturals : List Nat)

/-- The item of a tuple at a position. -/
def projectAt {carrier : Carriers} : Val carrier → Nat → Except Ending (Val carrier)
  | .tuple items, position => inScope items[position]?
  | _, _ => .error .fault

/-- The name of a handle. -/
def nameOf {carrier : Carriers} : Val carrier → Except Ending (Val carrier)
  | .handle _ _ _ name => .ok (.nat name)
  | _ => .error .fault

/-- The value of an expression at the values of its variables. -/
def Expression.value (indices : List Nat) :
    Expression (Val I.carrier) → Except Ending (Val I.carrier)
  | .function key statics arguments =>
    (statics.naturals.mapM (sized naturals indices)).bind fun sizes =>
      I.apply key
        ⟨sizes, statics.families.map (Ty.family naturals environment.families indices)⟩ arguments
  | .natural value => .nat <$> strict naturals indices value
  | .boolean value => .ok (.bool value)
  | .bytes value => .ok (.bytes value)
  | .tuple items => .ok (.tuple items)
  | .project source position => projectAt source position
  | .inject position payload => .ok (.inject position payload)
  | .sequence items => .ok (.sequence items.toArray)
  | .handleName handle => nameOf handle
  | .namedHandle kind statics name =>
    (statics.naturals.mapM (sized naturals indices)).bind fun sizes =>
      match name with
      | .nat named =>
        .ok (.handle kind sizes
          (statics.families.map (·.eval naturals environment.families indices)) named)
      | _ => .error .fault

/-- An operation at values. -/
def performAt (indices : List Nat) (key : OperationKey) (statics : StaticArgs)
    (arguments : List (Val I.carrier)) : Process I (Val I.carrier) :=
  match (statics.naturals.mapM (sized naturals indices)).bind fun sizes =>
      Operation.ofValues I key sizes
        (statics.families.map (·.eval naturals environment.families indices)) arguments with
  | .ok operation => encode I.carrier _ <$> perform operation
  | .error which => exit which

/-- A call of a slot at values. -/
def callAt (indices : List Nat) (slot : Nat) (static : List Size)
    (arguments : List (Val I.carrier)) : Process I (Val I.carrier) :=
  match (do
      let callee ← inScope environment.slots[slot]?
      let sizes ← static.mapM (sized naturals indices)
      pure (callee, sizes) : Except Ending _) with
  | .ok (callee, sizes) => callee sizes arguments
  | .error which => exit which

/-- A body under a package at values. -/
def underAt (indices : List Nat) (package : Nat) (static : List Size)
    (arguments : List (Val I.carrier)) (state : Val I.carrier) (body : Process I (Val I.carrier)) :
    Process I (Val I.carrier) :=
  match (do
      let install ← inScope environment.packages[package]?
      let sizes ← static.mapM (sized naturals indices)
      let handler ← install sizes arguments
      pure (handler, state) : Except Ending _) with
  | .ok (handler, start) =>
    (fun result => Val.tuple [result.1, result.2.1]) <$>
      (simulateQ (underPackage I handler) body).run (start, [])
  | .error which => exit which

mutual

def Code.run : Code (Val I.carrier) → List Nat → Process I (Val I.carrier)
  | .ret value, _ => pure value
  | .compute _ value rest, indices =>
    orEnd (value.value I environment naturals indices) >>= fun bound => (rest bound).run indices
  | .call _ slot static arguments rest, indices =>
    callAt I environment naturals indices slot static arguments >>= fun bound =>
      (rest bound).run indices
  | .op _ key statics arguments rest, indices =>
    performAt I environment naturals indices key statics arguments >>= fun bound =>
      (rest bound).run indices
  | .exit which rest, indices =>
    Demonstrandum.exit (.ofExit which) >>= fun bound => (rest bound).run indices
  | .branch _ subject no yes rest, indices =>
    (match subject with
      | .bool false => no.run indices
      | .bool true => yes.run indices
      | _ => Demonstrandum.exit .fault) >>= fun bound => (rest bound).run indices
  | .natural _ subject arms rest, indices =>
    (match subject with
      | .nat chosen => Code.runArm arms (min chosen (arms.length - 1)) indices
      | _ => Demonstrandum.exit .fault) >>= fun bound => (rest bound).run indices
  | .cases _ subject arms rest, indices =>
    (match subject with
      | .inject position payload => Code.runCase arms position payload indices
      | _ => Demonstrandum.exit .fault) >>= fun bound => (rest bound).run indices
  | .loop _ bound _ initial over _ body rest, indices =>
    loopMeaning naturals indices (initial :: over) bound 0 (List.range' 1 over.length)
      (fun done after carried items => (body carried).run items (done :: after :: indices)) >>=
      fun bound => (rest bound).run indices
  | .search _ bound _ initial over _ body rest, indices =>
    searchMeaning naturals indices (initial :: over) bound 0 (List.range' 1 over.length)
      (fun done after carried items => (body carried).run items (done :: after :: indices)) >>=
      fun bound => (rest bound).run indices
  | .under _ body package static arguments state rest, indices =>
    underAt I environment naturals indices package static arguments state (body.run indices) >>=
      fun bound => (rest bound).run indices
termination_by structural source => source

/-- The arm at a position; a fault where there is none. -/
def Code.runArm : List (Code (Val I.carrier)) → Nat → List Nat → Process I (Val I.carrier)
  | [], _, _ => Demonstrandum.exit .fault
  | arm :: _, 0, indices => arm.run indices
  | _ :: arms, position + 1, indices => Code.runArm arms position indices
termination_by structural arms => arms

/-- The arm of a case at its payload; a fault where there is none. -/
def Code.runCase : List (Val I.carrier → Code (Val I.carrier)) → Nat → Val I.carrier →
    List Nat → Process I (Val I.carrier)
  | [], _, _, _ => Demonstrandum.exit .fault
  | arm :: _, 0, payload, indices => (arm payload).run indices
  | _ :: arms, position + 1, payload, indices => Code.runCase arms position payload indices
termination_by structural arms => arms

/-- A round at its items; a fault where they are not as many as it binds. -/
def Round.run : Round (Val I.carrier) → List (Val I.carrier) → List Nat →
    Process I (Val I.carrier)
  | .item next, first :: others, indices => (next first).run others indices
  | .code body, [], indices => body.run indices
  | _, _, _ => Demonstrandum.exit .fault
termination_by structural items => items

end

end

end Quod.Datum.Binders
