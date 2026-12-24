module

public import Demonstrandum.Semantics.Steps

/-!
# The meaning of a definition reads its slots only as it calls them

A call of a slot gives naturals and values, and a definition whose calls each give as many of
both as the slot declares (`Body.callsAsDeclared`) reads the meaning that fills a slot only at
naturals and values of those counts. So two environments with the same families and packages,
whose slots agree at the counts that each slot declares (`Environment.AgreeAt`), give the
definition one meaning (`eval_agreeAt`).
-/

namespace Quod.Datum

@[expose] public section

mutual

/-- Whether each call of a statement gives as many naturals and values as the slot that it calls
declares, inside the code that it holds too; a call of a slot that is not declared does not. -/
def Statement.callsAsDeclared (slots : List Signature) : Statement → Bool
  | .call _ slot naturals arguments =>
    match slots[slot]? with
    | some signature =>
      naturals.length == signature.naturals && arguments.length == signature.parameters.length
    | none => false
  | .branch _ _ _ arms => Body.callsAsDeclaredAll slots arms
  | .loop _ _ _ _ _ _ body => body.callsAsDeclared slots
  | .search _ _ _ _ _ _ body => body.callsAsDeclared slots
  | .run _ body _ _ _ _ => body.callsAsDeclared slots
  | .compute .. | .op .. | .exit _ => true
termination_by structural statement => statement

/-- Whether each call of a body gives as many naturals and values as its slot declares. -/
def Body.callsAsDeclared (slots : List Signature) : Body → Bool
  | .mk statements _ => Statement.callsAsDeclaredAll slots statements
termination_by structural body => body

/-- Whether each call of statements gives as many naturals and values as its slot declares. -/
def Statement.callsAsDeclaredAll (slots : List Signature) : List Statement → Bool
  | [] => true
  | statement :: rest =>
    statement.callsAsDeclared slots && Statement.callsAsDeclaredAll slots rest
termination_by structural statements => statements

/-- Whether each call of bodies gives as many naturals and values as its slot declares. -/
def Body.callsAsDeclaredAll (slots : List Signature) : List Body → Bool
  | [] => true
  | body :: rest => body.callsAsDeclared slots && Body.callsAsDeclaredAll slots rest
termination_by structural bodies => bodies

end

end

end Quod.Datum

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- Two environments agree at the slots of a definition: the same families and packages, and at
each slot that the definition declares, the same meaning at naturals and values as many as the
slot declares. -/
structure Environment.AgreeAt (slots : List Signature) (left right : Environment I) : Prop where
  families : left.families = right.families
  packages : left.packages = right.packages
  slots : ∀ (position : Nat) (signature : Signature), slots[position]? = some signature →
    ∀ (sizes : List Nat) (values : List (Val I.carrier)), sizes.length = signature.naturals →
      values.length = signature.parameters.length →
        (left.slots[position]?).map (· sizes values) = (right.slots[position]?).map (· sizes values)

/-- The sizes that code gives are as many as it writes. -/
theorem length_of_sized {naturals indices : List Nat} :
    (static : List Size) → (sizes : List Nat) →
      static.mapM (sized naturals indices) = .ok sizes → sizes.length = static.length
  | [], sizes, given => by
    cases given
    rfl
  | size :: rest, sizes, given => by
    rw [List.mapM_cons] at given
    cases first : sized naturals indices size with
    | error which => rw [first] at given; cases given
    | ok value =>
      cases later : rest.mapM (sized naturals indices) with
      | error which => rw [first, later] at given; cases given
      | ok more =>
        rw [first, later] at given
        cases given
        simp [length_of_sized rest more later]

/-- The values at positions are as many as the positions. -/
theorem length_of_valuesAt {α : Type} {values : List α} :
    (positions : List Nat) → (found : List α) →
      valuesAt values positions = some found → found.length = positions.length
  | [], found, given => by
    cases given
    rfl
  | position :: rest, found, given => by
    simp only [valuesAt] at given
    cases here : values[position]? with
    | none => simp [here] at given
    | some value =>
      cases later : valuesAt values rest with
      | none => simp [here, later] at given
      | some more =>
        simp [here, later] at given
        subst given
        simp [length_of_valuesAt rest more later]

namespace Environment.AgreeAt

variable {slots : List Signature} {left right : Environment I}

/-- An expression reads the families of an environment and nothing else of it. -/
theorem expression (agree : AgreeAt slots left right)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (value : Expression) :
    evalExpression I left naturals indices values value =
      evalExpression I right naturals indices values value := by
  cases value <;> simp only [evalExpression, agree.families]

/-- An operation reads the families of an environment and nothing else of it. -/
theorem operation (agree : AgreeAt slots left right)
    (naturals indices : List Nat) (values : List (Val I.carrier)) (key : OperationKey)
    (statics : StaticArgs) (arguments : List Nat) :
    evalOperation I left naturals indices values key statics arguments =
      evalOperation I right naturals indices values key statics arguments := by
  simp only [evalOperation, agree.families]

/-- A call as its slot declares reads the slot where the two agree. -/
theorem call (agree : AgreeAt slots left right) (naturals indices : List Nat)
    (values : List (Val I.carrier)) (position : Nat) (static : List Size)
    (arguments : List Nat) (signature : Signature) (declared : slots[position]? = some signature)
    (counted : static.length = signature.naturals)
    (given : arguments.length = signature.parameters.length) :
    callMeaning left naturals indices values position static arguments =
      callMeaning right naturals indices values position static arguments := by
  have same := agree.slots position signature declared
  have shape := same (List.replicate signature.naturals 0)
    (List.replicate signature.parameters.length (Val.tuple [])) (by simp) (by simp)
  unfold callMeaning
  cases onLeft : left.slots[position]? <;> cases onRight : right.slots[position]? <;>
    simp only [onLeft, onRight, Option.map] at shape
  · rfl
  · cases shape
  · cases shape
  · rename_i first second
    cases sizesAt : static.mapM (sized naturals indices) with
    | error which => rfl
    | ok sizes =>
      cases foundAt : valuesAt values arguments with
      | none => rfl
      | some found =>
        have agrees := same sizes found
          ((length_of_sized static sizes sizesAt).trans counted)
          ((length_of_valuesAt arguments found foundAt).trans given)
        simp only [onLeft, onRight, Option.map, Option.some.injEq] at agrees
        simp only [inScope, bind, Except.bind, pure, Except.pure]
        exact agrees

mutual

/-- A statement whose calls are as declared runs alike where the slots agree. -/
theorem statement (agree : AgreeAt slots left right) (naturals : List Nat) :
    (code : Statement) → code.callsAsDeclared slots = true →
    ∀ indices values, evalStatement I left naturals code indices values =
      evalStatement I right naturals code indices values
  | .compute type value, _, indices, values => by
    rw [evalStatement_compute, evalStatement_compute,
      agree.expression naturals indices values value]
  | .call type position given arguments, calls, indices, values => by
    rw [evalStatement_call, evalStatement_call]
    simp only [Statement.callsAsDeclared] at calls
    cases declared : slots[position]? with
    | none => simp [declared] at calls
    | some signature =>
      simp only [declared, Bool.and_eq_true, beq_iff_eq] at calls
      exact agree.call naturals indices values position given arguments signature declared
        calls.1 calls.2
  | .op type key statics arguments, _, indices, values => by
    rw [evalStatement_op, evalStatement_op,
      agree.operation naturals indices values key statics arguments]
  | .exit which, _, indices, values => by
    rw [evalStatement_exit, evalStatement_exit]
  | .branch type form subject arms, calls, indices, values => by
    rw [evalStatement_branch, evalStatement_branch]
    congr 1
    funext position values
    exact arm agree naturals arms (by simpa [Statement.callsAsDeclared] using calls) position
      indices values
  | .loop type bound carried initial over item inner, calls, indices, values => by
    rw [evalStatement_loop, evalStatement_loop]
    congr 1
    funext done after carried items
    exact body agree naturals inner (by simpa [Statement.callsAsDeclared] using calls) _ _
  | .search type bound carried initial over result inner, calls, indices, values => by
    rw [evalStatement_search, evalStatement_search]
    congr 1
    funext done after carried items
    exact body agree naturals inner (by simpa [Statement.callsAsDeclared] using calls) _ _
  | .run type inner position given arguments state, calls, indices, values => by
    rw [evalStatement_run, evalStatement_run,
      body agree naturals inner (by simpa [Statement.callsAsDeclared] using calls) indices values]
    simp only [runMeaning, agree.packages]
termination_by structural code => code

/-- A body whose calls are as declared runs alike where the slots agree. -/
theorem body (agree : AgreeAt slots left right) (naturals : List Nat) :
    (code : Body) → code.callsAsDeclared slots = true →
    ∀ indices values, evalBody I left naturals code indices values =
      evalBody I right naturals code indices values
  | .mk code target, calls, indices, values => by
    rw [evalBody_mk, evalBody_mk]
    exact statements agree naturals code target
      (by simpa [Body.callsAsDeclared] using calls) _ _
termination_by structural code => code

/-- Statements whose calls are as declared run alike where the slots agree. -/
theorem statements (agree : AgreeAt slots left right) (naturals : List Nat) :
    (code : List Statement) → (target : Nat) →
    Statement.callsAsDeclaredAll slots code = true →
    ∀ indices values, evalStatements I left naturals code target indices values =
      evalStatements I right naturals code target indices values
  | [], target, _, indices, values => by
    rw [evalStatements_nil, evalStatements_nil]
  | first :: rest, target, calls, indices, values => by
    simp only [Statement.callsAsDeclaredAll, Bool.and_eq_true] at calls
    rw [evalStatements_cons, evalStatements_cons,
      statement agree naturals first calls.1 indices values]
    congr 1
    funext value
    exact statements agree naturals rest target calls.2 _ _
termination_by structural code => code

/-- An arm of bodies whose calls are as declared runs alike where the slots agree. -/
theorem arm (agree : AgreeAt slots left right) (naturals : List Nat) :
    (arms : List Body) → Body.callsAsDeclaredAll slots arms = true →
    ∀ position indices values, evalArm I left naturals arms position indices values =
      evalArm I right naturals arms position indices values
  | [], _, position, indices, values => by
    rw [evalArm_nil, evalArm_nil]
  | first :: rest, calls, position, indices, values => by
    simp only [Body.callsAsDeclaredAll, Bool.and_eq_true] at calls
    cases position with
    | zero =>
      rw [evalArm_zero, evalArm_zero]
      exact body agree naturals first calls.1 indices values
    | succ position =>
      rw [evalArm_succ, evalArm_succ]
      exact arm agree naturals rest calls.2 position indices values
termination_by structural arms => arms

end

end Environment.AgreeAt

/-- **A definition reads its slots only as it calls them.** Where each call of a definition
gives as many naturals and values as its slot declares, two environments that agree at its slots
give it one meaning. -/
theorem eval_agreeAt {code : Def} {left right : Environment I}
    (calls : code.body.callsAsDeclared code.slots = true)
    (agree : Environment.AgreeAt code.slots left right) :
    eval I left code = eval I right code := by
  funext naturals values
  simp only [eval, agree.body naturals code.body calls]

end

end Demonstrandum
