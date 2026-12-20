module

public import QuodLibrary.Provider.Share
public import QuodLibrary.Provider.Runs
public import Demonstrandum.Semantics.Binders.Search
public import Demonstrandum.Semantics.Bounded
import Demonstrandum.Semantics.Types.Size

/-!
# The law of the provider's answers

The answers of a provider reply to a query through a handle at a position: the openings heard
at the handle's name, and the item of the first of them that opens the position. This module
says that of the code, at every commitment and at every count of handles and of openings.

**The typed lookup** (`stateAnswer`) is that answer as a function of a typed state: the state is
the count, of each handle its commitment or none, and of each handle its openings or none
(`stateG`); an opening is its position, its item and what the commitment adds (`openedG`).

**The law** (`queryCode_run`, `queryBody_answers`): the interpreter at the query's body, at a
typed state, a handle and a position below the length, is the reply by the typed lookup: the
state with the answer, or a rejection where there is none (`replied`). It is proved of the run of
the code, by the rules of the constructs, one piece of the code after another
(`openingRound_run`, `queryArm_run`); the search is the first pick of its rounds. The law asks
of a commitment nothing, and of the opening its shape: the position, the item, and what the
commitment adds.

SKELETON: real. That the typed lookup is the answer of the theory's table at what a filled
state reads as is `CommitmentShare.table_answer` in `QuodLibrary.Provider.StateAsTheory`.
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum OracleSpec OracleComp

public section

/-! ## The typed state and the typed lookup -/

section Typed

variable {c : Carriers} (comG itemG : GroundTy) (more : List GroundTy)

/-- The ground type of an opening heard: the position, the item and what the commitment adds. -/
abbrev openedG : GroundTy := .tuple (.nat :: itemG :: more)

/-- The ground type of the commitments of the handles: of each, its commitment or none. -/
abbrev commitmentsG (handles : Nat) : GroundTy :=
  .sequence handles fun _ => optionOf comG

/-- The ground type of the openings of the handles: of each, its openings or none. -/
abbrev tableG (handles openings : Nat) : GroundTy :=
  .sequence handles fun _ => optionOf (.sequence openings fun _ => openedG itemG more)

/-- The ground type of the provider's state: the count, the commitments and the openings. -/
abbrev stateG (handles openings : Nat) : GroundTy :=
  .tuple [.nat, commitmentsG comG handles, tableG itemG more handles openings]

variable {comG itemG more} {handles openings : Nat}

/-- The item of an opening, where its position is the one asked. -/
@[expose] def openingAnswer (asked : Nat) (opening : El c (openedG itemG more)) :
    Option (El c itemG) :=
  if natOf (firstOf (itemsOf opening)) = asked then some (firstOf (restOf (itemsOf opening)))
  else none

/-- The item at the position asked among the openings of a handle: the item of the first of
them that opens the position, and none where the handle holds no openings. -/
@[expose] def heldAnswer (asked : Nat)
    (held : El c (optionOf (.sequence openings fun _ => openedG itemG more))) :
    Option (El c itemG) :=
  match readOption held with
  | none => none
  | some listed => firstFound openings fun position =>
    openingAnswer asked (itemAt listed position)

/-- **The typed lookup**: the answer of a state at the name of a handle and a position. -/
@[expose] def stateAnswer (state : El c (stateG comG itemG more handles openings))
    (name asked : Nat) : Option (El c itemG) :=
  if below : name < handles then
    heldAnswer asked (itemAt (firstOf (restOf (restOf (itemsOf state)))) ⟨name, below⟩)
  else none

end Typed

/-! ## The law of the code -/

section Law

variable {v : Vocabulary} {I : Interpretation v} {comG itemG : GroundTy} {more : List GroundTy}
  {handles openings : Nat}
  (environment : Environment I) (naturals indices : List Nat)

/-- An answer, or a rejection where there is none. -/
@[expose] def answerOr : Option (El I.carrier itemG) → Process I (Val I.carrier)
  | none => exit .reject
  | some answer => pure (encode I.carrier itemG answer)

/-- A reply: the state and the answer, or a rejection where there is none. -/
@[expose] def replied (state : Val I.carrier) :
    Option (El I.carrier itemG) → Process I (Val I.carrier)
  | none => exit .reject
  | some answer => pure (.tuple [state, encode I.carrier itemG answer])

/-- The round over an opening, at a position below the length, is the item of the opening where
its position is the one asked. -/
theorem openingRound_run (item : Ty) (length : Nat) (asked : Fin length)
    (opening : El I.carrier (openedG itemG more)) :
    (openingRound item length (.nat asked.val) (.tuple [])
        (encode I.carrier _ opening)).run I environment naturals indices =
      pure (encode I.carrier (optionOf itemG)
        (writeOption (openingAnswer asked.val opening))) := by
  unfold openingRound openingAnswer
  simp only [Code.run_ret, Code.run_compute, Code.run_branch, Expression.value, projectAt,
    inScope, orEnd, List.mapM_cons, List.mapM_nil, List.map_nil, sized_literal, except_bind_ok,
    exceptBind_ok, except_pure_ok, pure_bind, List.getElem?_cons_zero, List.getElem?_cons_succ,
    encode_nat, encode_tuple, encodeAll_cons,
    I.apply_boundedIs length (natOf (firstOf (itemsOf opening))) asked]
  by_cases hit : natOf (firstOf (itemsOf opening)) = asked.val <;>
    simp only [hit, ↓reduceIte, decide_true, decide_false] <;> rfl

variable (opening : Ty)
  (evaluated : ∀ naturals families indices,
    opening.eval naturals families indices = openedG itemG more)

include evaluated

/-- The family of the type of a handle's openings or none, at every static environment. -/
theorem openingsSlot_family (families : List (List Nat → GroundTy)) :
    Ty.family naturals families indices (openingsSlot opening openings) =
      fun _ => optionOf (.sequence openings fun _ => openedG itemG more) := by
  funext
  simp only [Ty.family, openingsSlot, Ty.eval, Ty.evalAll, Core.unit, evaluated, optionOf]
  rw [Size.eval_literal]

/-- The arm at the name of a handle below the bound is the answer among the openings at the
name, or a rejection where there is none: the search of the openings is the first pick. -/
theorem queryArm_run (item : Ty) (length : Nat) (asked : Fin length) (name : Fin handles)
    (table : El I.carrier (tableG itemG more handles openings)) :
    (queryArm opening item length handles openings name.val (encode I.carrier _ table)
        (.nat asked.val)).run I environment naturals indices =
      answerOr (heldAnswer asked.val (itemAt table name)) := by
  unfold queryArm heldAnswer
  simp only [Code.run_optional, Code.run_ret, Code.run_compute, Expression.value, orEnd,
    List.mapM_cons, List.mapM_nil, List.map_nil, List.map_cons, sized_literal, except_bind_ok,
    exceptBind_ok, except_pure_ok, pure_bind, bind_pure,
    openingsSlot_family naturals indices opening evaluated,
    apply_sequenceGet I _ name table]
  cases readOption (itemAt table name) with
  | none => exact rejected_run I environment naturals indices _
  | some listed =>
    dsimp only
    rw [Code.run_find environment naturals (found := itemG) _ _ _ _ _ _ _ _ openings
      (sized_literal _ _ _) (fun round => [encode I.carrier _ (itemAt listed round)])
      (fun round => itemsAt_one _ _ listed round)
      (fun round => openingAnswer asked.val (itemAt listed round))
      (fun round => by
        simp only [Round.run_item, Round.run_code]
        exact openingRound_run environment naturals _ item length asked
          (itemAt listed round))]
    simp only [Code.run_optional, Code.run_ret, bind_pure]
    cases firstFound openings fun round => openingAnswer asked.val (itemAt listed round) with
    | none => exact rejected_run I environment naturals indices _
    | some answer => rfl

/-- **The run of the query's code at a typed state is the reply by the typed lookup**: the
state with the answer of the lookup at the handle's name and the position, or a rejection where
there is none. -/
theorem queryCode_run (item : Ty) (length : Nat) (asked : Fin length) (written : Ty)
    (state : El I.carrier (stateG comG itemG more handles openings)) (kind : Key)
    (sizes : List Nat) (types : List GroundTy) (name : Nat) :
    (queryCode opening item length handles openings written (encode I.carrier _ state)
        (.handle kind sizes types name) (.nat asked.val)).run I environment naturals indices =
      replied (encode I.carrier _ state) (stateAnswer state name asked.val) := by
  unfold queryCode stateAnswer
  simp only [Code.run_ret, Code.run_compute, Code.run_natural, Expression.value, projectAt,
    nameOf, inScope, orEnd, pure_bind, bind_pure, List.getElem?_cons_zero,
    List.getElem?_cons_succ, encode_tuple, encodeAll_cons, Code.runArm_generated]
  by_cases below : name < handles
  · simp only [List.getElem?_range below, dite_eq_left below,
      queryArm_run environment naturals indices opening evaluated item length asked
        ⟨name, below⟩]
    cases heldAnswer asked.val
      (itemAt (firstOf (restOf (restOf (itemsOf state)))) ⟨name, below⟩) with
    | none => simp only [answerOr, replied, exit_bind]
    | some answer => simp only [answerOr, replied, pure_bind]
  · have outside : (List.range handles)[name]? = none :=
      List.getElem?_eq_none (by simpa using below)
    simp only [outside, below, ↓reduceDIte, rejected_run, exit_bind, replied]

/-- **The interpreter at the query's body, at a typed state, a handle and a position below the
length, is the reply by the typed lookup.** -/
theorem queryBody_answers (item : Ty) (length : Nat) (asked : Fin length) (written : Ty)
    (state : El I.carrier (stateG comG itemG more handles openings)) (kind : Key)
    (sizes : List Nat) (types : List GroundTy) (name : Nat) :
    evalBody I environment naturals
        (queryBody opening item length handles openings written) indices
        [.nat asked.val, .handle kind sizes types name, encode I.carrier _ state] =
      replied (encode I.carrier _ state) (stateAnswer state name asked.val) :=
  (queryBody_run I environment naturals indices opening item length handles openings
    written _ _ _).trans
    (queryCode_run environment naturals indices opening evaluated item length asked written
      state kind sizes types name)

end Law

end

end QuodLibrary.Provider
