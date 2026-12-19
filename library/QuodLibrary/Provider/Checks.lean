module

public import QuodLibrary.Provider.Answers

/-!
# The law of the provider's checks

After the decision under the provider, the verifier in hand checks each opening of each handle
made against the handle's commitment, by the commitment's check, and gives the decision's output
where every check passes. This module says that of the code, at every typed state and at every
count of handles and of openings.

**The typed walk** (`stateChecks`) is written as the theory's check of what was opened is: over
the handles in order, and over each handle's openings in order, the check of the opening against
the handle's commitment, a rejection where it fails (`passes`). It walks every slot of the
state: a slot with no commitment is passed over, and a handle made with no openings is a
rejection (`handleChecks`). It is over any typed check, a process that gives a truth value.

**The law** (`openingCheck_run`, `handleCheck_run`, `checkedAfter_run`): the run of the code that
follows the decision, at the decision's output with a typed state written, is the typed walk and
then the output, in an environment whose second slot is a meaning that, at the check's static
sizes, a commitment and an opening written, is the typed check. It is proved by the rules of the
constructs: each loop is the rounds of its step over the list of its items
(`Quod.Datum.Binders.Code.run_loop`), and rounds that only act are the acts in order
(`Demonstrandum.roundsOver_forM`).

At a share of a commitment (`CommitmentShare.checks`, `CommitmentShare.checkedAfter_run`) the
typed check is the theory's check of what the commitment and the opening read as, each of its
queries asked as the unit's operation, and the second slot is the meaning of the commitment's
check, which is what the verifier in hand and the verdict after the hearing fill it with
(`checkSlot`).

SKELETON: real. Owed and not stated here: what the walk reads as in the theory. The theory's
check walks the handles made and fails before any query where the openings are not as many as
the handles; the walk here passes over the slots not made and rejects at a handle made with no
openings when it reaches it. The two are one where the state holds openings exactly at the
handles made, which is a part of the law of a provider's code
(`QuodLibrary.Provider.providerCodeLaw`).
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum OracleSpec OracleComp

public section

/-! ## The typed walk -/

section Walk

variable {v : Vocabulary} {I : Interpretation v} {comG itemG : GroundTy} {more : List GroundTy}
  {handles openings : Nat}
  (checks : El I.carrier comG → El I.carrier (openedG itemG more) → Process I Bool)

/-- The check of one opening against a commitment: a rejection where it fails. -/
@[expose] def passes (root : El I.carrier comG) (opening : El I.carrier (openedG itemG more)) :
    Process I PUnit :=
  checks root opening >>= fun passed => if passed then pure ⟨⟩ else exit .reject

/-- The checks of a slot of the state: nothing where no handle was made there, a rejection
where the handle made holds no openings, and each of its openings checked against its
commitment, in order. -/
@[expose] def handleChecks (made : El I.carrier (optionOf comG))
    (held : El I.carrier (optionOf (.sequence openings fun _ => openedG itemG more))) :
    Process I PUnit :=
  match readOption made with
  | none => pure ⟨⟩
  | some root =>
    match readOption held with
    | none => exit .reject
    | some opened => (List.ofFn (itemAt opened)).forM (passes checks root)

/-- **The checks of a typed state**: the checks of each slot, in order. -/
@[expose] def stateChecks (state : El I.carrier (stateG comG itemG more handles openings)) :
    Process I PUnit :=
  (List.ofFn fun position : Fin handles =>
    (itemAt (firstOf (restOf (itemsOf state))) position,
      itemAt (firstOf (restOf (restOf (itemsOf state)))) position)).forM fun entry =>
    handleChecks checks entry.1 entry.2

end Walk

/-! ## The law of the code -/

section Law

variable {v : Vocabulary} {I : Interpretation v} {comG itemG : GroundTy} {more : List GroundTy}
  {handles openings : Nat}
  (checks : El I.carrier comG → El I.carrier (openedG itemG more) → Process I Bool)
  (environment : Environment I) (naturals : List Nat) (statics : List Size)
  (sizes : List Nat) (callee : Meaning I)
  (found : environment.slots[1]? = some callee)
  (counted : ∀ indices, statics.mapM (sized naturals indices) = .ok sizes)
  (called : ∀ root opening,
    callee sizes [encode I.carrier comG root, encode I.carrier _ opening] =
      Val.bool <$> checks root opening)

include found counted called

/-- The round over an opening is its check against the commitment, a rejection where it
fails. -/
theorem openingCheck_run (indices : List Nat) (root : El I.carrier comG)
    (opening : El I.carrier (openedG itemG more)) :
    (openingCheck statics (encode I.carrier _ root) (.tuple [])
        (encode I.carrier _ opening)).run I environment naturals indices =
      passes checks root opening >>= fun _ => pure (.tuple [.tuple [], .tuple []]) := by
  unfold openingCheck passes
  rw [Code.run_call, callAt_known environment naturals indices 1 statics _ callee sizes found
    (counted indices), called, bind_map_left, bind_assoc]
  refine bind_congr fun passed => ?_
  cases passed
  · simp only [Code.run_branch, Bool.false_eq_true, ↓reduceIte, rejected_run, exit_bind]
  · simp only [Code.run_branch, ↓reduceIte, Code.run_compute, Code.run_ret, Expression.value,
      orEnd, pure_bind, bind_pure]

/-- The round over a slot of the state is the checks of the slot: the loop over the openings of
a handle made is their checks in order. -/
theorem handleCheck_run (indices : List Nat) (made : El I.carrier (optionOf comG))
    (held : El I.carrier (optionOf (.sequence openings fun _ => openedG itemG more))) :
    (handleCheck statics openings (.tuple []) (encode I.carrier _ held)
        (encode I.carrier _ made)).run I environment naturals indices =
      handleChecks checks made held >>= fun _ => pure (.tuple [.tuple [], .tuple []]) := by
  unfold handleCheck handleChecks
  simp only [Code.run_optional, Code.run_ret, Code.run_compute, Expression.value, orEnd,
    bind_pure]
  cases readOption made with
  | none => exact (pure_bind _ _).symm
  | some root =>
    dsimp only
    cases readOption held with
    | none => simp only [rejected_run, exit_bind]
    | some opened =>
      dsimp only
      rw [Code.run_loop environment naturals (fun _ : PUnit => Val.tuple [])
        (fun _ : PUnit => Val.tuple []) _ _ _ _ _ _ _ indices openings (sized_literal _ _ _)
        (List.ofFn (itemAt opened)) List.length_ofFn
        (fun index => if below : index < openings
          then [encode I.carrier _ (itemAt opened ⟨index, below⟩)] else [])
        (fun index below => by
          simp only [below, ↓reduceDIte]
          exact itemsAt_one _ _ opened ⟨index, below⟩)
        (fun _ opening carried => (fun _ => (carried, PUnit.unit)) <$> passes checks root opening)
        (fun index below carried => by
          rw [List.length_ofFn] at below
          simp only [below, ↓reduceDIte, Round.run_item, Round.run_code, List.getElem_ofFn,
            openingCheck_run checks environment naturals statics sizes callee found counted
              called, bind_map_left])
        PUnit.unit]
      simp only [Code.run_compute, Code.run_ret, Expression.value, orEnd, pure_bind]
      exact roundsOver_forM (passes checks root) PUnit.unit _ _ 0

/-- **The run of the code that follows the decision, at the decision's output with a typed
state written, is the checks of the state and then the output.** -/
theorem checkedAfter_run (indices : List Nat) (output com opening : Ty)
    (result : Val I.carrier) (state : El I.carrier (stateG comG itemG more handles openings)) :
    (checkedAfter output com opening statics handles openings
        (.tuple [result, encode I.carrier _ state])).run I environment naturals indices =
      stateChecks checks state >>= fun _ => pure result := by
  unfold checkedAfter stateChecks
  simp only [Code.run_compute, Expression.value, projectAt, inScope, orEnd, pure_bind,
    List.getElem?_cons_zero, List.getElem?_cons_succ, encode_tuple, encodeAll_cons]
  rw [Code.run_loop environment naturals (fun _ : PUnit => Val.tuple [])
    (fun _ : PUnit => Val.tuple []) _ _ _ _ _ _ _ indices handles (sized_literal _ _ _)
    (List.ofFn fun position : Fin handles =>
      (itemAt (firstOf (restOf (itemsOf state))) position,
        itemAt (firstOf (restOf (restOf (itemsOf state)))) position)) List.length_ofFn
    (fun index => if below : index < handles
      then [encode I.carrier _ (itemAt (firstOf (restOf (itemsOf state))) ⟨index, below⟩),
        encode I.carrier _ (itemAt (firstOf (restOf (restOf (itemsOf state)))) ⟨index, below⟩)]
      else [])
    (fun index below => by
      simp only [below, ↓reduceDIte]
      exact itemsAt_two _ _ _ _ _ ⟨index, below⟩)
    (fun _ entry carried => (fun _ => (carried, PUnit.unit)) <$>
      handleChecks checks entry.1 entry.2)
    (fun index below carried => by
      rw [List.length_ofFn] at below
      simp only [below, ↓reduceDIte, Round.run_item, Round.run_code, List.getElem_ofFn,
        handleCheck_run checks environment naturals statics sizes callee found counted called,
        bind_map_left])
    PUnit.unit]
  simp only [Code.run_ret]
  exact roundsOver_forM _ PUnit.unit _ _ 0

end Law

/-! ## At a share of a commitment -/

section Share

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [DecidableEq D] [SampleableType D]
  {a : ProviderTable v X Seed A D} {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}

/-- The slot of the commitment's check, as the verifier in hand and the verdict after the
hearing fill it: the second of two slots, with no leading natural, holds the meaning of the
check. -/
theorem checkSlot {v : Vocabulary} (I : Interpretation v) (own : List Nat)
    (first : Resolved × List Size) (check : Resolved) :
    (meanings I own [first, (check, [])])[1]? = some (meaning I check) := rfl

/-- **The typed check of a share**: the theory's check of what a commitment and an opening
read as, each of its queries asked as the unit's operation; whether it passes. -/
@[expose] def CommitmentShare.checks (share : CommitmentShare a code C label)
    (root : El a.library.interpretation.carrier share.comG)
    (opening : El a.library.interpretation.carrier (openedG share.itemG share.more)) :
    Process a.library.interpretation Bool :=
  (fun outcome : Option PUnit => outcome.isSome) <$>
    simulateQ (⟨fun asked =>
        cast (a.hashPort.project ⟨share.asks asked, share.asks_within asked⟩).property.symm <$>
          perform (share.asks asked)⟩ :
      QueryImpl (A →ₒ D) (Process a.library.interpretation))
      (C.verify label (share.readCom root) (share.readOpened opening)).run

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The law of the checks at a share of a commitment**: in an environment whose second slot
is the meaning of the commitment's check, the run of the code that follows the decision, at the
decision's output with a typed state written, is the theory's check of each opening of each
handle made against the handle's commitment, in order, and then the output. -/
theorem CommitmentShare.checkedAfter_run (share : CommitmentShare a code C label)
    (environment : Environment a.library.interpretation) (naturals indices : List Nat)
    (found : environment.slots[1]? = some (meaning a.library.interpretation code.check))
    (output : Ty) (handles openings : Nat) (result : Val a.library.interpretation.carrier)
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings)) :
    (checkedAfter output code.com code.opening code.statics handles openings
        (.tuple [result, encode a.library.interpretation.carrier _ state])).run
        a.library.interpretation environment naturals indices =
      stateChecks share.checks state >>= fun _ => pure result :=
  Provider.checkedAfter_run share.checks environment naturals code.statics share.sizes _ found
    (share.sized naturals)
    (fun root opening => (share.check_law root opening).trans (Functor.map_map _ _ _).symm)
    indices output code.com code.opening result state

end Share

end

end QuodLibrary.Provider
