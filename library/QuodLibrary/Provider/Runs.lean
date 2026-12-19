module

public import QuodLibrary.Provider.Datum
public import Demonstrandum.Semantics.Binders.Rules

/-!
# The provider's bodies are the runs of their code

Each body of the provider's code is the body of code with binders at the levels of its
parameters (`QuodLibrary.Provider.Datum`). Here the two readings of each piece of that code are
related, at every count of handles and of openings, and so the interpreter at a body is the run
of its code at the values of its parameters, by adequacy: the receipt (`receiveBody_run`), the
answers (`queryBody_run`), the hearing (`providerHearing_run`), the decision
(`providerDecision_run`), the wrapper (`providerVerifier_run`) and the verdict after the hearing
(`providerVerdict_run`). A law of the provider's code starts from these: it is proved of the run
of the code, by the rules of the constructs, and reads no position. The run of the code that
rejects is the rejection (`rejected_run`).

The receipt's arm and the hearing's arm of the openings have a statement for each item of a
list. Their relation is by the lemma of such code: a variable bound before the list is behind
the list's variables, and a variable of the list is named by its level.

SKELETON: real.
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum

public section

/-! ## The two readings of each piece of code -/

theorem rejected_related {α : Type} (type : Ty) (values : List α) :
    Code.Related values (rejected type) (rejected type) :=
  .exit fun _ => .cases (Names.latest _ _) .nil fun _ => .ret (Names.latest _ _)

/-- The receipt's arm at a count, in the scope of the receipt's three reads of the state: the
commitment of each other position is a statement of a list, and what follows uses the variables
bound before the list behind the list's. -/
theorem receiveArm_related {α : Type} (com : Ty) (handles count : Nat) (kind : KindDecl)
    (state : Ty) (table commitments named held : α) :
    Code.Related [table, commitments, named, held]
      (receiveArm com handles count kind state 3 2 1)
      (receiveArm com handles count kind state table commitments named) := by
  refine .op .nil fun heard => .compute (.inject rfl) fun slot => ?_
  refine Code.Related.each (paired := Eq)
    (fun _ _ same extra _ _ rests => same ▸ .compute (.function (.cons
      (Names.behind (values := [slot, heard, table, commitments, named, held]) extra rfl
        (by simp)) .nil)) rests)
    (paired_self _) fun kept counted => ?_
  refine .compute (.sequence (NamesAll.map _ _ _ fun position _ => ?_)) fun stored =>
    .compute (.namedHandle (Names.behind (values := [slot, heard, table, commitments, named, held])
      (stored :: kept.reverse) rfl (by simp))) fun handle =>
    .compute .natural fun next =>
    .compute (.tuple (.cons (Names.latest _ _) (.cons (Names.recent [next, handle] stored _)
      (.cons (Names.behind (values := [slot, heard, table, commitments, named, held])
        (next :: handle :: stored :: kept.reverse) rfl (by simp)) .nil)))) fun after =>
    .compute (.tuple (.cons (Names.latest _ _) (.cons (Names.recent [after, next] handle _) .nil)))
      fun _ => .ret (Names.latest _ _)
  split
  · exact Names.behind (values := [slot, heard, table, commitments, named, held]) kept.reverse
      rfl (by simp)
  · exact Names.getD [] (counted ▸ bound_named _ kept) _
      (Names.behind (values := [slot, heard, table, commitments, named, held]) kept.reverse rfl
        (by simp))

theorem receivePast_related {α : Type} (com type : Ty) (values : List α) :
    Code.Related values (receivePast com type) (receivePast com type) :=
  .op .nil fun _ => rejected_related type _

theorem receiveCode_related {α : Type} (com opening : Ty) (handles openings : Nat)
    (kind : KindDecl) (held : α) :
    Code.Related [held] (receiveCode com opening handles openings kind 0)
      (receiveCode com opening handles openings kind held) :=
  .compute (.project rfl) fun _ => .compute (.project rfl) fun _ =>
    .compute (.project rfl) fun _ =>
    .natural rfl (Code.RelatedArms.generated _ _ (receivePast_related _ _ _) _ fun position =>
      receiveArm_related com handles position kind _ _ _ _ _) fun _ => .ret rfl

theorem queryCode_related {α : Type} (com opening : Ty) (same : Key) (item : Ty)
    (length handles openings : Nat) (state : Ty) (held handle index : α) :
    Code.Related [index, handle, held]
      (queryCode com opening same item length handles openings state 0 1 2)
      (queryCode com opening same item length handles openings state held handle index) := by
  refine .compute (.handleName rfl) fun name => .compute (.project rfl) fun commitments =>
    .compute (.project rfl) fun table =>
    .natural rfl (Code.RelatedArms.generated _ _ (rejected_related _ _) _ fun position => ?_)
      fun _ => .compute (.tuple (.cons rfl (.cons rfl .nil))) fun _ => .ret rfl
  repeat (first | intro _ | exact rfl | constructor)

/-- The openings heard at a count of handles, in any scope: the openings heard are a list of
statements, the sequence of each handle's openings is a part of their variables, and the slot of
each handle is a statement over the variables of the sequences. -/
theorem openingsArm_related {α : Type} (opening : Ty) (handles openings count : Nat)
    (values : List α) :
    Code.Related values (openingsArm opening handles openings count)
      (openingsArm opening handles openings count) := by
  refine Code.Related.each (paired := Eq) (fun _ _ _ _ _ _ rests => .op .nil rests)
    (paired_self _) fun heard counted => ?_
  refine Code.Related.each (paired := Eq)
    (fun _ _ same extra _ _ rests => same ▸ .compute (.sequence (NamesAll.of_paired extra
      (((counted ▸ bound_named values heard).drop _).take _))) rests)
    (paired_self _) fun rows held => ?_
  refine Code.Related.each
    (paired := fun level value => level < (rows.reverse ++ (heard.reverse ++ values)).length ∧
      Names (rows.reverse ++ (heard.reverse ++ values)) level value)
    (fun _ _ named extra _ _ rests => .compute (.inject (named.2.extend named.1 extra)) rests)
    (held ▸ bound_named (heard.reverse ++ values) rows) fun slots kept => ?_
  refine .compute (.tuple .nil) fun nothing =>
    .compute (.inject (Names.latest _ _)) fun unopened =>
    .compute (.sequence (NamesAll.map _ _ _ fun handle _ => ?_)) fun _ => .ret (Names.latest _ _)
  exact Names.getD [unopened, nothing] (kept ▸ bound_named _ slots) handle (Names.latest _ _)

theorem providerHearingCode_related {α : Type} (naturals : Nat) (transcript com opening : Ty)
    (handles openings : Nat) (claim : α) :
    Code.Related [claim] (providerHearingCode naturals transcript com opening handles openings 0)
      (providerHearingCode naturals transcript com opening handles openings claim) := by
  unfold providerHearingCode
  repeat (first | intro _ | exact rfl | exact NamesAll.replicate (by rfl) _ |
    exact Code.RelatedArms.generated _ _ (rejected_related _ _) _
      (fun _ => openingsArm_related _ _ _ _ _) | constructor)

theorem providerDecisionCode_related {α : Type} (naturals : Nat) (transcript output state : Ty)
    (claim heard : α) :
    Code.Related [heard, claim] (providerDecisionCode naturals transcript output state 0 1)
      (providerDecisionCode naturals transcript output state claim heard) := by
  repeat (first | intro _ | exact rfl | constructor)

theorem providerVerifierCode_related {α : Type} (naturals : Nat) (output com opening : Ty)
    (statics : List Size) (handles openings : Nat) (tag claim proof : α) :
    Code.Related [proof, claim, tag]
      (providerVerifierCode naturals output com opening statics handles openings 0 1 2)
      (providerVerifierCode naturals output com opening statics handles openings tag claim
        proof) := by
  repeat (first | intro _ | exact rfl | constructor)

theorem providerVerdictCode_related {α : Type} (naturals : Nat) (output com opening : Ty)
    (statics : List Size) (handles openings : Nat) (claim heard : α) :
    Code.Related [heard, claim]
      (providerVerdictCode naturals output com opening statics handles openings 0 1)
      (providerVerdictCode naturals output com opening statics handles openings claim heard) := by
  repeat (first | intro _ | exact rfl | constructor)

/-! ## The interpreter at each body is the run of its code -/

section Runs

variable {v : Vocabulary} (I : Interpretation v) (environment : Environment I)
  (naturals indices : List Nat)

/-- The interpreter at the receipt's body, at a state, is the run of the receipt's code. -/
theorem receiveBody_run (com opening : Ty) (handles openings : Nat) (kind : KindDecl)
    (held : Val I.carrier) :
    evalBody I environment naturals (receiveBody com opening handles openings kind) indices
        [held] =
      (receiveCode com opening handles openings kind held).run I environment naturals indices :=
  Code.adequate_body I environment naturals
    (receiveCode_related com opening handles openings kind held) indices

/-- The interpreter at the query's body, at a state, a handle and an index, is the run of the
query's code. -/
theorem queryBody_run (com opening : Ty) (same : Key) (item : Ty)
    (length handles openings : Nat) (state : Ty) (held handle index : Val I.carrier) :
    evalBody I environment naturals
        (queryBody com opening same item length handles openings state) indices
        [index, handle, held] =
      (queryCode com opening same item length handles openings state held handle index).run I
        environment naturals indices :=
  Code.adequate_body I environment naturals
    (queryCode_related com opening same item length handles openings state held handle index)
    indices

/-- The interpreter at the body of the hearing under the provider, at a claim, is the run of
its code. -/
theorem providerHearing_run (vocabulary : Vocabulary) (count : Nat) (claim transcript : Ty)
    (hearer : Signature) (package : PackageSignature) (com opening : Ty)
    (handles openings : Nat) (stated : Val I.carrier) :
    evalBody I environment naturals
        (providerHearing vocabulary count claim transcript hearer package com opening handles
          openings).body indices [stated] =
      (providerHearingCode count transcript com opening handles openings stated).run I
        environment naturals indices :=
  Code.adequate_body I environment naturals
    (providerHearingCode_related count transcript com opening handles openings stated) indices

/-- The interpreter at the body of the decision under the provider, at a claim and what the
hearing gave, is the run of its code. -/
theorem providerDecision_run (vocabulary : Vocabulary) (count : Nat)
    (claim transcript output : Ty) (decision : Signature) (package : PackageSignature)
    (state : Ty) (stated heard : Val I.carrier) :
    evalBody I environment naturals
        (providerDecision vocabulary count claim transcript output decision package state).body
        indices [heard, stated] =
      (providerDecisionCode count transcript output state stated heard).run I environment
        naturals indices :=
  Code.adequate_body I environment naturals
    (providerDecisionCode_related count transcript output state stated heard) indices

/-- The interpreter at the body of the wrapper of the provider, at a tag, a claim and a proof,
is the run of its code. -/
theorem providerVerifier_run (vocabulary : Vocabulary) (count : Nat) (claim output : Ty)
    (line check : Signature) (com opening : Ty) (statics : List Size) (handles openings : Nat)
    (tag stated proof : Val I.carrier) :
    evalBody I environment naturals
        (providerVerifier vocabulary count claim output line check com opening statics handles
          openings).body indices [proof, stated, tag] =
      (providerVerifierCode count output com opening statics handles openings tag stated
        proof).run I environment naturals indices :=
  Code.adequate_body I environment naturals
    (providerVerifierCode_related count output com opening statics handles openings tag stated
      proof) indices

/-- The interpreter at the body of the verdict after the hearing, at a claim and what the
hearing gave, is the run of its code. -/
theorem providerVerdict_run (vocabulary : Vocabulary) (count : Nat)
    (claim transcript output : Ty) (deciding check : Signature) (com opening : Ty)
    (statics : List Size) (handles openings : Nat) (stated heard : Val I.carrier) :
    evalBody I environment naturals
        (providerVerdict vocabulary count claim transcript output deciding check com opening
          statics handles openings).body indices [heard, stated] =
      (providerVerdictCode count output com opening statics handles openings stated heard).run I
        environment naturals indices :=
  Code.adequate_body I environment naturals
    (providerVerdictCode_related count output com opening statics handles openings stated heard)
    indices

/-- The run of the code that rejects is the rejection. -/
theorem rejected_run (type : Ty) :
    (rejected type (V := Val I.carrier)).run I environment naturals indices = exit .reject := by
  simp only [rejected, Code.run_exit, Ending.ofExit]

end Runs

end

end QuodLibrary.Provider
