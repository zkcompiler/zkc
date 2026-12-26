module

public import QuodSchemes.RepeatedRound.Generated
public import QuodSchemes.RepeatedRound.Loop
public import Demonstrandum.Source.Decision.Tree
public import Demonstrandum.Semantics.Checked.Law
public import Demonstrandum.Semantics.Checked.Reads

/-!
# The repeated round: what its programs mean

The loop has an open count of rounds, so no program of it is computed at a claim. What each means is
had from the ties between a program that projection gives and the run of its description, at every
count of rounds and every top value.

Read over universal values, the hearer is the hearing of the protocol's exported interaction
(`hearing_same`), since it is the run of the protocol's public verifier
(`Demonstrandum.Source.hearing_code`), and it has at most as many blocks as rounds (`atMost`, from
the protocol's tally of blocks). The decision performs nothing (`decision_only`), and read as
deciding it gives what the decision fold of the protocol gives (`decision_answered`, from
`Demonstrandum.Source.roleDecision_code`), which is what the protocol's exported interaction
accepts. The prover's program is the run of the protocol's prover (`speaker_meaning`). A claim is
valid exactly where the relation holds of it and some value below the size (`related`).
-/

namespace QuodSchemes.RepeatedRound

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol

@[expose] public section

variable {I : Interpretation vocabulary}

/-! ## The verifier -/

/-- The hearer of the scheme, read over universal values, is the hearing of the protocol's
exported interaction. -/
theorem hearing_same (count top : Nat) (stated : El I.carrier .bool) :
    (valueInteraction I hearer decision [count, top] .bool).hearing stated =
      (repeatedExport.interaction I (decode I.carrier) noAnswers [count, top]).hearing
        (encode I.carrier .bool stated) :=
  hearing_code (decode I.carrier) stagePrograms.heard (sizes := [count, top]) rfl _

/-- The protocol is a checked stage with the scheme's hearer, at every count and top value, so the
bounds of the hearer are those of the protocol's tallies. -/
theorem stageHears (count top : Nat) :
    StageHears vocabulary Repeated.linked hearer [count, top] :=
  ⟨by decide +kernel, stagePrograms.heard, rfl⟩

/-- The hearer has at most as many blocks as rounds. -/
theorem atMost (count top : Nat) (stated : El I.carrier .bool) :
    ((valueInteraction I hearer decision [count, top] .bool).hearing stated).blocksAtMost
      count := by
  obtain ⟨last, same, folded⟩ := Loop.blocks_tally count top
  exact same ▸ (stageHears count top).blocks _ folded _

/-- Read as deciding, the decision gives what the decision fold of the loop gives, at every
claim and transcript. -/
theorem decision_answered (count top : Nat) (claim transcript : Val I.carrier) :
    answeredBy I noAnswers (meaning I decision [count, top] [claim, transcript]) =
      answeredBy I noAnswers (linkedDecision I Repeated.linked [count, top] claim transcript) := by
  unfold answeredBy
  rw [roleDecision_code stagePrograms.decided]

/-- The decision performs nothing: its interface has no key. -/
theorem decision_only (count top : Nat) (claim transcript : Val I.carrier) :
    Effects.Only [] (meaning I decision [count, top] [claim, transcript]) :=
  decision_keys ▸ ResolvedDescription.roleProgram_only I stagePrograms.decided _ _

/-! ## The prover -/

/-- The program of the scheme's speaking group means the run of the protocol's prover. -/
theorem speaker_meaning (given : List Nat) (values : List (Val I.carrier)) :
    meaning I speaker given values = Repeated.linked.run I [0] given values :=
  ResolvedDescription.roleProgram_run stagePrograms.spoke given values

/-! ## The relation -/

/-- That a claim is valid: it is true, of some witness. -/
def valid (stated : El I.carrier .bool) : Prop :=
  ∃ witness, holdsTrue (encode I.carrier .bool stated) witness

/-- The relation's meaning is the claim. -/
theorem relation_meaning (count top : Nat) (stated : El I.carrier .bool)
    (witness : Val I.carrier) :
    meaning I Valid.linked [count, top] [.bool stated, witness] = pure (.bool stated) := rfl

/-- A claim is valid exactly where the relation holds of it and some value below the size. -/
theorem related (count top : Nat) (stated : El I.carrier .bool) :
    valid stated ↔ ∃ witnessed : El I.carrier (.bounded (challengeSize top)),
      relates I Valid.linked [count, top] [encode I.carrier .bool stated,
        encode I.carrier (.bounded (challengeSize top)) witnessed] := by
  refine ⟨fun ⟨_, held⟩ => ⟨⟨0, challengeSize_pos top⟩, ?_⟩, fun ⟨_, held⟩ => ⟨(), ?_⟩⟩
  · show meaning I Valid.linked [count, top] [.bool stated, _] = pure (.bool true)
    rw [relation_meaning]
    exact congrArg pure held
  · have same : meaning I Valid.linked [count, top] [.bool stated, _] = pure (.bool true) := held
    rw [relation_meaning, OracleComp.pure_inj] at same
    exact same

end

end QuodSchemes.RepeatedRound
