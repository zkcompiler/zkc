module

public import QuodSchemes.OpenedEntry.Generated
public import Demonstrandum.Bridge.Opening.Names
public import Demonstrandum.Source.Decision.Tree
public import Demonstrandum.Source.Tally.Bounds

/-!
# The opened entry: what its programs mean

Read at chunks, the hearer is the hearing of the opening (`hearing_same`), since it is the run
of the opening's public verifier (`Demonstrandum.Source.hearing_code`); read as deciding, the
decision gives what the decision fold of the opening gives (`deciding_same`, from
`Demonstrandum.Source.roleDecision_code`). So what the interaction at names hears at a place is
fixed by the values heard before it (`kinds`), and it hears at most one commitment
(`handlesAtMost`). It hears at most one value, by the opening's tally of the values heard
(`heardAtMost`, from `Demonstrandum.Source.StageHears.heard`). What the prover's program means is in
`QuodSchemes.OpenedEntry.Speaker`, beside what it says at names.
-/

namespace QuodSchemes.OpenedEntry

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodSchemes.OpenedEntry.Protocol

@[expose] public section

variable {I : Interpretation vocabulary}

/-! ## The programs read as the folds of the opening -/

/-- The hearer of the scheme, read at chunks, is the hearing of the opening. -/
theorem hearing_same (profile : Nat) (stated : El I.carrier .bool) :
    (namesOf I profile hearer decision [] .bool).hearing stated =
      openingHearing (heardChunk I profile) := by
  show hearingOfBy I (heardChunk I profile) (meaning I hearer [] _) = _
  exact (hearing_code (heardChunk I profile) stagePrograms.heard (sizes := []) rfl _).trans
    (opening_hearing _ _)

/-- Read as deciding, the decision of the scheme gives what the decision fold of the opening
gives, at every claim and transcript. -/
theorem deciding_same (claim transcript : Val I.carrier) :
    decidingOf I (meaning I decision [] [claim, transcript]) =
      decidingOf I (linkedDecision I Opening.linked [] claim transcript) :=
  roleDecision_code stagePrograms.decided claim transcript

/-! ## What the interaction at names hears -/

/-- What the interaction at names hears at a place: the commitment of the kind first, and then
nothing more. -/
def kindAt (_ : El I.carrier .bool)
    (before : List (Heard (List UInt8) OracleLabel (Name OracleLabel))) :
    Option (Option OracleLabel) :=
  match before with
  | [] => some (some entriesLabel)
  | _ => none

/-- **The kinds of the interaction at names are fixed by place**: it hears the commitment of the
kind, then draws its block and ends. -/
theorem kinds (profile : Nat) :
    (namesOf I profile hearer decision [] .bool).KindsByPlace kindAt := by
  intro stated
  rw [hearing_same]
  refine ⟨some entriesLabel, rfl, fun message => ⟨fun other => ?_, ?_⟩⟩
  · show (match heardChunk I profile handleType message with
      | none => .reject
      | some name => _ : Hearing _ (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)) = .reject
    have absent : heardChunk I profile handleType message = none :=
      heardChunk_handle I profile entriesLabel message other
    split
    · rfl
    · rename_i found
      exact absurd (absent.symm.trans found) (by simp)
  · show Hearing.KindsByPlace Heard.kind (kindAt stated) [message]
      (match heardChunk I profile handleType message with
        | none => .reject
        | some name => _ : Hearing _ (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier))
    split
    · trivial
    · exact fun _ _ _ => rfl

/-- The interaction at names hears at most one commitment, the one that the opening's
prover sends. -/
theorem handlesAtMost (profile : Nat) (stated : El I.carrier .bool) :
    ((namesOf I profile hearer decision [] .bool).hearing stated).HandlesAtMost 1 := by
  rw [hearing_same]
  refine ⟨fun chunk => ?_, fun label name => ⟨fun zero => absurd zero (by decide), ?_⟩⟩ <;>
  · dsimp only
    split
    · trivial
    · exact fun _ _ _ => trivial

/-- The opening is a checked stage with the scheme's hearer, so the bounds of the hearer are those
of the opening's tallies. -/
theorem stageHears : StageHears vocabulary Opening.linked hearer [] :=
  ⟨by decide +kernel, stagePrograms.heard, rfl⟩

/-- The interaction at names hears at most one value: the opening's tally of the values heard. -/
theorem heardAtMost (profile : Nat) (stated : El I.carrier .bool) :
    ((namesOf I profile hearer decision [] .bool).hearing stated).heardAtMost 1 :=
  stageHears.heard _ (by rfl) _

end

end QuodSchemes.OpenedEntry
