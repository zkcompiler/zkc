module

public import QuodSchemes.OpenedEntry.Evidence
public import QuodSchemes.OpenedEntry.Tree
public import Demonstrandum.Source.Round.Sent
public import Demonstrandum.Source.Round.Spoken
import Demonstrandum.Source.Round.Ideal
import Demonstrandum.Source.Round.Means

/-!
# An entry opened: the speaking group

The opening is a round that commits to a message, and its speaking group is the prover of that round
by the theorem on the class (`opening_prover`). So neither the program of the group nor its run is
taken apart here. What is said of the opening is the author's part:

- **what the check means behind its handle** (`opening_judged`): whether the payload's answer at the
  sum of the two positions passes;
- **the round completes at a related claim and witness** (`opening_completes`): the witness is the
  payload that the group commits, and the check holds at every value of the three challenges, since
  the witness is zero everywhere and the claim is true.

The tree of the scheme serves the one label at which the opening commits (`opening_served`), and the
opening says no value. So at names, where an oracle message is its payload, the program that
projection gives of the group ends the hearing of the scheme, with payloads in the clear, at the
transcript that it gives, and the ideal decision gives the empty tuple there (`speaker_ends`).
Nothing here is about a commitment, a line or the bytes of a proof.
-/

namespace QuodSchemes.OpenedEntry.Speaker

open Demonstrandum Demonstrandum.Opening Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodLibrary.Commitment
open QuodSchemes.OpenedEntry.Protocol
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Tree

public section

variable {I : Interpretation vocabulary}

/-! ## The round -/

/-- **The wire of the opening**: the kind's oracle message and three challenges. -/
theorem opening_wire : Round.wire Opening.linked [] =
    [.committed entriesLabel, .drawn (.bounded length), .drawn (.bounded length),
      .drawn (.bounded size)] := rfl

/-- **What the check of the opening means behind its handle**: whether the payload's answer at the
sum of the positions passes. The check asks the handle at that position, and the payload answers. -/
theorem opening_judged {Payload : OracleLabel → Type}
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (claim : Bool) (payload : Payload entriesLabel) (first second : Fin length)
    (drawn : Fin size) :
    judgedBy I ((Round.Behind.payloads read).answers [⟨entriesLabel, payload⟩])
      (meaning I accepts.linked [] [encode I.carrier handleType ⟨0⟩, .nat first.val,
        .nat second.val, .nat drawn.val, .bool claim]) =
      pure (.bool (passes (answerNat (read entriesLabel payload (positionAt (first + second))))
        drawn claim)) := by
  refine (congrArg (judgedBy I _) (accepts_meaning claim ⟨0⟩ first second drawn)).trans ?_
  refine (judgedBy_query (value := read entriesLabel payload (positionAt (first + second)))
    (queryNode_query ⟨0⟩ (first + second)) (by simp [Round.Behind.payloads]) rfl _).trans ?_
  exact judgedBy_pure _

/-! ## The author's part -/

/-- **The round completes at a related claim and witness**: the witness is the payload that the
group commits, and at every two positions and every natural the check holds behind its handle. -/
theorem opening_completes (claim : Bool) (known : El I.carrier witnessType)
    (related : inRelation I Zero.linked [] .bool witnessType claim known) :
    Round.Completes I openingExport [] claim (known, ()) fun _ _ => True := by
  obtain ⟨claimed, zero⟩ := (relates_iff _ _).mp related
  refine .of_steps (by cbv) ?_
  refine Exists.intro known (And.intro rfl fun (first : Fin length) (second : Fin length)
    (drawn : Fin size) => And.intro (Round.valueOf_eq_some.mpr
      ((opening_judged I.read claim known first second drawn).trans ?_))
      (Exists.intro () (Exists.intro ((), ()) ⟨rfl, rfl, trivial⟩)))
  exact congrArg (fun passed => pure (Val.bool passed))
    ((passes_iff _ _ _).mpr (.inr ⟨claimed, zero _⟩))

/-! ## The program at names -/

/-- A message at names: a chunk, or at a label a payload that the use commits. -/
abbrev Named (I : Interpretation vocabulary) :=
  Heard (List UInt8) OracleLabel (Provider.Unsalted (SentOf I grounds))

/-- The tree serves the one label at which the opening commits. -/
theorem opening_served (label : OracleLabel)
    (member : .committed label ∈ Round.wire Opening.linked []) : grounds.serves label = true := by
  rw [opening_wire] at member
  obtain rfl : label = entriesLabel := by simpa using member
  decide +kernel

variable [∀ type, SampleableType (CoinOf I type)]

/-- **The speaking group of the opening is the prover of its round**, by the theorem on the
class. -/
theorem opening_prover : Round.Prover I openingExport [] :=
  .of_round openingExport rfl (by decide +kernel) (by decide +kernel)

/-- **The program of the speaking group ends the hearing at an accepted transcript**: at a related
claim and witness, at every tape of samples, whatever answers its own operations and whichever coins
are chosen along the path, it gives the view of the transcript at which its path ends the hearing
with payloads in the clear, and the ideal decision gives the empty tuple there. -/
theorem speaker_ends (profile : Nat) (fixed : QueryImpl (signature I) Option) (tape : Tape I)
    (choose : Path (Named I) (CoinTypeOf vocabulary) (CoinOf I) →
      (type : CoinTypeOf vocabulary) → CoinOf I type)
    (claim : El I.carrier .bool) (known : El I.carrier witnessType)
    (related : inRelation I Zero.linked [] .bool witnessType claim known) :
    Ends (((namesOf I profile hearer decision [] .bool).over
        (Provider.Unsalted (SentOf I grounds))).hearing claim)
      (fun transcript view => view = transcript.1 ∧
        ((namesOf I profile hearer decision [] .bool).ideal (fun _ => Unit)
          fun label (payload : SentOf I grounds label) => I.read label payload.val).accepts claim
            transcript (.tuple []))
      (Speaking.said fixed (fun path type => some (choose path type))
        ((·.1) <$> (simulateQ (speakingNames I grounds profile)
          (givenView I <$> resolved I tape (meaning I speaker [0, 1]
            [encode I.carrier .bool claim, encode I.carrier witnessType known]))).run 0) []) :=
  have ⟨_, _, _, ends⟩ := opening_prover.sent rfl (by decide +kernel) stagePrograms.heard
    stagePrograms.decided stagePrograms.spoke opening_served (fun type member => by
      have member := opening_wire ▸ member
      simp at member) (opening_completes claim known related) fixed tape choose
  ends

end

end QuodSchemes.OpenedEntry.Speaker
