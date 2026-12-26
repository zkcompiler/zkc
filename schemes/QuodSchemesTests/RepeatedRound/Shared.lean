module

public import Demonstrandum.Source.Compose
public import QuodSchemes.EqualRatio.Spec
public import QuodSchemes.RepeatedRound.Protocol

/-!
One form of what a library exports, at two schemes: the linked claim stage of equal ratio, whose
decision asks a challenge of a random oracle, and the round and the loop of rounds of the
repeated round. Each is its linked description with its typing; its interaction is computed
from the description, at a reader of what is heard and at the answers of what its decision asks.

The controls: a description whose check is not linked is not supported, so it is not an export;
and a round whose challenge's size is a bare natural does not check, since a bounded type must be
inhabited by its form and a bare natural may be zero, while the same round at the size one more
than a natural checks.
-/

namespace QuodSchemesTests.RepeatedRound.Shared

open Demonstrandum Demonstrandum.Source Quod.Datum
open QuodSchemes.RepeatedRound.Protocol (unit)

@[expose] public section

/-- What equal ratio's library exports: its claim stage. -/
def equalRatio : Exported QuodSchemes.EqualRatio.vocabulary :=
  ⟨QuodSchemes.EqualRatio.Proving.linked, by decide +kernel⟩

/-- What the repeated round exports of one round. -/
def round : Exported QuodSchemes.RepeatedRound.vocabulary :=
  QuodSchemes.RepeatedRound.Protocol.roundExport

/-- What the repeated round exports of the loop of rounds. -/
def repeated : Exported QuodSchemes.RepeatedRound.vocabulary :=
  QuodSchemes.RepeatedRound.Protocol.repeatedExport

/-- The interaction of equal ratio's export, computed at a field, heard through the decoding of
values and with the challenges answered by a function. -/
noncomputable def equalRatioInteraction (F : Type) [Field F] [DecidableEq F] [SampleableType F]
    (answers : QueryImpl (Asks (QuodSchemes.EqualRatio.interpretation F)) Id) :=
  Exported.interaction (QuodSchemes.EqualRatio.interpretation F)
    (decode (QuodSchemes.EqualRatio.interpretation F).carrier) answers equalRatio []

/-- The interaction of the loop of rounds at a number of rounds and a top value of a challenge,
under any interpretation of the vocabulary, heard through the decoding of values. -/
def repeatedInteraction (I : Interpretation QuodSchemes.RepeatedRound.vocabulary)
    (answers : QueryImpl (Asks I) Id) (count top : Nat) :=
  Exported.interaction I (decode I.carrier) answers repeated [count, top]

/-- The round at a challenge whose size is a type, with the check's signature at it. -/
def roundAt (challenge : Ty) : Description :=
  { QuodSchemes.RepeatedRound.Round.description with
    signature := { QuodSchemes.RepeatedRound.Round.description.signature with
      roles := [⟨false, challenge, unit, ⟨[], []⟩, [Core.send.key], []⟩,
        ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩]
      transcript := .tuple [challenge, challenge] }
    slots := [⟨1, [.bool, challenge, challenge], .bool, ⟨[], []⟩⟩]
    body := .mk [.send 0 challenge 1, .coin 1 challenge,
      .shared (.call .bool 0 [.parameter 0] [4, 1, 0]),
      .shared (.compute unit (.tuple []))] [1, 0, 0] }

/-- Whether a description checks. -/
def checks (description : Description) : Bool :=
  match description.typed with
  | .ok _ => true
  | .error _ => false

-- The round is the round at its challenge, one more than its natural, and it checks.
example : roundAt (QuodSchemes.RepeatedRound.Protocol.challenge 0) =
    QuodSchemes.RepeatedRound.Round.description := rfl
example : checks (roundAt (QuodSchemes.RepeatedRound.Protocol.challenge 0)) = true := by
  decide +kernel

-- The control at the lower edge: at a challenge whose size is the bare natural, which may be
-- zero, the round does not check: neither the value said nor the coin is of a type inhabited by
-- its form.
example : checks (roundAt (.bounded (.parameter 0))) = false := by decide +kernel

-- The control: the round with no check linked to its slot is not supported.
example : ¬ Supported QuodSchemes.RepeatedRound.vocabulary
    (.mk QuodSchemes.RepeatedRound.Round.description 0 [] [] [] [] []) := by decide +kernel

-- The control: the loop with no round linked to its call is not supported.
example : ¬ Supported QuodSchemes.RepeatedRound.vocabulary
    (.mk QuodSchemes.RepeatedRound.Repeated.description 0 [] []
      [(QuodSchemes.RepeatedRound.holds.linked, [])] [] []) := by decide +kernel

end

end QuodSchemesTests.RepeatedRound.Shared
