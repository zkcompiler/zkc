module

public import Demonstrandum.Source.Compose
public import QuodSchemes.EqualRatio.Spec
public import QuodSchemes.RepeatedRound.Protocol

/-!
One form of what a library exports, at two schemes: the linked claim stage of equal ratio, whose
decision asks a challenge of a random oracle, and the round and the loop of rounds of the
repeated round. Each is its linked description with its typing; its interaction is computed
from the description, at a reader of what is heard and at the answers of what its decision asks.

The control: a description whose check is not linked is not supported, so it is not an export.
-/

namespace QuodSchemesTests.RepeatedRound.Shared

open Demonstrandum Demonstrandum.Source Quod.Datum

@[expose] public section

/-- What equal ratio's library exports: its claim stage. -/
def equalRatio : Exported QuodSchemes.EqualRatio.vocabulary :=
  ⟨QuodSchemes.EqualRatio.stage, by decide +kernel⟩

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

/-- The interaction of the loop of rounds at a number of rounds, under any interpretation of the
vocabulary, heard through the decoding of values. -/
def repeatedInteraction (I : Interpretation QuodSchemes.RepeatedRound.vocabulary)
    (answers : QueryImpl (Asks I) Id) (count : Nat) :=
  Exported.interaction I (decode I.carrier) answers repeated [count]

-- The control: the round with no check linked to its slot is not supported.
example : ¬ Supported QuodSchemes.RepeatedRound.vocabulary
    (.mk QuodSchemes.RepeatedRound.round 0 [] [] [] [] []) := by decide +kernel

-- The control: the loop with no round linked to its call is not supported.
example : ¬ Supported QuodSchemes.RepeatedRound.vocabulary
    (.mk QuodSchemes.RepeatedRound.repeated 0 [] []
      [(.mk QuodSchemes.RepeatedRound.holds 0 [] [] [] [], [])] [] []) := by decide +kernel

end

end QuodSchemesTests.RepeatedRound.Shared
