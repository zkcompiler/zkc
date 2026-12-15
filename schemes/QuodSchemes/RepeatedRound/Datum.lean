module

public import Quod.Description.Linked
public import QuodLibrary.Transport.Datum

/-!
# A round repeated: the descriptions

A claim is a Boolean, and it holds where it is `true`. One round is a description of its own:
the prover says a bit, the verifier draws a bit, and the round's output claim is that the claim
holds or the two bits are the same (`passes`). The protocol is a loop of as many rounds as its
one natural, each a call of the round at the claim that the loop carries, whose output is the
claim of the next round; a told check reads the last claim (`holds`). A false claim becomes true
only where a said bit is the coin drawn after it, one half at a round.

The descriptions are over the vocabulary of the transport unit at one slot of one byte, so that
the protocol can be deployed over the line; the checks are definitions by branches, which use
no declaration of it.
-/

namespace QuodSchemes.RepeatedRound

open Quod.Datum

@[expose] public section

/-- The vocabulary: the transport unit's, at one slot of one byte. -/
abbrev vocabulary : Vocabulary := QuodLibrary.Transport.vocabulary 1 1

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- The prover, whose witness is a Boolean, and which says values. -/
def prover : Role := ⟨false, .bool, unit, ⟨[], []⟩, [Core.send.key], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- Whether a claim holds or a said bit equals a drawn one (`claim || said == drawn`), by
branches; the parameters are the claim, the said bit and the drawn bit, the last nearest. -/
def passes : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .bool, .bool], .bool, ⟨[], []⟩⟩
  body := .mk [.branch .bool .boolean 2 [
      .mk [.branch .bool .boolean 1 [
        .mk [.branch .bool .boolean 0 [.mk [.compute .bool (.boolean true)] 0,
          .mk [.compute .bool (.boolean false)] 0]] 0,
        .mk [.branch .bool .boolean 0 [.mk [.compute .bool (.boolean false)] 0,
          .mk [.compute .bool (.boolean true)] 0]] 0]] 0,
      .mk [.compute .bool (.boolean true)] 0]] 0

/-- Whether a Boolean is true: the Boolean itself. -/
def holds : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool], .bool, ⟨[], []⟩⟩
  body := .mk [] 0

/-- The transcript of a round: the said bit and the drawn bit. -/
def roundTranscript : Ty := .tuple [.bool, .bool]

/-- One round: the prover says a bit, the verifier draws one, and the output claim is that the
claim holds or the two are the same. -/
def round : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [passes.signature]
  packages := []
  protocols := []
  signature := { naturals := 0, roles := [prover, verifier], claim := .bool, output := .bool,
                 transcript := roundTranscript, decisionInterface := ⟨[], []⟩ }
  body := .mk [.send 0 .bool 1, .coin 1 .bool, .shared (.call .bool 0 [] [4, 1, 0]),
    .shared (.compute unit (.tuple []))] [1, 0, 0]

/-- The round linked with its check. -/
def roundLinked : ResolvedDescription :=
  .mk round 0 [] [] [(.mk passes 0 [] [] [] [], [])] [] []

/-- The protocol: as many rounds as its one natural, each a call of the round at the carried
claim, its output carried to the next round; a told check reads the last claim. -/
def repeated : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [holds.signature]
  packages := []
  protocols := [round.signature]
  signature := { naturals := 1, roles := [prover, verifier], claim := .bool, output := unit,
                 transcript := .tuple [.sequence (.tuple [roundTranscript]) (.parameter 0)],
                 decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .loop (.parameter 0) [⟨.everyone, .bool, 2⟩] []
      (.mk [.invoke 0 [] [0, 1] 0 [2, 1] .bool [unit, unit] roundTranscript] [2]),
    .tell 0 [] [1], .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The protocol linked with its check and with the round. -/
def repeatedLinked : ResolvedDescription :=
  .mk repeated 0 [] [] [(.mk holds 0 [] [] [] [], [])] [] [(roundLinked, [])]

end

end QuodSchemes.RepeatedRound
