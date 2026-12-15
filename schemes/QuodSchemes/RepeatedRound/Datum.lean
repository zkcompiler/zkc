module

public import Quod.Description.Linked
public import QuodLibrary.Transport.Datum

/-!
# A round repeated: the descriptions

A claim is a Boolean, and it holds where it is `true`. One round is a description of its own,
at one natural, the top value of its challenge: the challenge is a natural below the size, one
more than the top value. The prover says a value below the size, the verifier draws a coin below
the size, and the round's output claim is that the claim holds or the two values are the same
(`passes`). The protocol is a loop of as many rounds as its first natural, each a call of the
round at the claim that the loop carries and at the top value, its second natural, whose output
is the claim of the next round; a told check reads the last claim (`holds`). A false claim
becomes true only where a said value is the coin drawn after it, one in the size at a round.

The size is written as the top value and one more, not as a natural of its own: a type below a
bound is a type of a coin, of a said value and of a format only where it has a value by its
form, which a bound with a constant term has and a bare natural does not
(`Quod.Datum.Ty.inhabited`). So every size that the naturals can name is positive.

The descriptions are over the vocabulary of the transport unit at one slot of one byte, so that
the protocol can be deployed over the line. The expressions of code have no equality of two
values, so the check compares the bytes of the two values in the core format at profile zero
by the unit's equality of bytes (`QuodLibrary.Transport.same`), which it declares.
-/

namespace QuodSchemes.RepeatedRound

open Quod.Datum

@[expose] public section

/-- The vocabulary: the transport unit's, at one slot of one byte. -/
abbrev vocabulary : Vocabulary := QuodLibrary.Transport.vocabulary 1 1

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- The size of a challenge, at the position of the natural that is its top value: one more
than that natural. -/
def sizeAt (position : Nat) : Size := .add (.parameter position) (.literal 1)

/-- A challenge: a natural below the size, at the position of the top value. -/
def challenge (position : Nat) : Ty := .bounded (sizeAt position)

/-- The prover, whose witness is a challenge at the position of the top value, and which says
values. -/
def prover (position : Nat) : Role :=
  ⟨false, challenge position, unit, ⟨[], []⟩, [Core.send.key], []⟩

/-- The public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- The bytes of a challenge in the core format at profile zero, of the value at a position. -/
def written (position : Nat) : Expression :=
  .function Core.formatWrite.key ⟨[.literal 0], [challenge 0]⟩ [position]

/-- Whether a claim holds or a said value equals a drawn one (`claim || said == drawn`): where
the claim is false, whether the bytes of the two values are the same. Its natural is the top
value; its parameters are the claim, the said value and the drawn value, the last nearest. -/
def passes : Def where
  vocabulary := ⟨[], [QuodLibrary.Transport.same], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.bool, challenge 0, challenge 0], .bool, ⟨[], []⟩⟩
  body := .mk [.branch .bool .boolean 2 [
      .mk [.compute .bytes (written 1), .compute .bytes (written 1),
        .compute .bool (.function QuodLibrary.Transport.same.key ⟨[], []⟩ [1, 0])] 0,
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

/-- The transcript of a round: the said value and the drawn value, at the position of the top
value. -/
def roundTranscript (position : Nat) : Ty := .tuple [challenge position, challenge position]

/-- One round, at the top value: the prover says a value below the size, the verifier draws
one, and the output claim is that the claim holds or the two are the same. -/
def round : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [passes.signature]
  packages := []
  protocols := []
  signature := { naturals := 1, roles := [prover 0, verifier], claim := .bool, output := .bool,
                 transcript := roundTranscript 0, decisionInterface := ⟨[], []⟩ }
  body := .mk [.send 0 (challenge 0) 1, .coin 1 (challenge 0),
    .shared (.call .bool 0 [.parameter 0] [4, 1, 0]),
    .shared (.compute unit (.tuple []))] [1, 0, 0]

/-- The round linked with its check. -/
def roundLinked : ResolvedDescription :=
  .mk round 0 [] [] [(.mk passes 0 [] [] [] [], [])] [] []

/-- The protocol, at the count of rounds and the top value: as many rounds as the count, each a
call of the round at the carried claim and the top value, its output carried to the next round;
a told check reads the last claim. -/
def repeated : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [holds.signature]
  packages := []
  protocols := [round.signature]
  signature := { naturals := 2, roles := [prover 1, verifier], claim := .bool, output := unit,
                 transcript := .tuple [.sequence (.tuple [roundTranscript 1]) (.parameter 0)],
                 decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .loop (.parameter 0) [⟨.everyone, .bool, 2⟩] []
      (.mk [.invoke 0 [.parameter 1] [0, 1] 0 [2, 1] .bool [unit, unit] (roundTranscript 1)]
        [2]),
    .tell 0 [] [1], .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The protocol linked with its check and with the round. -/
def repeatedLinked : ResolvedDescription :=
  .mk repeated 0 [] [] [(.mk holds 0 [] [] [] [], [])] [] [(roundLinked, [])]

end

end QuodSchemes.RepeatedRound
