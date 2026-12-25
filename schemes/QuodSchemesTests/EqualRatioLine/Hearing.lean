module

import QuodSchemes.EqualRatio.Protocol
import QuodSchemes.EqualRatioLine.Hearing
import QuodSchemesTests.EqualRatioLine.Runs

/-! The two sides of equal ratio over the line at the wire, and the conditions of the line, used and
controlled.

The use is the goal of soundness: its statement follows from a round-by-round record of the
interaction alone, since everything else that the line's theorem asks holds of the scheme
(`sound_of_record`). The relation and the decision are those of the protocol over a finite field. At
one claim the two sides meet: whatever answers the draw of the nonce and whatever coins come, the
prover's program says a path at whose end the hearing has the program's transcript, which is
accepted.

The controls: where no own operation is answered the prover's program says nothing, so it is no
speaker without randomness; another response is not accepted; at a slot of 7 bytes the hearing over
the integers modulo `2 ^ 31 - 1` is not permitted; the hearing has a block of coins; and messages
that are no commitment or no field element are rejected. -/

namespace QuodSchemesTests.EqualRatioLine.Hearing

open Demonstrandum Quod.Datum OracleComp QuodLibrary.Transport QuodSchemes.EqualRatioLine
open QuodLibrary.Arithmetic (Presented carrier)
open QuodLibraryTests.Primes (small smallField)

/-! ## The goal of soundness -/

/-- **The goal of soundness, from a record of the interaction**: where the hearer and the decision
are round by round sound for the claims that have a witness in the relation, with an error of at
most one over the number of elements, the line's theorem gives the statement of the goal. -/
theorem sound_of_record {width : Nat} (decided : Decided width) (F : Type) [Field F]
    [DecidableEq F] [SampleableType F] (presented : Presented F)
    (fits : reduces width presented.ranked.size = true)
    [samplers : ∀ type,
      SampleableType (CoinOf (interpretation width decided.checked F presented) type)]
    {error : El (carrier F) claimG → Path (Val (carrier F)) (CoinTypeOf (vocabulary width))
      (CoinOf (interpretation width decided.checked F presented)) → ENNReal}
    (sound : RoundByRound (interaction decided.checked F presented)
      (fun stated (_ : Unit) => ∃ x : F, relates (interpretation width decided.checked F presented)
        linkedRelation [] [encode (carrier F) claimG stated, ofField x])
      (fun _ (_ : Unit) => True) (Backward.unit _ _ _ _) error)
    (below : ∀ stated path, error stated path ≤ 1 / (presented.ranked.size : ENNReal)) :
    statement width decided.checked F presented (request width) ⟨0, Nat.zero_lt_two⟩ := by
  refine (statement_iff decided F presented fits _ _).mpr ⟨rfl, ?_⟩
  let : ∀ type, SampleableType
      (CoinOf (table decided F presented).model.interpretation type) := samplers
  refine goal_of_line (table decided F presented) (scheme width presented.ranked.size)
    ⟨0, Nat.zero_lt_two⟩ rfl rfl rfl
    (lineDeployed _ (table_installed decided F presented) (read decided F presented) _)
    (written decided.checked F presented) _ sound 1 (atMost decided.checked F presented)
    (1 / (presented.ranked.size : ENNReal)) below (fun _ => Iff.rfl) fun budget =>
      ⟨_, errorAt_sound width (pos_of_reduces fits) budget, ?_⟩
  rw [pow_one, Nat.cast_add, Nat.cast_one]
  rfl

/-! ## The protocol

The programs decide what the protocol over a finite field decides, at every width and every
presented field: the claims that have a witness are those that the protocol relates, and the
transcripts that are accepted are those that pass its check. -/

example {width : Nat} (decided : Decided width) (F : Type) [Field F] [DecidableEq F]
    (presented : Presented F) (g h u v : F) :
    (∃ x : F, relates (interpretation width decided.checked F presented) linkedRelation []
        [ofClaim g h u v, ofField x]) ↔
      QuodSchemes.EqualRatio.Protocol.related F ⟨g, h, u, v⟩ () :=
  exists_congr fun x => relates_iff decided.checked F presented g h u v x
example {width : Nat} (decided : Decided width) (F : Type) [Field F] [DecidableEq F]
    (presented : Presented F) (g h u v a b c z : F) :
    (interaction decided.checked F presented).accepts (claimAt g h u v) (ofTranscript a b c z) () ↔
      QuodSchemes.EqualRatio.Protocol.checks F ⟨g, h, u, v⟩ ⟨a, b, c, z⟩ :=
  accepted_iff decided.checked F presented g h u v a b c z

/-! ## The honest run at the wire

The claim is `(3, 5, 21, 35)` over the integers modulo `2 ^ 31 - 1`, which holds at the
witness 7. -/

/-- The interpretation of the runs, and the scheme's verifier in it. -/
abbrev I : Interpretation (vocabulary 8) := interpretation 8 narrow.checked (ZMod small) smallField
abbrev verifier := interaction narrow.checked (ZMod small) smallField

-- The claim is of the witness 7 and not of 8, and with 36 for 35 it is of no witness.
example : relates I linkedRelation [] [encode I.carrier claimG (claimAt 3 5 21 35), ofField 7] :=
  (relates_claimAt narrow.checked _ smallField _ 7).mpr
    ⟨3, 5, congrArg₂ (claimAt 3 5) (by decide +kernel) (by decide +kernel)⟩
example : ¬ relates I linkedRelation [] [ofClaim 3 5 21 35, ofField 8] := by
  rw [relates_iff]
  decide +kernel
example : ¬ ∃ x : ZMod small, relates I linkedRelation [] [ofClaim 3 5 21 36, ofField x] := by
  rintro ⟨x, related⟩
  obtain ⟨first, second⟩ := (relates_iff narrow.checked _ smallField ..).mp related
  have crossed : (36 : ZMod small) * 3 = 21 * 5 := by rw [first, second]; ring
  exact absurd crossed (by decide +kernel)

/-- The prover's program at the claim and its witness, read at the wire. -/
def speaker : LineSpeaking I (Val I.carrier) :=
  simulateQ (classify I) (meaning I linkedSpeaker [0, 1] [ofClaim 3 5 21 35, ofField 7])

-- **The two sides meet**: whatever answers the own operations, and whatever coins a chooser gives,
-- the program returns a transcript, its path ends the hearing at that transcript, and the
-- transcript is accepted.
example (answers : QueryImpl (signature I) Id)
    (choose : ValuePath I → (type : CoinTypeOf (vocabulary 8)) → CoinOf I type) :
    ∃ path transcript,
      Speaking.said (answering answers) (fun path type => some (choose path type)) speaker [] =
          some (.tuple [transcript, .tuple [], .tuple [.tuple []]], path) ∧
        (verifier.hearing (claimAt 3 5 21 35)).advance path = some (.done transcript) ∧
        verifier.accepts (claimAt 3 5 21 35) transcript () := by
  let nonce : ZMod small := answers (.inl (drawnNonce narrow.checked (ZMod small) smallField))
  let first : Val I.carrier := ofCommit (nonce * 3) (nonce * 5)
  let coin : ZMod small := choose [.heard first] fieldCoin
  refine ⟨[.heard first, .coin fieldCoin coin, .heard (ofField (nonce + coin * 7))],
    ofTranscript (nonce * 3) (nonce * 5) coin (nonce + coin * 7), ?_, ?_, ?_⟩
  · rw [speaker, speaking_eq]
    rfl
  · rw [hearing_eq]
    rfl
  · rw [accepted_iff]
    constructor <;> ring

-- The control: where no own operation is answered the program says nothing.
example (choose : ValuePath I → (type : CoinTypeOf (vocabulary 8)) → CoinOf I type) :
    Speaking.said (m := Option) ⟨fun _ => none⟩ (fun path type => some (choose path type)) speaker
      [] = none := by
  rw [speaker, speaking_eq]
  rfl

-- The control: at the nonce 1 and the coin 2 the response is 15, and 16 is not accepted.
example : verifier.accepts (claimAt 3 5 21 35) (ofTranscript 3 5 2 15) () ∧
    ¬ verifier.accepts (claimAt 3 5 21 35) (ofTranscript 3 5 2 16) () := by
  rw [accepted_iff, accepted_iff]
  decide +kernel

/-! ## The conditions of the line -/

-- At a slot of 8 bytes the hearing is permitted, and at 7 it is not: seven bytes do not reduce to
-- the modulus.
example (stated) : (verifier.hearing stated).permits (fun type => slotSupports I 8 type = true) 1 :=
  slot_permits narrow.checked _ smallField (by decide +kernel) stated
example (stated) :
    ¬ (verifier.hearing stated).permits (fun type => slotSupports I 7 type = true) 1 := by
  rw [hearing_eq]
  exact fun permitted => absurd (permitted (ofCommit 3 5)).1 (by decide +kernel)

-- The hearing draws a coin after a commitment, so it has a block.
example (stated) : ¬ (verifier.hearing stated).blocksAtMost 0 := by
  rw [hearing_eq]
  exact fun none => none (ofCommit 3 5)

-- A first message that is no commitment is a rejection, and so is a second that is no field
-- element.
example (stated) (coin : ZMod small) :
    (verifier.hearing stated).advance [.heard (ofField 3)] = some .reject ∧
      (verifier.hearing stated).advance [.heard (ofCommit 3 5), .coin fieldCoin coin,
        .heard (ofCommit 3 5)] = some .reject := by
  rw [hearing_eq]
  exact ⟨rfl, rfl⟩

end QuodSchemesTests.EqualRatioLine.Hearing
