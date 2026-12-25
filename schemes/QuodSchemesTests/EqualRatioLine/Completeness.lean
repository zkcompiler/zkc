module

import QuodSchemes.EqualRatioLine.Completeness
import QuodSchemesTests.EqualRatioLine.Runs
import Demonstrandum.Bridge.Program.Speaking
import Demonstrandum.Bridge.World.Coins

/-! The completeness of equal ratio over the line, used and controlled.

The use is the statement of the goal over the integers modulo `2 ^ 31 - 1` at a slot of 8 bytes,
whatever draws the field's elements.

The prover's nonce is the first field element of the tape, and a second sample would be the
second: the two places of a tape are apart, so two samples of one type may differ.

The control: at the claim `(3, 5, 21, 36)`, which has no witness, the prover's program does not
pass with no chance, at any tape. Against the coin one it says a response that the decision
rejects, since `35` is not `36`. So the bound that the line's theorem asks is of the claims that
the relation relates, and holds of no other by the nonce alone. -/

namespace QuodSchemesTests.EqualRatioLine.Completeness

open Demonstrandum Quod.Datum OracleComp QuodLibrary.Transport QuodSchemes.EqualRatioLine
open QuodLibrary.Arithmetic (Presented carrier)
open QuodLibraryTests.Primes (small smallField)

/-! ## The goal -/

example :
    statement 8 narrow.checked (ZMod small) smallField (request 8) ⟨1, Nat.one_lt_two⟩ :=
  complete_holds narrow (ZMod small) smallField (by decide +kernel)

/-! ## The tape -/

/-- The interpretation of the runs, and the scheme's verifier in it. -/
abbrev I : Interpretation (vocabulary 8) := interpretation 8 narrow.checked (ZMod small) smallField
abbrev verifier := interaction narrow.checked (ZMod small) smallField

-- The nonce is the first place of the tape, and the tape after it begins at the second.
example (tape : Tape I) : nonceAt narrow.checked (ZMod small) smallField tape = tape 0 fieldCoin :=
  rfl
example (tape : Tape I) :
    nonceAt narrow.checked (ZMod small) smallField (Tape.rest I tape) = tape 1 fieldCoin := rfl

/-! ## The control -/

/-- The uniform draws of the coins. -/
noncomputable instance coins (type : CoinTypeOf (vocabulary 8)) : SampleableType (CoinOf I type) :=
  (sampling 8 narrow.checked (ZMod small) smallField).uniform type

/-- A chooser of coins that gives one at the field. -/
noncomputable def ones : ValuePath I → (type : CoinTypeOf (vocabulary 8)) → CoinOf I type :=
  fun _ type =>
    if same : type = fieldCoin then same ▸ (1 : ZMod small) else Classical.ofNonempty

example (tape : Tape I) :
    ¬ FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly (verifier.hearing (claimAt 3 5 21 36))
      (simulateQ (classify I) (resolved I tape
        (meaning I linkedSpeaker [0, 1] [ofClaim 3 5 21 36, ofField 7])))
      (fun transcript _ => verifier.accepts (claimAt 3 5 21 36) transcript ()) 0 := by
  intro passes
  obtain ⟨result, path, transcript, said, reached, kept, -⟩ := chooser_returns passes ones
  let nonce : ZMod small := nonceAt narrow.checked (ZMod small) smallField tape
  have computed : Prod.snd <$> (simulateQ (chooserSpeaker I ones) (resolved I tape
      (meaning I linkedSpeaker [0, 1] [ofClaim 3 5 21 36, ofField 7]))).run [] =
        pure [.heard (ofCommit (nonce * 3) (nonce * 5)), .coin fieldCoin (1 : ZMod small),
          .heard (ofField (nonce + 1 * 7))] := by
    rw [meaning_at]
    rfl
  rw [said, map_pure, OracleComp.pure_inj] at computed
  change path = _ at computed
  subst computed
  have ended : (verifier.hearing (claimAt 3 5 21 36)).advance
      [.heard (ofCommit (nonce * 3) (nonce * 5)), .coin fieldCoin (1 : ZMod small),
        .heard (ofField (nonce + 1 * 7))] =
      some (.done (ofTranscript (nonce * 3) (nonce * 5) 1 (nonce + 1 * 7))) := by
    rw [hearing_eq]
    rfl
  obtain rfl : ofTranscript (nonce * 3) (nonce * 5) 1 (nonce + 1 * 7) = transcript :=
    Hearing.done.inj (Option.some.inj (ended.symm.trans reached))
  obtain ⟨-, second⟩ := (accepted_iff narrow.checked (ZMod small) smallField ..).mp kept
  have apart : ((1 : ZMod small) * 7) * 5 = 1 * 36 := by linear_combination second
  exact absurd apart (by decide +kernel)

end QuodSchemesTests.EqualRatioLine.Completeness
