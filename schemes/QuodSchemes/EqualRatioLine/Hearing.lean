module

public import Demonstrandum.Source.Tally.Bounds
public import QuodLibrary.Arithmetic.Format
public import QuodSchemes.EqualRatioLine.Code
import Demonstrandum.Bridge.Line.HeardValues

/-!
# Equal ratio over the line: its two sides at the wire, and the conditions of the line

The scheme's verifier as the theory reads it is the interaction of the hearer and the decision over
universal values (`interaction`). Its hearing at every claim hears a commitment, says a coin of the
field and hears a response, and ends with the three (`hearing_eq`); a message that is no commitment,
or no response, is a rejection. It accepts the transcript exactly where the two equations of the
response hold (`accepted_iff`).

The prover's program at the wire is a speaker (`speaking_eq`): it says the commitment, awaits a coin
of the field and says the response. Its one own operation is the draw of the nonce.

What the line asks of a scheme beside its games holds here at every width and every presented
field. The hearing has at most one block (`atMost`), of one coin, which a slot of the width gives
where its bytes reduce to the number of elements (`slot_permits`); both are read off the
description by its tallies (`Demonstrandum.Source.StageHears`). At the bytes, every value reads back
from its chunk (`readable`) and two claims are not written alike (`written`), since the formats of a
presented field read back what they write.
-/

namespace QuodSchemes.EqualRatioLine

open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp
open QuodLibrary.Arithmetic (carrier Presented formats_readsBack)

@[expose] public section

variable {width : Nat} (checked : (vocabulary width).check = .ok ())
  (F : Type) [Field F] [DecidableEq F] (presented : Presented F)

/-- The coin that the verifier draws: a field element. -/
def fieldCoin : CoinTypeOf (vocabulary width) := ⟨fieldG, rfl⟩

/-- The scheme's verifier as the theory reads it: the hearer and the decision over universal
values. -/
abbrev interaction : Interaction (Val (carrier F)) (CoinTypeOf (vocabulary width))
    (CoinOf (interpretation width checked F presented)) (El (carrier F) claimG) (Val (carrier F))
    Unit :=
  valueInteraction (interpretation width checked F presented) linkedHearer linkedDecision [] claimG

/-! ## What is heard, and what is accepted -/

/-- **The hearing**, at every claim: a commitment heard, a coin of the field said and a response
heard, and the three as the transcript. A first message that is no commitment is a rejection, and so
is a second that is no field element. -/
theorem hearing_eq (stated : El (carrier F) claimG) :
    (interaction checked F presented).hearing stated =
      .hear fun first => match readCommit first with
        | some (a, b) => .coin fieldCoin fun coin : F => .hear fun second =>
          match readField second with
          | some response => .done (ofTranscript a b coin response)
          | none => .reject
        | none => .reject := by
  show hearingOf (interpretation width checked F presented)
    (meaning (interpretation width checked F presented) linkedHearer []
      [encode (carrier F) claimG stated]) = _
  rw [meaning_hearer]
  refine (hearingOfBy_query_bind (decode (carrier F)) (heardCommit checked F presented) _).trans ?_
  refine (hearingAtBy_hears (decode (carrier F)) (heardCommit checked F presented) _ rfl).trans
    (congrArg Hearing.hear (funext fun first => ?_))
  have same : decode (carrier F) (heardCommit checked F presented).reply first =
      decode (carrier F) commitG first := rfl
  unfold readCommit
  cases found : decode (carrier F) commitG first with
  | none => simp only [same, found]; rfl
  | some commit =>
    simp only [same, found]
    refine (hearingOfBy_query_bind (decode (carrier F)) (drawnCoin checked F presented) _).trans ?_
    obtain ⟨_, drawn⟩ := hearingAtBy_coin (decode (carrier F)) (drawnCoin checked F presented)
      (fun reply => hearingOfBy (interpretation width checked F presented) (decode (carrier F))
        (perform (heardResponse checked F presented) >>= fun response : F =>
          pure (ofTranscript commit.1 commit.2.1 reply response))) rfl
    refine drawn.trans (congrArg (Hearing.coin fieldCoin) (funext fun coin : F => ?_))
    refine (hearingOfBy_query_bind (decode (carrier F)) (heardResponse checked F presented)
      _).trans ?_
    refine (hearingAtBy_hears (decode (carrier F)) (heardResponse checked F presented) _ rfl).trans
      (congrArg Hearing.hear (funext fun second => ?_))
    have same : decode (carrier F) (heardResponse checked F presented).reply second =
        readField second := rfl
    cases found : readField second with
    | none => simp only [same, found]; rfl
    | some response => simp only [same, found]; rfl

/-- **What is accepted**: a transcript is accepted at a claim exactly where the response times each
base is the commitment of that base plus the coin times the value of that base. -/
theorem accepted_iff (g h u v a b c z : F) :
    (interaction checked F presented).accepts (claimAt g h u v) (ofTranscript a b c z) () ↔
      z * g = a + c * u ∧ z * h = b + c * v := by
  have means := meaning_decision checked F presented g h u v a b c z
  constructor
  · rintro ⟨output, returns⟩
    by_contra misses
    rw [ite_eq_right misses] at means
    exact exit_ne_pure _ _ (means.symm.trans returns)
  · intro holds
    exact ⟨_, means.trans (ite_eq_left holds)⟩

/-! ## What is said -/

/-- **The prover's program at the wire**, at the witness `x`: a nonce `r` drawn, the commitment
`(r * g, r * h)` said, a coin `c` of the field awaited, and the response `r + c * x` said. The draw
of the nonce is its one own operation. -/
theorem speaking_eq (g h u v x : F) :
    simulateQ (classify (interpretation width checked F presented))
        (meaning (interpretation width checked F presented) linkedSpeaker [0, 1]
          [ofClaim g h u v, ofField x]) =
      Speaking.asking (perform (drawnNonce checked F presented)) >>= fun nonce : F =>
      Speaking.say (ofCommit (nonce * g) (nonce * h)) >>= fun _ =>
      Speaking.await fieldCoin >>= fun coin : F =>
      Speaking.say (ofField (nonce + coin * x)) >>= fun _ =>
        pure (.tuple [ofTranscript (nonce * g) (nonce * h) coin (nonce + coin * x),
          .tuple [], .tuple [.tuple []]]) := by
  rw [meaning_speaker]
  rfl

/-! ## The conditions of the line -/

/-- The protocol is a checked stage with the scheme's hearer, so the bounds of the hearing are those
of the description's tallies. -/
theorem stageHears : StageHears (vocabulary width) Exchange.linked linkedHearer [] :=
  ⟨stage_checked width, hearer_generated width, rfl⟩

/-- **One block**: the hearing has at most one block of coins. -/
theorem atMost (stated : El (carrier F) claimG) :
    ((interaction checked F presented).hearing stated).blocksAtMost 1 :=
  stageHears.blocks (last := (1, false)) _ rfl _

/-- The coins of the description: one to a block, a field element. -/
theorem coins_tally {ok : GroundTy → Bool} (fits : ok fieldG = true) :
    (Exchange.linked.tally (coinTally ok 1) [] 0).isSome := by
  have computed : Exchange.linked.tally (coinTally ok 1) [] 0 =
      (if ok fieldG && decide (0 < 1) then some 1 else none).bind fun _ => some 0 := rfl
  rw [computed, fits]
  rfl

/-- **The slot permits the hearing** where its bytes reduce to the number of elements: a block holds
one coin, a field element. -/
theorem slot_permits (fits : reduces width presented.ranked.size = true)
    (stated : El (carrier F) claimG) :
    ((interaction checked F presented).hearing stated).permits
      (fun type => slotSupports (interpretation width checked F presented) width type = true) 1 :=
  stageHears.permits
    (ok := coinReduces (interpretation width checked F presented).ranks.sizes width) _
    (coins_tally fits) _

/-- **What is heard reads back**: every value reads back from its chunk, those that the hearing
hears among them. -/
theorem readable (stated : El (carrier F) claimG) :
    ((interaction checked F presented).hearing stated).HearsOnly
      (ReadsBack (I := interpretation width checked F presented) 0) :=
  fun _ _ _ message _ => readsBack_of_formats (formats_readsBack F presented 0) message

/-- **Two claims are not written alike.** -/
theorem written : Function.Injective
    (writeValue (interpretation width checked F presented).formats 0 claimG) :=
  writeValue_injective _ 0 (formats_readsBack F presented 0) rfl

end

end QuodSchemes.EqualRatioLine
