module

public import QuodSchemes.EqualRatioLine.Hearing
public import QuodSchemes.EqualRatioLine.Installation
public import QuodLibrary.Transport.Complete
import Demonstrandum.Bridge.World.Coins
import Demonstrandum.Theory.Speaking.Bound
import Mathlib.Tactic.Ring

/-!
# The completeness of equal ratio over the line

The prover's program draws a nonce of its own. The line's theorem of completeness
(`QuodLibrary.Transport.complete_of_line`) reads such a program with its samples taken from a tape
and asks its bound at every tape. At a tape the program is a speaker with no own operation: its
nonce `r` is the tape's first field element, it says the commitment `(r * g, r * h)`, awaits a coin
`c` of the field and says the response `r + c * x` (`meaning_at`, `speaking_at`). Against the
hearing of a claim `(g, h, x * g, x * h)` it fails with no chance, whatever the nonce
(`speaker_passes`): the response passes both checks, `(r + c * x) * g = r * g + c * (x * g)` and
the same at `h`.

The scheme is deployed over the line with its prover (`lineProved`), whose interface has the
sample beside the saying of a value and the hearing of a coin. So the goal of completeness holds
with no error at every width of the slot whose bytes reduce to the number of elements of a
presented field (`completeHolds`, `complete_holds`).

SKELETON: real.
-/

namespace QuodSchemes.EqualRatioLine

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodLibrary.Arithmetic (Presented carrier field)
open QuodLibrary.Hash (claimTy)

@[expose] public section

/-! ## The prover at a tape -/

section

variable {width : Nat} (checked : (vocabulary width).check = .ok ())
  (F : Type) [Field F] [DecidableEq F] (presented : Presented F)

/-- The nonce that a tape gives the prover: its first field element. -/
def nonceAt (tape : Tape (interpretation width checked F presented)) : F :=
  tape 0 (fieldCoin (width := width))

/-- **The prover's program at a tape**, at the witness `x`: with the nonce `r` of the tape, it says
the commitment `(r * g, r * h)`, hears a coin `c`, says the response `r + c * x`, and gives the
transcript. It draws nothing. -/
theorem meaning_at (g h u v x : F) (tape : Tape (interpretation width checked F presented)) :
    resolved (interpretation width checked F presented) tape
        (meaning (interpretation width checked F presented) linkedSpeaker [0, 1]
          [ofClaim g h u v, ofField x]) =
      perform (saidCommit checked F presented (nonceAt checked F presented tape * g)
        (nonceAt checked F presented tape * h)) >>= fun _ =>
      perform (heardCoin checked F presented) >>= fun coin : F =>
      perform (saidResponse checked F presented
        (nonceAt checked F presented tape + coin * x)) >>= fun _ =>
        pure (.tuple [ofTranscript (nonceAt checked F presented tape * g)
          (nonceAt checked F presented tape * h) coin
          (nonceAt checked F presented tape + coin * x), .tuple [], .tuple [.tuple []]]) := by
  have sends : ∀ {key : OperationKey}, key = Core.send.key →
      [key] ⊆ [Core.send.key, Core.getCoin.key] := by
    rintro _ rfl
    decide
  have hears : [Core.getCoin.key] ⊆ [Core.send.key, Core.getCoin.key] := by decide
  rw [meaning_speaker]
  exact (resolved_sample (drawnNonce checked F presented) rfl rfl _ tape).trans
    (resolved_of_only (keys := [Core.send.key, Core.getCoin.key]) (by decide)
      (Effects.Only.bind ((only_perform _).mono (sends rfl)) fun _ =>
        Effects.Only.bind ((only_perform _).mono hears) fun _ =>
          Effects.Only.bind ((only_perform _).mono (sends rfl)) fun _ => .done) _)

/-- **The prover's program at a tape, read at the wire**: the commitment said, a coin of the field
awaited, and the response said. It has no own operation. -/
theorem speaking_at (g h u v x : F) (tape : Tape (interpretation width checked F presented)) :
    simulateQ (classify (interpretation width checked F presented))
        (resolved (interpretation width checked F presented) tape
          (meaning (interpretation width checked F presented) linkedSpeaker [0, 1]
            [ofClaim g h u v, ofField x])) =
      Speaking.say (ofCommit (nonceAt checked F presented tape * g)
        (nonceAt checked F presented tape * h)) >>= fun _ =>
      Speaking.await fieldCoin >>= fun coin : F =>
      Speaking.say (ofField (nonceAt checked F presented tape + coin * x)) >>= fun _ =>
        pure (.tuple [ofTranscript (nonceAt checked F presented tape * g)
          (nonceAt checked F presented tape * h) coin
          (nonceAt checked F presented tape + coin * x), .tuple [], .tuple [.tuple []]]) := by
  rw [meaning_at]
  rfl

variable [∀ type, SampleableType (CoinOf (interpretation width checked F presented) type)]

/-- **The prover's program passes the hearing and the decision at every tape**, with no error, at
the claims of its witness: whatever its nonce and whatever the coin, its response passes both
checks. -/
theorem speaker_passes
    (answer : QueryImpl (signature (interpretation width checked F presented))
      (OptionT ProbComp)) (g h x : F) (tape : Tape (interpretation width checked F presented)) :
    FailsAtMost answer uniformly
      ((interaction checked F presented).hearing (claimAt g h (x * g) (x * h)))
      (simulateQ (classify (interpretation width checked F presented))
        (resolved (interpretation width checked F presented) tape
          (meaning (interpretation width checked F presented) linkedSpeaker [0, 1]
            [ofClaim g h (x * g) (x * h), ofField x])))
      (fun transcript _ => (interaction checked F presented).accepts
        (claimAt g h (x * g) (x * h)) transcript ()) 0 := by
  rw [speaking_at, hearing_eq]
  refine FailsAtMost.say ?_
  rw [readCommit_ofCommit]
  refine FailsAtMost.coin fun coin : F => ?_
  refine FailsAtMost.say ?_
  rw [readField_ofField]
  refine FailsAtMost.pure ?_
  rw [accepted_iff]
  exact ⟨by ring, by ring⟩

end

/-! ## The goal -/

section

variable {width : Nat} (decided : Decided width) (F : Type) [Field F] [DecidableEq F]
  (presented : Presented F) [SampleableType F]

/-- **Equal ratio deployed over the line with its prover**: its speaking group's program, of the
claim and the witness, says values, hears a coin and samples, and the calling convention of the
prover is the games'. -/
theorem lineProved (a : OracleTable (vocabulary width) ByteArray (Seed width 1))
    (installed : LineTable a)
    (read : a.assembly.deployments.reader? (deployment width) = some (lineReader width 1))
    (size : Nat) :
    LineProved a (scheme width size) purpose 0 stage linkedHearer linkedDecision linkedSpeaker
      claimTy field (claimTy.eval [] [] []) (field.eval [] [] []) :=
  ⟨lineDeployed a installed read size, scheme_speaker width size, rfl, proverInputs size read,
    by decide +kernel⟩

/-- **The goal of completeness of equal ratio over the line**, with no error, at every width of
the slot whose bytes reduce to the number of elements of the presented field: the honest run of
the generated prover and verifier accepts a claim of its witness, whatever nonce the prover
draws. -/
theorem completeHolds (fits : reduces width presented.ranked.size = true)
    [samplers : ∀ type,
      SampleableType (CoinOf (interpretation width decided.checked F presented) type)] :
    GoalStatement (assembly width decided.checked F presented).deployments
      (model width decided.checked F presented) (scheme width presented.ranked.size)
      ⟨1, Nat.one_lt_two⟩ := by
  let : ∀ type, SampleableType
      (CoinOf (table decided F presented).model.interpretation type) := samplers
  refine complete_of_line (table decided F presented) (scheme width presented.ranked.size)
    ⟨1, Nat.one_lt_two⟩ rfl rfl rfl
    (lineProved _ (table_installed decided F presented) (read decided F presented) _)
    (fun stated known related tape => ?_)
    (readable decided.checked F presented) (slot_permits decided.checked F presented fits)
    (fun budget => ⟨_, errorAt_complete budget⟩)
  have known : ∃ x : F, x = known := ⟨_, rfl⟩
  obtain ⟨x, rfl⟩ := known
  have related : relates (interpretation width decided.checked F presented) linkedRelation []
      [encode (carrier F) claimG stated, ofField x] := related
  obtain ⟨g, h, rfl⟩ := (relates_claimAt decided.checked F presented stated x).mp related
  exact speaker_passes decided.checked F presented _ g h x tape

/-- **The statement of the goal of completeness of equal ratio over the line**, at the scheme's
assembly. -/
theorem complete_holds (fits : reduces width presented.ranked.size = true) :
    statement width decided.checked F presented (request width) ⟨1, Nat.one_lt_two⟩ := by
  refine (statement_iff decided F presented fits _ _).mpr ⟨rfl, ?_⟩
  let : ∀ type, SampleableType
      (CoinOf (interpretation width decided.checked F presented) type) :=
    (sampling width decided.checked F presented).uniform
  exact completeHolds decided F presented fits

end

end

end QuodSchemes.EqualRatioLine
