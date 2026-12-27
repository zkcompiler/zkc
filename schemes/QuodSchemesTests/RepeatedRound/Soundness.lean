module

import QuodSchemes.RepeatedRound.Soundness
import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.World.Coins
import Demonstrandum.Semantics.Signature
import VCVio.OracleComp.Constructions.SampleableType.Measure
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Checked.Stops
import DemonstrandumTests.Support.KernelRfl

/-! The controls of the repeated round. The statement of its goal of soundness at its assembly,
at every count of rounds and every top value whose size a slot of one byte reduces to, is the
scheme's
(`QuodSchemes.RepeatedRound.Soundness.sound_holds`), and the admission and the coverage there are
its installation's (`QuodSchemes.RepeatedRound.Installation`); here the kernel decides them at
naturals that are numbers, at the size four, a power of two, and the size three, as the
installation's proofs at variables say. At the edges of the rule of reduction, the sizes 16, 32
and 256 are admitted, the first as a size up to sixteen and the others as divisors of 256, and
the sizes 17, 255 and 257 are not; a size of a bare natural does not check
(`QuodSchemesTests.RepeatedRound.Shared`).

The bound is slack by the ratio of a slot alone: at one round, a player that says the value `0`
has the false claim accepted exactly where the coin is `0`, which is one in the size at a
uniform coin, and the stated error at one round and no query is one in the size times seventeen
sixteenths. The ratio is needed at a size that does not divide 256: of the 256 bytes, 86 reduce
to zero below three (`DemonstrandumTests.Semantics.Format`), more than a third and within the
stated error. Where seventeen times the
queries and the rounds are at most eight times the size, the stated error is at most one half,
and such naturals exist at more than one round and a query: at two rounds, one query and the
top value 255 it is `51 / 4096`. At no round the loop
decides the claim as it is: it accepts the true claim and no other. The game of soundness itself
is played in `QuodSchemesTests.RepeatedRound.Player`, where that player attains the bound and a
round at fault breaks it.

The law that code the check of totality admits never stops is used at the scheme's hearer and
decision; its control is checked code with a natural subtraction, which the check refuses and
which stops at zero. The controls of the goal of completeness are in
`QuodSchemesTests.RepeatedRound.Completeness`.
-/

namespace QuodSchemesTests.RepeatedRound.Soundness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol

/-- The interpretation of the scheme's assembly. -/
abbrev L := model.interpretation

/-- The coins are drawn by the uniform sampler of every coin type. -/
instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  sampling.uniform type

-- The statement at every count and every top value whose size a slot reduces to, and the
-- kernel's decision of admission and coverage at two rounds, at the size four and at the size
-- three.
example (count : Nat) {top : Nat} (fits : reduces 1 (challengeSize top) = true) :
    statement request count top ⟨0, Nat.zero_lt_two⟩ :=
  Soundness.sound_holds count fits
example : (scheme 2 3).admitted vocabulary assembly.deployments = true ∧
    model.covers assembly.deployments (scheme 2 3) ⟨0, Nat.zero_lt_two⟩ = true := by
  decide +kernel
example : (scheme 2 2).admitted vocabulary assembly.deployments = true ∧
    model.covers assembly.deployments (scheme 2 2) ⟨0, Nat.zero_lt_two⟩ = true := by
  decide +kernel
-- The registry is read off the library: the statement layer's readers and the line's.
example : assembly.deployments =
    .ofReaders [QuodLibrary.Transport.lineReader 1 1] := rfl

/-! ## The scheme deployed over the line -/

-- The record of the scheme deployed over the line at its table, at every count and top value,
-- gives the generated verifier as the games read it: no setup, the wrapper of the line around
-- the hearer and the decision, and the convention of a Boolean claim, a proof of bytes and a
-- witness below the size.
example (count top : Nat) : (scheme count top).GeneratedVerifier vocabulary assembly.deployments
    (lineEntry purpose 0 1 1 hearer decision 2
      [Repeated.description.signature.claim, Repeated.description.signature.transcript,
        Repeated.description.signature.output] [])
    ⟨.bool, .bytes, .bounded (challengeSize top)⟩ :=
  (lineDeployed table table_installed read count top).verifier
-- A registry gives the two programs with no table: one with the line's reader alone and one value
-- of every primitive type. The control: the statement layer's readers alone give no verifier.
example (count top : Nat) : (scheme count top).GeneratedProver vocabulary
    (.ofReaders [QuodLibrary.Transport.lineReader 1 1] fun _ => some 1) verifierCode proverCode
    ⟨.bool, .bytes, .bounded (challengeSize top)⟩ :=
  programs count top rfl
example : (scheme 2 3).verifier vocabulary .transcriptAndChannel = none := by decide +kernel

-- The control: the record with the hearer in the decision's place is refused, since the hearer
-- asks and a decision of the line asks nothing.
example (deployments : Deployments) (count top : Nat) : ¬ LineDeployed deployments table
    (scheme count top) purpose 0 Repeated.linked hearer hearer .bool
    (.bounded (challengeSize top)) :=
  fun line => absurd line.quiet (by decide +kernel)

/-! ## The edges of the size -/

-- The size 256 divides the number of values of a byte, and is admitted.
example : reduces 1 (challengeSize 255) = true := by decide +kernel
example : (scheme 2 255).admitted vocabulary assembly.deployments = true := by decide +kernel

-- The sizes 16, the largest that need not divide, and 32, a divisor, are admitted.
example : reduces 1 (challengeSize 15) = true ∧ reduces 1 (challengeSize 31) = true := by
  decide +kernel
example : (scheme 2 15).admitted vocabulary assembly.deployments = true ∧
    (scheme 2 31).admitted vocabulary assembly.deployments = true := by decide +kernel

-- The controls: the sizes 17 and 255 neither divide 256 nor are at most sixteen, and the size
-- 257 is more than a byte holds; none reduces from one byte, and the scheme is not admitted
-- there.
example : reduces 1 (challengeSize 16) = false ∧ reduces 1 (challengeSize 254) = false ∧
    reduces 1 (challengeSize 256) = false := by decide +kernel
example : (scheme 2 16).admitted vocabulary assembly.deployments = false ∧
    (scheme 2 254).admitted vocabulary assembly.deployments = false ∧
    (scheme 2 256).admitted vocabulary assembly.deployments = false := by decide +kernel

/-! ## Controls of the record -/

/-- A false claim is made true by a round exactly where the value said is the coin drawn. -/
theorem false_accepted (top : Nat) (said drawn : Fin (challengeSize top)) :
    answeredBy L noAnswers (linkedDecision L Round.linked [top] (.bool false)
      (.tuple [.nat said.val, .nat drawn.val])) = some (.bool (said == drawn)) := by
  rw [round_decides, answeredBy_pure, Bool.false_or]

/-- At the value `0` said, the false claim is made true where the coin is `0`. -/
theorem accepted_iff (top : Nat) (drawn : CoinOf L (challengeCoin top)) :
    answeredBy L noAnswers (linkedDecision L Round.linked [top] (.bool false)
      (.tuple [.nat 0, .nat drawn.val])) = some (.bool true) ↔
        drawn = ⟨0, challengeSize_pos top⟩ := by
  refine (iff_of_eq (congrArg (· = some (Val.bool true))
    (false_accepted top ⟨0, challengeSize_pos top⟩ drawn))).trans ?_
  simp only [Option.some.injEq, Val.bool.injEq]
  exact ⟨fun equal => (beq_iff_eq.mp equal).symm, fun equal => beq_iff_eq.mpr equal.symm⟩

/-- A player that says `0` has the false claim accepted by one round with one in the size: the
error of the round's record is attained, here at the size four. -/
example : Pr{let drawn ← $ᵗ (CoinOf L (challengeCoin 3))}[
      answeredBy L noAnswers (linkedDecision L Round.linked [3] (.bool false)
        (.tuple [.nat 0, .nat drawn.val])) = some (.bool true)] = 1 / 4 := by
  simp only [accepted_iff]
  exact (SampleableType.prEvent_uniformSample_eq_singleton_natCard
    (α := CoinOf L (challengeCoin 3)) _).trans
    (by
      show ((Nat.card (Fin (challengeSize 3)) : Nat) : ENNReal)⁻¹ = 1 / 4
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, challengeSize_eq, one_div]
      rfl)

/-- The transcript of the loop at one round: the round's transcript, the value said and the value
drawn, alone in a tuple in the sequence of the rounds. -/
def oneRound (said drawn : Nat) : Val L.carrier :=
  .tuple [.sequence #[.tuple [.tuple [.nat said, .nat drawn]]]]

-- At one round and the size four, the loop accepts the false claim at the transcript of the value
-- `0` said and the same value drawn, and rejects it where the coin is another.
example : answeredBy L noAnswers (linkedDecision L Repeated.linked [1, 3] (.bool false)
    (oneRound 0 0)) = some (.tuple []) := by
  kernel_rfl
example : answeredBy L noAnswers (linkedDecision L Repeated.linked [1, 3] (.bool false)
    (oneRound 0 2)) = none := by
  kernel_rfl

-- The stated error at one round and no query is one in the size, what the player above wins
-- with at a uniform coin, times the ratio of a slot: at the size four and at the size three.
example : errorAt [1, 3] (fun _ => 0) [] goal.error = some (17 / 16 * (1 / 4)) := by
  simp [goal, Rounds.goals, errorAt, ratioTerms, NatExpr.eval?]
example : errorAt [1, 2] (fun _ => 0) [] goal.error = some (17 / 16 * (1 / 3)) := by
  simp [goal, Rounds.goals, errorAt, ratioTerms, NatExpr.eval?]

/-! ## The range of the error -/

-- At two rounds, one query and the top value 255, seventeen times the queries and the rounds
-- are at most eight times the size, so the stated error is at most one half: it is
-- `51 / 4096`.
example : ∃ bound, errorAt [2, 255] (fun _ => 1) [] goal.error = some bound ∧ bound ≤ 1 / 2 :=
  Soundness.error_half 2 255 (fun _ => 1) (by rw [challengeSize_eq]; decide)
example : errorAt [2, 255] (fun _ => 1) [] goal.error = some (51 / 4096) := by
  simp [goal, Rounds.goals, errorAt, ratioTerms, NatExpr.eval?, div_eq_mul_inv]
  rw [mul_assoc, ← ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc]
  norm_num

/-- At no round, the loop decides the claim as it is: the told check of the claim, which keeps a
true claim alone. -/
theorem none_decides (claim : Val L.carrier) :
    answeredBy L noAnswers
        (linkedDecision L Repeated.linked [0, 3] claim (.tuple [.sequence #[]])) =
      match claim with
      | .bool true => some (.tuple [])
      | _ => none := by
  cases claim with
  | bool held => cases held <;> rfl
  | _ => rfl

example : answeredBy L noAnswers (linkedDecision L Repeated.linked [0, 3] (.bool true)
    (.tuple [.sequence #[]])) = some (.tuple []) := none_decides _

example : answeredBy L noAnswers (linkedDecision L Repeated.linked [0, 3] (.bool false)
    (.tuple [.sequence #[]])) = none := none_decides _

/-! ## Code that cannot stop -/

/-- The law of code that cannot stop, at the scheme's hearer at every count and top value. -/
example (count top : Nat) (stated : Bool) :
    NeverStops (meaning L hearer [count, top] [encode L.carrier .bool stated]) :=
  meaning_neverStops L hearer (by decide +kernel) [count, top] _

/-- The predecessor of a natural: a subtraction, which has no strict value at zero. -/
def predecessor : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [], .nat, ⟨[], []⟩⟩
  body := .mk [.compute .nat (.natural (.sub (.parameter 0) (.literal 1)))] 0

def predecessorR : Resolved := .mk predecessor 0 [] [] [] []

-- The control: the predecessor is checked, the check of totality refuses it, and at zero it
-- stops.
example : predecessorR.checked vocabulary false = true := by decide +kernel
example : predecessorR.stopFree = false := by decide +kernel

theorem predecessor_stops : meaning L predecessorR [0] [] = exit .stop :=
  exit_bind .stop _

example : ¬ NeverStops (meaning L predecessorR [0] []) := by
  rw [predecessor_stops]
  exact fun never => never rfl

end QuodSchemesTests.RepeatedRound.Soundness
