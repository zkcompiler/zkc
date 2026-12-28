module

public import QuodSchemes.OpenedEntry.Evidence
public import QuodSchemes.OpenedEntry.Stage
public import QuodLibrary.Transport.Opening.Reads
public import Demonstrandum.Bridge.Opening.Goal
public import Demonstrandum.Theory.Opening.Transfer
import Demonstrandum.Semantics.Value
import QuodSchemes.OpenedEntry.Instance

/-!
# An entry opened: soundness over the line

The scheme's goal of soundness follows from `Demonstrandum.Opening.goal_of_deployed` at the table of
the assembly's two services, the line's hash and the tree's hash
(`QuodSchemes.OpenedEntry.table`). The scheme's verifier there is the verifier in hand that the
deployment makes (`QuodSchemes.OpenedEntry.programs`).

Four routes meet. The entry (`entry`) goes from the game of soundness to the game over wire
messages, whose hearing is that of the interaction at names compiled by the commitment's rules, read
from chunks by the place (`wire`), over the line of tagged claims (`line`). Its premise is that the
run of the verifier in hand accepts at most as often as the proof is accepted on that line, at every
two caches (`reads`): the comparison `QuodLibrary.Transport.reads_of_inHand` at the scheme, whose
test of an occurrence decides at every table what the rules check
(`QuodSchemes.OpenedEntry.Stage.decides`). The transfer (`transfer`) goes to the ideal
game and to the game of the commitment, at one value heard and one opening of three hashes. The
evidence at the ideal game is the record of `QuodSchemes.OpenedEntry.Evidence`
(`idealEvidence`), and the game of the commitment is bounded by the loss of the tree's hash
(`commitment_bounded`).

The error of the deployed route (`deployed_error`) is at most the goal's at every budget (`stated`):
the route counts four more lines than are asked, as the goal does, three hashes more where the goal
counts six, and two roots for each line asked and one more where the goal counts two more. So the
goal holds at the scheme's deployment (`goalHolds`), and with it its statement at the scheme's
assembly (`sound_holds`).

**Where the bound says something** (`error_real`). At a budget of at most 2 ^ 64 lines and at most
2 ^ 64 queries of the tree's hash the goal's error is at most 2 ^ -60. The bound is written as a
formula in the bytes of a slot, the bytes of a digest and the size of the natural drawn
(`errorWith`). At a digest of one byte it is above one at three queries of the tree's hash, and at a
natural drawn below 256 it is above one at 2 ^ 64 lines (`errorWith_small`). At the scheme's numbers
it is above one at 2 ^ 129 lines (`errorOf_ends`): the bound ends near as many lines as the size.
The number is that of the stated bound and not of what a player attains.
-/

namespace QuodSchemes.OpenedEntry.Soundness

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp
open QuodLibrary.Commitment
open QuodLibrary.Transport (lineRoot Seed reads_of_inHand)
open QuodLibrary (Digest)
open QuodLibrary.HashTree (Asked)
open QuodSchemes.OpenedEntry.Protocol
open QuodSchemes.OpenedEntry.Evidence QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Tree QuodSchemes.OpenedEntry.Stage
open scoped Classical

/- The verifier in hand is opened where it is read; the elaborator does not compute it. -/
attribute [local irreducible] verifierCode

@[expose] public section

attribute [local instance] coins

/-! ## The games -/

/-- A tagged claim: the bytes of a tag and a Boolean. -/
abbrev Tagged := List UInt8 × El L.carrier .bool

/-- The interaction at names of the scheme's programs, at tagged claims. -/
noncomputable abbrev names := taggedNames L 0 hearer decision [] .bool

/-- The format of an occurrence: its bytes at the profile 0. -/
noncomputable abbrev format := occurrenceFormat L 0 grounds Stage.exact

/-- The hearing of the interaction compiled by the rules of the commitment. -/
noncomputable abbrev body := (policy.compile format names).hearing

/-- The hearing of chunks at a tagged claim: the compiled hearing, a root read where the hearer
hears one and every other chunk as it is. -/
noncomputable def wire (tagged : Tagged) :=
  Hearing.through (stageReader L 0 grounds (kindAt tagged.2)) [] (body tagged)

/-- The chunks read the compiled hearing by the place, one to one. -/
noncomputable def reading : PositionalReading wire body :=
  positional L 0 grounds Stage.canonical (fun tagged => kindAt tagged.2) body

/-- The line of tagged claims and chunks at the root of the verifier in hand. -/
noncomputable def line : Line Tagged (List UInt8) ByteArray :=
  Line.ofInjective (taggedLine L (lineRoot purpose) 0 [] .bool)
    (taggedLine_injective L _ 0 [] .bool Stage.written)

/-- The drawing of the slots of the line: three slots of 32 bytes. -/
noncomputable abbrev drawing := slotDrawing L slot 3

/-- The random function of the table's hashes. -/
noncomputable abbrev world := table.prim.randomOracle

/-- The classes of the queries of the table's hashes. -/
noncomputable abbrev classes := HashService.classes table.hashes

/-- The claims with a witness, at any tag. -/
abbrev valid : Tagged → Prop := taggedValid L Zero.linked [] .bool witnessType

/-- The game over wire messages. -/
noncomputable abbrev wireGame := policy.overWire drawing world ∅ classes valid wire line

/-- The ideal game of the interaction at names. -/
noncomputable abbrev idealGame := names.idealGame (ComOf L grounds) policy.read drawing valid

/-- The game of the commitment: one opening, at three hashes. -/
noncomputable abbrev commitmentGame := policy.game Tree.tariff 1 3 world ∅ classes

/-! ## The run of the verifier against the line -/

/-- **The run of the scheme's verifier accepts at most as often as its proof on the line of wire
messages**, at every submission and every two caches. -/
theorem reads (submitted : ElAll table.model.interpretation.carrier [.bytes, .bool, .bytes])
    (lineCache : (ByteArray →ₒ Seed slot 3).QueryCache) (hashCache : table.prim.QueryCache) :
    Pr{let accepted ← ((Demonstrandum.accepts <$> table.model.runs verifierCode []
      (encodeAll table.model.interpretation.carrier _ submitted)).run'
        (table.state lineCache hashCache))}[accepted = true] ≤
    Pr{let accepted ← (wireAccepts policy wire line drawing world
      (taggedRead L .bool submitted) lineCache hashCache)}[accepted = true] := by
  have checked := verifier_checked
  have served := verifier_interface
  unfold verifierCode at checked served ⊢
  exact @reads_of_inHand _ slot 3 table coins assembly_valid services_apart lineInstalled vocabulary
    uses _ policy 0 Stage.exact Stage.canonical said serves
    setups (lineRoot purpose) hearer decision setupsReader []
    [.bool, transcript, unit] .bool typed kindAt (kinds 0) hears asks carried
    (taggedLine_injective L _ 0 [] .bool written) paid projected
    decides checked served
    submitted lineCache hashCache

/-! ## The routes -/

/-- The entry of the scheme's verifier into the game over wire messages, with no loss. -/
noncomputable def entry :
    Route (table.model.sound verifierCode Zero.linked [] .bool .bytes witnessType) [wireGame] :=
  ServiceTable.entry drawing table apart assembly_valid verifierCode Zero.linked [] .bool .bytes
    witnessType policy wire line valid (taggedRead L .bool) (fun _ => Iff.rfl) reads

/-- **The transfer of the game over wire messages** to the ideal game and to the game of the
commitment, at one value heard and one opening of three hashes. -/
noncomputable def transfer : Route wireGame [idealGame, commitmentGame] :=
  policy.transfer format names drawing world ∅ classes valid Tree.extract Tree.tariff
    1 1 3 wire line reading Tree.extracts (fun tagged => heardAtMost 0 tagged.2)
    fun tagged view => Tree.asksOne (encode L.carrier .bool tagged.2) view

/-- The evidence at the ideal game: the record of the scheme. -/
noncomputable def idealEvidence : Route idealGame [] :=
  evidence policy.read 0 (ComOf L grounds) drawing

/-- The loss of the scheme's commitment: that of the tree's hash over digests of 32 bytes, at one
opening of three hashes. -/
noncomputable abbrev loss := Hash.loss (Digest digest) treeCounted 3 1 3

/-- **The game of the commitment is bounded by the loss of the tree's hash.** -/
theorem commitment_bounded : commitmentGame.bounded loss :=
  Tree.bounded 1 3

/-! ## The error -/

/-- **The bound of soundness as a formula** in the bytes of a slot, the bytes of a digest, the size
of the natural drawn, the lines asked and the queries of the tree's hash: the guess, one in the size
times the bias of a block of three slots, at the lines asked and four more; and the bound of the
tree's loss, at the queries of the tree's hash and six more, and the roots noted. -/
noncomputable def errorWith (slot digest size lines hashes : Nat) : ENNReal :=
  ((lines : ENNReal) + 4) * (slotRatio slot ^ 3 * (1 / (size : ENNReal))) +
    ((hashes : ENNReal) + 6) * (3 * ((hashes : ENNReal) + 6) + ((lines : ENNReal) * 2 + 2)) *
      (((256 ^ digest : ℕ) : ENNReal))⁻¹

/-- The value of the goal's error at a count of lines asked and a count of queries of the tree's
hash: the formula at the scheme's widths and size. -/
noncomputable def errorOf (lines hashes : Nat) : ENNReal := errorWith slot digest size lines hashes

/-- The value of the goal's error at a budget. -/
noncomputable def errorValue (budget : Budget) : ENNReal :=
  errorOf (budget lineCharge) (budget hashCharge)

/-- The ratio of a block of three slots of the scheme's bytes, as the text writes it. -/
theorem blockRatio :
    slotRatio slot ^ 3 = (((2 ^ 128 + 1) ^ 3 : ℕ) : ENNReal) / ((2 ^ 384 : ℕ) : ENNReal) := by
  rw [slotRatio, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ← Nat.cast_pow,
    ← Nat.cast_pow, show (16 : ℕ) ^ slot = 2 ^ 128 from by decide +kernel, ← pow_mul]

/-- The digests of the scheme's bytes, as the text counts them. -/
theorem digests : (256 : ℕ) ^ digest = 2 ^ 256 := by decide +kernel

/-- The size of the natural drawn, as the text writes it. -/
theorem sizeValue : ((size : ℕ) : ENNReal) = 2 ^ 128 := by
  rw [size]
  norm_num

set_option exponentiation.threshold 400 in
/-- The goal's error has its value at every budget. -/
theorem errorAt_goal (budget : Budget) :
    errorAt [] budget [] goal.error = some (errorValue budget) := by
  rw [errorValue, errorOf, errorWith, blockRatio, digests, sizeValue]
  simp [-Nat.reducePow, goal, Entry.goals, lineCharge, hashCharge, errorAt, ratioTerms,
    NatExpr.eval?]

/-- **The error of the deployed route**: the evidence's error at four lines more than are asked,
at the ratio of a block of slots, and the loss of the tree's hash at three hashes more than are
asked and at two roots for each line asked and one more. -/
theorem deployed_error (budget : Budget) :
    (deployedFrom policy names wire line drawing world ∅ classes valid Tree.tariff 1 3
      entry transfer idealEvidence (Route.ofBounded commitment_bounded)).error budget [] =
      ((budget lineCharge + 4 : Nat) : ENNReal) * (slotRatio slot ^ 3 * (1 / (size : ENNReal))) +
        (((budget hashCharge + 3) *
          (3 * (budget hashCharge + 3) + (budget lineCharge * 2 + 1)) : Nat) : ENNReal) /
            ((256 ^ digest : ℕ) : ENNReal) := by
  have paidLines : table.counts budget cells = budget lineCharge := by
    simp only [ServiceTable.counts, ↓reduceIte]
    rfl
  have paidHashes : table.counts budget treeCounted = budget hashCharge := by
    rw [ServiceTable.counts, ite_eq_right (by decide +kernel : treeCounted ≠ cells)]
    rfl
  have undeclared : table.counts budget CommitmentPackage.declared = 0 := by
    rw [ServiceTable.counts,
      ite_eq_right (by decide +kernel : CommitmentPackage.declared ≠ cells)]
    rfl
  have ratio : drawing.ratio = slotRatio slot ^ 3 := rfl
  have bytes : Fintype.card (Digest digest) = 256 ^ digest := by simp [QuodLibrary.Digest]
  have asked : CommitmentPackage.extractionCounts 2 (table.counts budget) treeCounted =
      budget hashCharge := by
    rw [CommitmentPackage.extractionCounts,
      ite_eq_right (by decide +kernel : treeCounted ≠ CommitmentPackage.declared), paidHashes]
    rfl
  have noted : CommitmentPackage.extractionCounts 2 (table.counts budget)
      CommitmentPackage.declared = budget lineCharge * 2 := by
    simp [CommitmentPackage.extractionCounts, undeclared, paidLines]
  have lines : extractingIdealCounts 2 (table.counts budget) cells = budget lineCharge + 3 := by
    simp [extractingIdealCounts, paidLines]
  change [((extractingIdealCounts 2 (table.counts budget) cells + 1 : Nat) : ENNReal) *
      (drawing.ratio * (1 / (size : ENNReal))),
    loss (CommitmentPackage.extractionCounts 2 (table.counts budget))].sum + 0 = _
  simp only [List.sum_cons, List.sum_nil, add_zero, loss, Hash.loss, lines, ratio, asked, noted,
    bytes, Nat.add_assoc, Nat.reduceAdd]

/-- The goal's error is at least the error of the deployed route, at every budget. -/
theorem stated (budget : Budget) :
    ∃ value, errorAt [] budget [] goal.error = some value ∧
      (deployedFrom policy names wire line drawing world ∅ classes valid Tree.tariff 1 3
        entry transfer idealEvidence (Route.ofBounded commitment_bounded)).error budget [] ≤
          value := by
  refine ⟨_, errorAt_goal budget, ?_⟩
  rw [deployed_error, errorValue, errorOf, errorWith,
    div_eq_mul_inv _ ((256 ^ digest : ℕ) : ENNReal)]
  push_cast
  gcongr
  all_goals norm_num

theorem errorWith_mono (slot digest size : Nat) {lines more hashes further : Nat}
    (line : lines ≤ more) (hash : hashes ≤ further) :
    errorWith slot digest size lines hashes ≤ errorWith slot digest size more further := by
  unfold errorWith
  gcongr

set_option exponentiation.threshold 400 in
/-- **The bound at real counts.** At 2 ^ 64 lines asked and 2 ^ 64 queries of the tree's hash the
goal's error is at most 2 ^ -60. -/
theorem errorOf_real : errorOf (2 ^ 64) (2 ^ 64) ≤ ((2 : ENNReal) ^ 60)⁻¹ := by
  rw [errorOf, errorWith, blockRatio, digests, sizeValue]
  refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

/-- **The goal's error at real budgets**: at most 2 ^ 64 lines and 2 ^ 64 queries of the tree's
hash, the error has a value, and it is at most 2 ^ -60. -/
theorem error_real (budget : Budget) (lines : budget lineCharge ≤ 2 ^ 64)
    (hashes : budget hashCharge ≤ 2 ^ 64) :
    ∃ value, errorAt [] budget [] goal.error = some value ∧ value ≤ ((2 : ENNReal) ^ 60)⁻¹ :=
  ⟨_, errorAt_goal budget, (errorWith_mono slot digest size lines hashes).trans errorOf_real⟩

/-- The formula bounds nothing at a digest of one byte, at three queries of the tree's hash, and
nothing at a natural drawn below 256, at 2 ^ 64 lines, the other numbers being the scheme's: the
bound at real counts is of the digest's bytes and of the size. The bytes of a slot enter by the bias
of a block alone. -/
theorem errorWith_small :
    1 < errorWith slot 1 size 0 3 ∧ 1 < errorWith slot digest 256 (2 ^ 64) 0 := by
  constructor
  · rw [errorWith]
    calc (1 : ENNReal)
        < ((3 : ℕ) + 6) * (3 * ((3 : ℕ) + 6) + (((0 : ℕ) : ENNReal) * 2 + 2)) *
            (((256 ^ 1 : ℕ) : ENNReal))⁻¹ := by
          refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
          norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
      _ ≤ _ := le_add_self
  · rw [errorWith]
    have biased : (1 : ENNReal) ≤ slotRatio slot ^ 3 := one_le_pow₀ (one_le_slotRatio slot)
    calc (1 : ENNReal)
        < (((2 ^ 64 : ℕ) : ENNReal) + 4) * (1 * (1 / ((256 : ℕ) : ENNReal))) := by
          refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
          norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
      _ ≤ (((2 ^ 64 : ℕ) : ENNReal) + 4) *
            (slotRatio slot ^ 3 * (1 / ((256 : ℕ) : ENNReal))) := by
          gcongr
      _ ≤ _ := le_self_add

set_option exponentiation.threshold 400 in
/-- **Where the bound ends in lines**: at the scheme's numbers, 2 ^ 129 lines and no query of the
tree's hash, the formula is above one. -/
theorem errorOf_ends : 1 < errorOf (2 ^ 129) 0 := by
  rw [errorOf, errorWith, blockRatio, digests, sizeValue]
  refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

/-! ## The goal -/

/-- **The goal of soundness of the opened entry** at the deployment over the line with the tree: a
player that makes a false claim accepted asks the lines and the tree's hash, and wins with at most
the guess of a uniform natural below the size at the lines asked and four more, and the bound of the
tree's loss. -/
theorem goalHolds : GoalStatement overLine model scheme ⟨0, by decide⟩ :=
  goal_of_deployed policy table.model scheme ⟨0, by decide⟩ rfl rfl rfl programs.verifier
    names wire line drawing world ∅ classes valid Tree.tariff 1 3 entry transfer
    idealEvidence (Route.ofBounded commitment_bounded) stated

/-- **The statement of the goal of soundness of the opened entry** at the scheme's assembly. -/
theorem sound_holds : statement request ⟨0, by decide⟩ :=
  (statement_iff request _).mpr ⟨rfl, covered, goalHolds⟩

end

end QuodSchemes.OpenedEntry.Soundness
