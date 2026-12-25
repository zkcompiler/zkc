module

public import QuodSchemes.OpenedEntry.Committed.Evidence
public import QuodSchemes.OpenedEntry.Committed.Stage
public import QuodLibrary.Transport.Opening.Reads
public import Demonstrandum.Bridge.Opening.Goal
public import Demonstrandum.Bridge.World.Coins
public import Demonstrandum.Theory.Opening.Transfer
import Demonstrandum.Semantics.Value

/-!
# An entry opened: soundness over the wrappers of commitments

The scheme's goal of soundness follows from `Demonstrandum.Opening.goal_of_deployed` at the table of
the assembly's two services, the line's hash and the tree's hash
(`QuodSchemes.OpenedEntry.Committed.table`). The scheme's verifier there is the verifier in hand
that the reader of commitments gives (`QuodSchemes.OpenedEntry.Committed.Generated.generated`).

Four routes meet. The entry (`entry`) goes from the game of soundness to the game over wire
messages, whose hearing is that of the interaction at names compiled by the commitment's rules, read
from chunks by the place (`wire`), over the line of tagged claims (`line`). Its premise is that the
run of the verifier in hand accepts at most as often as the proof is accepted on that line, at every
two caches (`reads`): the comparison `QuodLibrary.Transport.reads_of_inHand` at the scheme, whose test
of an occurrence decides at every table what the rules check (`decides`). The transfer (`transfer`)
goes to the ideal game and to the game of the commitment, at one value heard and one opening of three
hashes. The evidence at the ideal game is the record of
`QuodSchemes.OpenedEntry.Committed.Evidence` (`idealEvidence`), and the game of the commitment is
bounded by the loss of the tree's hash (`commitment_bounded`).

The error of the deployed route (`deployed_error`) is at most the goal's at every budget (`stated`):
the route counts four more lines than are asked, as the goal does, three hashes more where the goal
counts six, and two roots for each line asked and one more where the goal counts two more. So the
goal holds at the registry of the assembly's deployments (`goalHolds`), and with it its statement at
the scheme's assembly (`sound_holds`).

**Where the bound says something** (`error_range`). The goal's error is below one exactly at a
budget of no query of the tree's hash and at most nine lines, of one query and at most five
lines, or of two queries and at most two lines; at every other budget it is above one. The
scheme's digest is one byte, and the loss of the tree's hash is counted against it. The range is
that of the stated bound and not of what a player attains.
-/

namespace QuodSchemes.OpenedEntry.Committed.Soundness

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp
open QuodLibrary.Commitment
open QuodLibrary.Transport (lineRoot Seed reads_of_inHand)
open QuodLibrary.HashTree (Digest digestType Asked)
open QuodSchemes.OpenedEntry.Committed.Protocol QuodSchemes.OpenedEntry.Committed.Generated
open QuodSchemes.OpenedEntry.Committed.Evidence QuodSchemes.OpenedEntry.Committed.Relation
open QuodSchemes.OpenedEntry.Committed.Tree QuodSchemes.OpenedEntry.Committed.Stage
open scoped Classical

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer decisionCode verifierCode

@[expose] public section

/-- The coins of the model are drawn by the uniform sampler of every coin type. -/
@[instance_reducible]
noncomputable def coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  table.sampling.uniform type

attribute [local instance] coins Tree.emptyDraws

/-! ## The games -/

/-- A tagged claim: the bytes of a tag and a Boolean. -/
abbrev Tagged := List UInt8 × El L.carrier .bool

/-- The interaction at names of the scheme's programs, at tagged claims. -/
noncomputable abbrev names := taggedNames L 0 Generated.hearer decision [] .bool

/-- The rules of the scheme's commitment, over the primitive of the table's hashes. -/
noncomputable abbrev policy : Opening.Rules table.prim (ComOf L grounds) (PayloadOf L)
    (QueryPosition L) (AnswerOf L) (EvidenceOf L grounds) :=
  Tree.rules L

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

/-- The drawing of the slots of the line: three slots of one byte. -/
noncomputable abbrev drawing := slotDrawing L 1 3

/-- The random function of the table's hashes. -/
noncomputable abbrev world := table.prim.randomOracle

/-- The classes of the queries of the table's hashes. -/
noncomputable abbrev classes := HashService.classes table.hashes

/-- The claims with a witness, at any tag. -/
abbrev valid : Tagged → Prop := taggedValid L relationR [] .bool witnessType

/-- The game over wire messages. -/
noncomputable abbrev wireGame := policy.overWire drawing world ∅ classes valid wire line

/-- The ideal game of the interaction at names. -/
noncomputable abbrev idealGame := names.idealGame (ComOf L grounds) policy.read drawing valid

/-- The game of the commitment: one opening, at three hashes. -/
noncomputable abbrev commitmentGame := policy.game (Tree.tariff L) 1 3 world ∅ classes

/-! ## The run of the verifier against the line -/

/-- A table of the assembly's two services: a value at every cell of the line and at every query of
the tree's hash. -/
abbrev Answers := (index : ByteArray ⊕ HashService.Asked table.hashes) → table.Cells.Range index

/-- The answers of the tree's hash that a table gives. -/
noncomputable def side (answers : Answers) : QueryImpl Tree.Family Id :=
  ⟨fun asked => answers (.inr asked)⟩

/-- The fixed functions of a table give nothing at an operation of the interaction. -/
theorem quiet (answers : Answers) (operation : Operation table.model.interpretation)
    (interacts : Core.isInteraction operation.declaration.key = true) :
    table.fixedAt answers operation = none := by
  have outside : ∀ keys : List OperationKey, (∀ key ∈ keys, Core.isInteraction key = false) →
      ¬ within keys operation = true := by
    intro keys all inside
    rw [all _ (List.contains_iff_mem.mp inside)] at interacts
    cases interacts
  unfold ServiceTable.fixedAt
  split
  · rename_i paid
    exact absurd paid (outside _ fun key member =>
      services_apart key (List.mem_append_left _ member))
  · split
    · rename_i hashed
      exact absurd hashed (outside _ fun key member =>
        services_apart key (List.mem_append_right _ member))
    · rfl

/-- The fixed functions of a table answer the tree's hashes as the theory's primitive. -/
theorem agrees (answers : Answers) :
    TreeAnswers L entries.key 1 (digestType 1) (table.fixedAt answers)
      (Tree.treeAnswers (side answers)) where
  type := rfl
  leaf bytes := by
    unfold askAt
    rw [QuodLibrary.HashTree.ofValues_leaf (Tree.installed L)]
    rfl
  node left right := by
    unfold askAt
    rw [QuodLibrary.HashTree.ofValues_node (Tree.installed L)]
    rfl

/-- **At every table, the test of an occurrence decides what the rules check there.** -/
theorem decides (answers : Answers) :
    ∃ (valid : Occurrence L grounds → Prop) (_ : DecidablePred valid),
      Tests L grounds (Tree.test L) (table.fixedAt answers) valid ∧
        Opening.Separate policy (side answers) valid :=
  ⟨Tree.valid L (side answers), Classical.decPred _,
    Tree.tests L (side answers) (agrees answers) (quiet answers), Tree.separate L (side answers)⟩

/-- **The run of the scheme's verifier accepts at most as often as its proof on the line of wire
messages**, at every submission and every two caches. -/
theorem reads (submitted : ElAll table.model.interpretation.carrier [.bytes, .bool, .bytes])
    (lineCache : (ByteArray →ₒ Seed 1 3).QueryCache) (hashCache : table.prim.QueryCache) :
    Pr{let accepted ← ((Demonstrandum.accepts <$> table.model.runs verifierCode []
      (encodeAll table.model.interpretation.carrier _ submitted)).run'
        (table.state lineCache hashCache))}[accepted = true] ≤
    Pr{let accepted ← (wireAccepts policy wire line drawing world
      (taggedRead L .bool submitted) lineCache hashCache)}[accepted = true] := by
  have checked := verifier_checked
  have served := verifier_interface
  unfold Generated.verifierCode at checked served ⊢
  exact @reads_of_inHand _ 1 3 table coins assembly_valid services_apart lineInstalled vocabulary
    vocabulary_holds uses _ policy 0 Stage.exact Stage.canonical said (Tree.test L) serves declared
    setups (Tree.shares L setups) (lineRoot purpose) Generated.hearer decision setupsReader []
    [.bool, transcript, unit] .bool typed kindAt (kinds 0) hears asks carried
    (taggedLine_injective L _ 0 [] .bool written) paid projected decides checked served
    submitted lineCache hashCache

/-! ## The routes -/

/-- The entry of the scheme's verifier into the game over wire messages, with no loss. -/
noncomputable def entry :
    Route (table.model.sound verifierCode relationR [] .bool .bytes witnessType) [wireGame] :=
  ServiceTable.entry drawing table apart assembly_valid verifierCode relationR [] .bool .bytes
    witnessType policy wire line valid (taggedRead L .bool) (fun _ => Iff.rfl) reads

/-- **The transfer of the game over wire messages** to the ideal game and to the game of the
commitment, at one value heard and one opening of three hashes. -/
noncomputable def transfer : Route wireGame [idealGame, commitmentGame] :=
  policy.transfer format names drawing world ∅ classes valid (Tree.extract L) (Tree.tariff L)
    1 1 3 wire line reading (Tree.extracts L) (fun tagged => heardAtMost 0 tagged.2)
    fun tagged view => Tree.asksOne L (encode L.carrier .bool tagged.2) view

/-- The evidence at the ideal game: the record of the scheme. -/
noncomputable def idealEvidence : Route idealGame [] :=
  evidence policy.read 0 (ComOf L grounds) drawing

/-- The loss of the scheme's commitment: that of the tree's hash over digests of one byte, at one
opening of three hashes. -/
noncomputable abbrev loss := Hash.loss (Digest 1) treeCounted 3 1 3

/-- **The game of the commitment is bounded by the loss of the tree's hash.** -/
theorem commitment_bounded : commitmentGame.bounded loss := by
  have same : world = Tree.Family.randomOracle := by
    unfold world
    congr 1
    all_goals first
      | exact Subsingleton.elim _ _
      | (funext asked; cases asked with
        | inl _ => rfl
        | inr none => exact nomatch none)
  have counted : classes = twoClasses (Hashed.classes (Asked 1) treeCounted) [] := rfl
  unfold commitmentGame
  rw [same, counted]
  exact Tree.bounded L treeCounted 1 3

/-! ## The error -/

/-- The ratio of a block of three slots of one byte. -/
theorem blockRatio : slotRatio 1 ^ 3 = 4913 / 4096 := by
  rw [slotRatio_one, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv]
  norm_num

/-- The value of the goal's error at a budget: the guess, one in the size times the bias of the
block at the lines asked and four more; and the bound of the tree's loss, at the queries of the
tree's hash and six more, and the roots noted. -/
noncomputable def errorValue (budget : Budget) : ENNReal :=
  ((budget lineCharge : ENNReal) + 4) * (4913 / 4096 * (1 / (size : ENNReal))) +
    ((budget hashCharge : ENNReal) + 6) *
      (3 * ((budget hashCharge : ENNReal) + 6) + ((budget lineCharge : ENNReal) * 2 + 2)) *
        (256 : ENNReal)⁻¹

/-- The goal's error has its value at every budget. -/
theorem errorAt_goal (budget : Budget) :
    errorAt [] budget [] goal.error = some (errorValue budget) := by
  have positive : size ≠ 0 := by decide
  simp [errorValue, goal, guessError, lossError, hashAsked, rootsNoted, errorAt, ratioTerms,
    NatExpr.eval?, positive]

/-- **The error of the deployed route**: the evidence's error at four lines more than are asked,
at the ratio of a block of slots, and the loss of the tree's hash at three hashes more than are
asked and at two roots for each line asked and one more. -/
theorem deployed_error (budget : Budget) :
    (deployedFrom policy names wire line drawing world ∅ classes valid (Tree.tariff L) 1 3
      entry transfer idealEvidence (Route.ofBounded commitment_bounded)).error budget [] =
      ((budget lineCharge + 4 : Nat) : ENNReal) * (4913 / 4096 * (1 / (size : ENNReal))) +
        (((budget hashCharge + 3) *
          (3 * (budget hashCharge + 3) + (budget lineCharge * 2 + 1)) : Nat) : ENNReal) / 256 := by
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
  have ratio : drawing.ratio = 4913 / 4096 := blockRatio
  have bytes : Fintype.card (Digest 1) = 256 := by simp [Digest]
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
  rfl

/-- The goal's error is at least the error of the deployed route, at every budget. -/
theorem stated (budget : Budget) :
    ∃ value, errorAt [] budget [] goal.error = some value ∧
      (deployedFrom policy names wire line drawing world ∅ classes valid (Tree.tariff L) 1 3
        entry transfer idealEvidence (Route.ofBounded commitment_bounded)).error budget [] ≤
          value := by
  refine ⟨_, errorAt_goal budget, ?_⟩
  rw [deployed_error, errorValue, div_eq_mul_inv _ (256 : ENNReal)]
  push_cast
  gcongr
  all_goals norm_num

/-- The value of the goal's error at a count of lines asked and a count of queries of the tree's
hash. -/
noncomputable def errorOf (lines hashes : Nat) : ENNReal :=
  ((lines : ENNReal) + 4) * (4913 / 4096 * (1 / (size : ENNReal))) +
    ((hashes : ENNReal) + 6) * (3 * ((hashes : ENNReal) + 6) + ((lines : ENNReal) * 2 + 2)) *
      (256 : ENNReal)⁻¹

theorem errorOf_mono {lines more hashes further : Nat} (line : lines ≤ more)
    (hash : hashes ≤ further) : errorOf lines hashes ≤ errorOf more further := by
  unfold errorOf
  gcongr

/-- The value of the goal's error on both sides of one, at the last budgets below it and the
first above. -/
theorem errorOf_edges :
    errorOf 9 0 < 1 ∧ errorOf 5 1 < 1 ∧ errorOf 2 2 < 1 ∧
      1 < errorOf 10 0 ∧ 1 < errorOf 6 1 ∧ 1 < errorOf 3 2 ∧ 1 < errorOf 0 3 := by
  unfold errorOf size
  repeat' constructor
  all_goals
    refine (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

/-- **The range of the error of soundness**: the goal's error has a value below one exactly at
a budget of no query of the tree's hash and at most nine lines, of one query and at most five
lines, or of two queries and at most two lines. At every other budget it is above one, so at
three queries of the tree's hash the goal bounds nothing: the loss of the tree's hash is counted
against a digest of one byte. The range is that of the stated bound and not of what a player
attains. -/
theorem error_range (budget : Budget) :
    (∃ value, errorAt [] budget [] goal.error = some value ∧ value < 1) ↔
      (budget hashCharge = 0 ∧ budget lineCharge ≤ 9) ∨
        (budget hashCharge = 1 ∧ budget lineCharge ≤ 5) ∨
        (budget hashCharge = 2 ∧ budget lineCharge ≤ 2) := by
  obtain ⟨nine, five, two, ten, six, three, hashed⟩ := errorOf_edges
  rw [errorAt_goal, show errorValue budget = errorOf (budget lineCharge) (budget hashCharge)
    from rfl]
  constructor
  · rintro ⟨value, same, below⟩
    cases same
    by_contra outside
    refine absurd below (not_lt.mpr (le_of_lt ?_))
    by_cases large : 3 ≤ budget hashCharge
    · exact hashed.trans_le (errorOf_mono (Nat.zero_le _) large)
    · have cases : budget hashCharge = 0 ∨ budget hashCharge = 1 ∨ budget hashCharge = 2 := by
        omega
      rcases cases with none | one | both
      · rw [none] at outside ⊢
        exact ten.trans_le (errorOf_mono (by omega) le_rfl)
      · rw [one] at outside ⊢
        exact six.trans_le (errorOf_mono (by omega) le_rfl)
      · rw [both] at outside ⊢
        exact three.trans_le (errorOf_mono (by omega) le_rfl)
  · rintro (⟨none, lines⟩ | ⟨one, lines⟩ | ⟨both, lines⟩)
    · exact ⟨_, rfl, none ▸ (errorOf_mono lines le_rfl).trans_lt nine⟩
    · exact ⟨_, rfl, one ▸ (errorOf_mono lines le_rfl).trans_lt five⟩
    · exact ⟨_, rfl, both ▸ (errorOf_mono lines le_rfl).trans_lt two⟩

/-! ## The goal -/

/-- **The goal of soundness of the opened entry** at the registry of the assembly's deployments: a
player that makes a false claim accepted asks the lines and the tree's hash, and wins with at most
the guess of a uniform natural below the size at the lines asked and four more, and the bound of the
tree's loss. -/
theorem goalHolds : GoalStatement assembly.deployments model scheme ⟨0, by decide⟩ :=
  goal_of_deployed policy table.model scheme ⟨0, by decide⟩ rfl rfl rfl (programs found).verifier
    names wire line drawing world ∅ classes valid (Tree.tariff L) 1 3 entry transfer
    idealEvidence (Route.ofBounded commitment_bounded) stated

/-- **The statement of the goal of soundness of the opened entry** at the scheme's assembly. -/
theorem sound_holds : statement request ⟨0, by decide⟩ :=
  (statement_iff request _).mpr ⟨rfl, covered, goalHolds⟩

end

end QuodSchemes.OpenedEntry.Committed.Soundness
