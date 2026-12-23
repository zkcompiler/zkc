module

public import QuodLibraryTests.HashTree.Reads
public import Demonstrandum.Bridge.Opening.Entry

/-! Routes from the game of soundness of the stage's verifier to the game over wire messages, and
the errors that state the stage's goals. Where every claim has a witness related to it, every player
of the game of soundness has the advantage zero (`universal`), so at a table with the cells and the
classes apart the table's player gives a route to the game over wire messages with no added loss
(`ServiceTable.withWitness`). Every claim of the stage has a related witness (`hasWitness`), which
gives the routes at the tree and at the payload in the clear (`entryTree`, `entryClear`).

The tree's table counts a budget at the cells as the line's charge, at `counted` as the tree's
charge, and at the declarations as nothing (`declarations`, `slotsKey`, `slots_paid`,
`nodes_paid`, `none_declared`); with 256 words (`byte`), the loss of the tree at those counts is
`cost` (`tree_loss`), which is the error `treeError` (`error_tree`), and the error zero is zero
(`error_clear`). The closed routes have the errors `cost` and zero (`idealCost`, `closed_tree`,
`closed_clear`), so at the first goal of each scheme (`treeGoal`, `clearGoal`), the entry with
the closed route substituted is within the goal's error at every budget (`stated_tree`,
`stated_clear`). -/

@[expose] public section

/-! ## The entry premise for a unit claim with a known related witness -/

namespace QuodLibraryTests.Commitment.Premises.ServiceTable

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {v : Vocabulary} {X : Type} [DecidableEq X]
  {Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output Wire : Type}
  [∀ type, SampleableType (Coin type)]


/-- **The game of soundness where every claim has a witness**: where every statement has a witness
related to it by `relation`, the advantage of every player of the game of soundness is zero. -/
theorem universal (m : Model v) (verify relation : Resolved) (naturals : List Nat)
    (claim proof witness : GroundTy)
    (total : ∀ statement, ∃ w,
      inRelation m.interpretation relation naturals claim witness statement w)
    (p : (m.sound verify relation naturals claim proof witness).Player) :
    (m.sound verify relation naturals claim proof witness).advantage p = 0 := by
  simp [Model.sound, Model.search, Game.search, play, total]
  erw [StateT.run'_eq, StateT.run_bind, map_bind]
  refine (prEvent_eq_zero_iff _ _).mpr ?_
  intro val mem
  obtain ⟨_, _, other⟩ := (mem_support_bind_iff _ _ _).mp mem
  erw [StateT.run_map] at other
  simp only [support_map, Set.mem_image] at other
  obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := other
  simp

/-- **The entry where every claim has a witness**: at a table with the cells and the classes apart,
where every statement has a witness related to it, the route from the game of soundness to the
interface's game over wire messages, by the table's player within its counts, with no added loss. -/
noncomputable def withWitness (drawing : Drawing CoinType Coin) (a : ServiceTable v X drawing.Seed)
    (apart : (Demonstrandum.cells :: a.hashes.map (·.counted)).Nodup)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (P : Opening.Rules a.prim Com Payload Position Reply Evidence)
    (wire : Claim → Hearing Wire CoinType Coin
      (Opening.Transcript Com Position Reply Evidence View Output))
    (line : Line Claim Wire X) (valid : Claim → Prop)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List Wire))
    (total : ∀ statement, ∃ w,
      inRelation a.model.interpretation relation naturals claim witness statement w) :
    Route (a.model.sound verify relation naturals claim proof witness)
      [P.overWire drawing a.prim.randomOracle ∅ (HashService.classes a.hashes) valid wire line] :=
  Route.added ⟨a.toPlayer read, a.counts, a.player_within drawing apart verify relation
    naturals claim proof witness P wire line valid read⟩ (fun _ => 0) fun _ p _ =>
      (universal a.model verify relation naturals claim proof witness total p).trans_le
        zero_le

end QuodLibraryTests.Commitment.Premises.ServiceTable

namespace QuodLibraryTests.Commitment.Premises.Finite

open Demonstrandum
open scoped Classical

/-- Every claim of the stage has a witness related to it by `relation`, at no naturals. -/
theorem hasWitness (s : El J.carrier claim) :
    ∃ w, inRelation J relation [] claim witness s w :=
  (related (⟨#[]⟩, s, ⟨#[]⟩, ())).mp trivial

/-- The route from the game of soundness of `verify tree` at the tree's table to `Tree.start`, by
`withWitness`. -/
noncomputable def entryTree :
    Route (Tree.services.model.sound (verify tree) relation [] claim .bytes witness) [Tree.start] :=
  ServiceTable.withWitness drawing Tree.services Tree.serviceApart (verify tree) relation []
    claim .bytes witness Tree.provider Tree.taggedWire written ok read hasWitness

/-- The route from the game of soundness of `verify clear` at the table of the payload in the clear
to `Clear.start`, by `withWitness`. -/
noncomputable def entryClear :
    Route (Clear.services.model.sound (verify clear) relation [] claim .bytes witness)
      [Clear.start] :=
  ServiceTable.withWitness drawing Clear.services Clear.serviceApart (verify clear) relation []
    claim .bytes witness Clear.provider Clear.taggedWire written ok read hasWitness

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## The stated tree and clear errors at arbitrary source budgets -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

/-- The class of the declarations of commitments. -/
abbrev declarations := CommitmentPackage.declared
/-- The class of the cells. -/
abbrev slotsKey := Demonstrandum.cells

/-- The tree's table counts a budget at the cells as its charge of the line. -/
theorem slots_paid (b : Budget) : Tree.services.counts b slotsKey = b chargeLine := by
  simp [ServiceTable.counts, slotsKey]; rfl

/-- The tree's table counts a budget at `counted` as its charge of the tree. -/
theorem nodes_paid (b : Budget) : Tree.services.counts b counted = b chargeTree := by
  have different : counted ≠ slotsKey := by decide +kernel
  rw [ServiceTable.counts, ite_eq_right different]
  rfl

/-- The tree's table counts nothing of a budget at `declarations`. -/
theorem none_declared (b : Budget) : Tree.services.counts b declarations = 0 := by
  have different : declarations ≠ slotsKey := by decide +kernel
  rw [ServiceTable.counts, ite_eq_right different]
  rfl

/-- There are 256 words. -/
theorem byte : Fintype.card Word = 256 := by
  simp [Word, QuodLibrary.HashTree.Digest]

/-- The error of the tree at a budget: with `asked` the charge of the tree plus 6 and `noted` three
times the charge of the line plus 2, the product of `asked` and `3 * asked + noted`, over 256. -/
noncomputable def cost (b : Budget) : ENNReal :=
  let asked := b chargeTree + 6
  let noted := b chargeLine * 3 + 2
  ((asked * (3 * asked + noted) : Nat) : ENNReal) / (256 : ENNReal)

/-- The loss of the tree at the extraction counts at 3 of the tree's table's counts of a budget is
`cost`. -/
theorem tree_loss (b : Budget) :
    Tree.loss (CommitmentPackage.extractionCounts 3 (Tree.services.counts b)) = cost b := by
  have ne : counted ≠ declarations := by decide +kernel
  unfold Tree.loss Opening.Hash.loss CommitmentPackage.extractionCounts
  rw [ite_eq_right ne, ite_eq_left rfl, nodes_paid, none_declared, slots_paid, byte]
  simp [cost]

/-- The error `treeError` at a budget and no naturals is `cost`. -/
theorem error_tree (b : Budget) :
    errorAt [] b [] treeError = some (cost b) := by
  simp [treeError, constant, errorAt, ratioTerms, NatExpr.eval?, cost, div_eq_mul_inv]

/-- The constant error zero at a budget is zero. -/
theorem error_clear (b : Budget) :
    errorAt [] b [] (constant 0) = some 0 := by
  simp [constant, errorAt, ratioTerms, NatExpr.eval?]

/-- The error of the ideal game at a budget: the extracting ideal counts at 3 at the cells, plus
one, times the ratio of `drawing` times zero. -/
noncomputable abbrev idealCost (budget : Budget) :=
  ((extractingIdealCounts 3 budget slotsKey + 1 : Nat) : ENNReal) * (drawing.ratio * 0)

/-- The error of `Tree.closed` at the tree's table's counts of a budget is `cost`. -/
theorem closed_tree (b : Budget) :
    Tree.closed.error (Tree.services.counts b) [] = cost b := by
  let paid := Tree.services.counts b
  change [idealCost paid, Tree.loss (CommitmentPackage.extractionCounts 3 paid)].sum = _
  simp [idealCost, paid, tree_loss]

/-- The error of `Clear.closed` at the counts of a budget of the table of the payload in the clear
is zero. -/
theorem closed_clear (b : Budget) :
    Clear.closed.error (Clear.services.counts b) [] = 0 := by
  change [idealCost (Clear.services.counts b), 0].sum = _
  simp [idealCost]

/-- The first goal of `usingTree`. -/
abbrev treeGoal : Fin usingTree.goals.length := ⟨0, by decide⟩
/-- The first goal of `usingClear`. -/
abbrev clearGoal : Fin usingClear.goals.length := ⟨0, by decide⟩

/-- **The tree's goal is within its error**: at every budget, the error of the goal at `treeGoal`
evaluates to a value, and the error of `entryTree` with `Tree.closed` substituted is at most that
value. -/
theorem stated_tree (b : Budget) : ∃ v,
    errorAt usingTree.naturals b [] usingTree.goals[treeGoal].error = some v ∧
      (entryTree.substitute Tree.closed).error b [] ≤ v := by
  refine ⟨cost b, error_tree b, ?_⟩
  change Tree.closed.error (Tree.services.counts b) [] + 0 ≤ _
  rw [add_zero, closed_tree]

/-- **The goal of the payload in the clear is within its error**: at every budget, the error of the
goal at `clearGoal` evaluates to a value, and the error of `entryClear` with `Clear.closed`
substituted is at most that value. -/
theorem stated_clear (b : Budget) : ∃ v,
    errorAt usingClear.naturals b [] usingClear.goals[clearGoal].error = some v ∧
      (entryClear.substitute Clear.closed).error b [] ≤ v := by
  refine ⟨0, error_clear b, ?_⟩
  change Clear.closed.error (Clear.services.counts b) [] + 0 ≤ _
  rw [add_zero, closed_clear]

end QuodLibraryTests.Commitment.Premises.Finite

end
