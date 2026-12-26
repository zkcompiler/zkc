module

public import QuodLibrary.HashTree.Served
public import QuodLibrary.Commitment.Presentation
public import Demonstrandum.Theory.Opening.HashBound
public import Demonstrandum.Theory.Opening.Independent
public import Demonstrandum.Theory.Opening.Uncommitted

/-!
# The rules of the tree at the code's types, at every label

One use of the tree among the uses, and no other use: the labels that the use serves go to the
theory's tree, and every other label to the rules with no commitment, over the empty primitive
(`across`). The rules at the code's types are those of this presentation (`rules`). They extract a
payload at every label (`extracts`), their check passes exactly where every occurrence meets its
condition (`separate`), and the test that the code gives decides that condition (`tests`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open scoped Classical

variable {v : Vocabulary} {I : Interpretation v} {uses : List Use} {use : Use} {key : Key}
  {profile width : Nat} {types : List TypeDecl} {layout : HashTree.Layout}

/-- The labels that the use does not serve. -/
abbrev Unserved (uses : List Use) (use : Use) : Type :=
  { label : OracleLabel // ¬ useAt? uses label = some use }

/-- The use is the only one that serves a label. -/
def Alone (uses : List Use) (use : Use) : Prop :=
  ∀ label other, useAt? uses label = some other → other = use

/-- A list of one use has the use alone. -/
theorem alone_single (use : Use) : Alone [use] use := by
  intro label other found
  exact (List.mem_singleton.mp (List.mem_of_find?_eq_some found))

/-- Where the use is alone, a label that it does not serve has no commitment. -/
theorem Alone.noCom (alone : Alone uses use) (label : Unserved uses use) :
    ComOf I (groundsOf uses) label.val → False := by
  intro com
  have served := groundsOf_only I uses label.val com
  obtain ⟨other, found⟩ := Option.isSome_iff_exists.mp served
  exact label.property (found.trans (congrArg some (alone _ _ found)))

/-- Where the use is alone, a label that it does not serve has no evidence. -/
theorem Alone.noEvidence (alone : Alone uses use) (label : Unserved uses use) :
    EvidenceOf I (groundsOf uses) label.val → False := by
  intro proof
  cases found : useAt? uses label.val with
  | some other => exact label.property (found.trans (congrArg some (alone _ _ found)))
  | none =>
    unfold EvidenceOf groundsOf at proof
    dsimp only at proof
    rw [found] at proof
    exact nomatch proof

namespace Serves

variable (serves : Serves I use key profile width types layout) (alone : Alone uses use)

/-- The primitive of the rules: the tree's two hashes beside the empty one. -/
abbrev Family (width : Nat) := TreeHash (List UInt8) (Digest width) + []ₒ

/-- The rules at the labels that the use does not serve, over the empty primitive. -/
abbrev missing (I : Interpretation v) (uses : List Use) (use : Use) :=
  unserved []ₒ (L := Unserved uses use) (Y := fun label => PayloadOf I label.val)
    (N := fun label => QueryPosition I label.val) (R := fun label => AnswerOf I label.val)
    fun label => I.read label.val

variable (uses) in
/-- The rules of the theory's tree beside those at the labels that the use does not serve. -/
noncomputable abbrev target := (serves.hash uses).rules.separate (missing I uses use)

include alone in
/-- **The rules of the tree at the types of the code**, at every label. -/
noncomputable def across : Presentation (C := ComOf I (groundsOf uses))
    (E := EvidenceOf I (groundsOf uses)) (serves.target uses) I.read :=
  Presentation.bySide (fun label => useAt? uses label = some use) (serves.presented uses)
    (unservedPresentation []ₒ (fun label : Unserved uses use => I.read label.val)
      alone.noCom alone.noEvidence)

/-- The rules of the commitment at the code's types. -/
noncomputable abbrev rules := (serves.across alone).rules

/-- The rules read a payload as the interpretation does. -/
theorem rules_read : (serves.rules alone).read = I.read := rfl

/-- The rules extract a payload at every label. -/
theorem extracting (label : OracleLabel) :
    ∃ extract, (serves.rules alone).holding label = .extracts extract := by
  have every (other : Served uses use ⊕ Unserved uses use) :
      ∃ extract, (serves.target uses).holding other = .extracts extract := by
    cases other <;> exact ⟨_, rfl⟩
  obtain ⟨extract, equal⟩ := every ((serves.across alone).label label)
  dsimp only [rules, Presentation.rules]
  rw [equal]
  exact ⟨_, rfl⟩

/-- The extraction of a payload from a commitment and a log. -/
noncomputable def extract (label : OracleLabel) := (serves.extracting alone label).choose

theorem extracts (label : OracleLabel) :
    (serves.rules alone).holding label = .extracts (serves.extract alone label) :=
  (serves.extracting alone label).choose_spec

/-! ## The condition of an occurrence -/

/-- The answers of the tree's primitive in answers of the rules' primitive. -/
def treeAnswers (answers : QueryImpl (Family width) Id) :
    QueryImpl (TreeHash (List UInt8) (Digest width)) Id :=
  ⟨fun asked => answers (.inl asked)⟩

/-- The condition of an occurrence at answers of the hashes: its opening passes the theory's
check. -/
noncomputable def valid (answers : QueryImpl (Family width) Id)
    (occurrence : Occurrence I (groundsOf uses)) : Prop :=
  sideTest (fun asserted => (simulateQ (treeAnswers answers)
    ((serves.hash uses).test asserted).run).run = some ⟨⟩) (fun _ => True)
      ((serves.across alone).item occurrence)

/-- **The check of the rules passes exactly where every occurrence meets its condition.** -/
theorem separate (answers : QueryImpl (Family width) Id) :
    Opening.Separate (serves.rules alone) answers (serves.valid alone answers) := by
  apply (serves.across alone).separate answers
  apply Opening.Separate.sum
  · intro items
    simp only [Opening.Rules.extend, simulateQ_liftComp_restrict]
    exact (serves.hash uses).separate (treeAnswers answers) items
  · intro items
    exact iff_of_true rfl fun _ _ => trivial

/-- An occurrence at a served label meets its condition exactly where the theory's path
recomputes the commitment. -/
theorem valid_iff (answers : QueryImpl (Family width) Id) (label : Served uses use)
    (com : ComOf I (groundsOf uses) label.val) (place : QueryPosition I label.val)
    (answer : AnswerOf I label.val) (proof : EvidenceOf I (groundsOf uses) label.val) :
    serves.valid alone answers ⟨label.val, com, place, answer, proof⟩ ↔
      (simulateQ (treeAnswers answers)
        (pathRoot ((serves.encoding uses).put label ((serves.presented uses).reply label answer))
          ((serves.presented uses).evidence label proof)
          ((serves.presented uses).position label place).val)).run =
        (serves.presented uses).com label com := by
  have side : serves.valid alone answers ⟨label.val, com, place, answer, proof⟩ ↔
      (simulateQ (treeAnswers answers) ((serves.hash uses).test
        ⟨label, (serves.presented uses).com label com,
          (serves.presented uses).position label place,
          (serves.presented uses).reply label answer,
          (serves.presented uses).evidence label proof⟩).run).run = some ⟨⟩ := by
    simp only [valid, across, Presentation.item, Presentation.bySide]
    rw [Presentation.sidePoint_first (fun label => useAt? uses label = some use)
      (serves.presented uses) _ label.property]
    rfl
  rw [side]
  change (simulateQ (treeAnswers answers) (checkOpening
    (OpeningFormat.self (List UInt8) (Digest width)) (depthAt layout label.val)
    ((serves.presented uses).com label com)
    ⟨((serves.presented uses).position label place).val,
      (serves.encoding uses).put label ((serves.presented uses).reply label answer),
      (serves.presented uses).evidence label proof⟩).run).run = some ⟨⟩ ↔ _
  have small : ((serves.presented uses).position label place).val <
      2 ^ depthAt layout label.val :=
    ((serves.presented uses).position label place).isLt.trans_le (serves.fits label)
  have long : ((serves.presented uses).evidence label proof).length = depthAt layout label.val :=
    List.length_reverse.trans List.length_ofFn
  simp only [checkOpening, OpeningFormat.self, small, long, and_self, ↓reduceIte,
    OptionT.run_bind, Option.elimM, OptionT.run_lift, bind_assoc, pure_bind, Option.elim_some,
    simulateQ_bind, Id.run_bind]
  split
  · rename_i same
    exact iff_of_true rfl same
  · rename_i other
    exact iff_of_false (by simp) other

/-- **The test that the code gives decides the condition of an occurrence**, at fixed functions
whose answers are the theory's and that give nothing at an operation of the interaction. -/
theorem tests (setups : SetupsOf I uses) (apart : (uses.map (·.kind.key)).Nodup)
    {setup : Val I.carrier} (inside : (use, setup) ∈ withSetups I setups)
    (holds : v.holds (space key width types) = true)
    (scope : ∀ label : Served uses use, Scoped layout label.val.naturals)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl (Family width) Id)
    (same : TreeAnswers I key width (digestType width) fixed
      (answersAlong (digestIs I width) (treeAnswers answers)))
    (quiet : ∀ operation, Core.isInteraction operation.declaration.key = true →
      fixed operation = none) :
    Tests I (groundsOf uses) (testOf I setups) fixed (serves.valid alone answers) := by
  rintro ⟨label, com, place, answer, proof⟩
  by_cases served : useAt? uses label = some use
  · refine (serves.test_settled (label := ⟨label, served⟩) setups apart inside holds
      (scope ⟨label, served⟩) same quiet com place answer proof).trans (congrArg pure ?_)
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact (serves.valid_iff alone answers ⟨label, served⟩ com place answer proof).symm
  · exact (alone.noCom ⟨label, served⟩ com).elim

/-! ## The bound of the commitment's game -/

/-- The tariff of a label: the hashes of one opening at a label that the use serves, a leaf and a
node for each level, and none at another label. -/
noncomputable def tariff (label : OracleLabel) : Nat :=
  Sum.elim (serves.hash uses).tariff (fun _ => 0) ((serves.across alone).label label)

/-- The tariff of a served label is one more than the depth of its tree. -/
theorem tariff_served (label : Served uses use) :
    serves.tariff alone label.val = depthAt layout label.val + 1 := by
  simp only [tariff, across, Presentation.bySide]
  rw [Presentation.sidePoint_first (fun label => useAt? uses label = some use)
    (serves.presented uses) _ label.property]
  rfl

/-- The empty primitive has no answer to draw. -/
@[instance_reducible]
def emptyDraws (index : PEmpty.{1}) : SampleableType (([]ₒ : OracleSpec PEmpty.{1}).Range index) :=
  nomatch index

attribute [local instance] emptyDraws

/-- **The game of the commitment is bounded by the loss of the tree's hash**, at the classes that
count every query of the hash by one key. -/
theorem bounded (counted : Key) (count work : Nat) :
    ((serves.rules alone).game (serves.tariff alone) count work (Family width).randomOracle ∅
      (twoClasses (Hashed.classes (Asked width) counted) [])).bounded
      (Hash.loss (Digest width) counted 3 count work) := by
  refine (serves.across alone).game (Sum.elim (serves.hash uses).tariff fun _ => 0) count work
    (Family width).randomOracle ∅ _ _ ?_
  have both := ((serves.hash uses).rules.independent (missing I uses use)
    (serves.hash uses).tariff (fun _ => 0) count work (Hashed.classes (Asked width) counted)
    []).bounded
    ((serves.hash uses).bounded
      (Opening.Tree.sound (Digest width) (serves.encoding uses) (serves.shape I uses)) counted
      count work)
    ((missing I uses use).game_bounded_of_isEmpty _ _ _ _ _ _)
  intro budget player held
  exact (both budget player held).trans_eq (add_zero _)

end Serves

end QuodLibrary.HashTree
