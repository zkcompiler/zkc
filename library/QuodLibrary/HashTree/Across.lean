module

public import QuodLibrary.HashTree.Served
public import QuodLibrary.Commitment.Presentation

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

attribute [local instance] decideDigest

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
abbrev Family (I : Interpretation v) (width : Nat) := TreeHash (List UInt8) (D I width) + []ₒ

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
def treeAnswers (answers : QueryImpl (Family I width) Id) :
    QueryImpl (TreeHash (List UInt8) (D I width)) Id :=
  ⟨fun asked => answers (.inl asked)⟩

/-- The condition of an occurrence at answers of the hashes: its opening passes the theory's
check. -/
noncomputable def valid (answers : QueryImpl (Family I width) Id)
    (occurrence : Occurrence I (groundsOf uses)) : Prop :=
  sideTest (fun asserted => (simulateQ (treeAnswers answers)
    ((serves.hash uses).test asserted).run).run = some ⟨⟩) (fun _ => True)
      ((serves.across alone).item occurrence)

/-- **The check of the rules passes exactly where every occurrence meets its condition.** -/
theorem separate (answers : QueryImpl (Family I width) Id) :
    Opening.Separate (serves.rules alone) answers (serves.valid alone answers) := by
  apply (serves.across alone).separate answers
  apply Opening.Separate.sum
  · intro items
    simp only [Opening.Rules.extend, simulateQ_liftComp_restrict]
    exact (serves.hash uses).separate (treeAnswers answers) items
  · intro items
    exact iff_of_true rfl fun _ _ => trivial

end Serves

end QuodLibrary.HashTree
