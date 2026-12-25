module

public import QuodSchemes.OpenedEntry.Committed.Generated
public import QuodLibrary.Commitment.Presentation
public import QuodLibrary.HashTree.Law
public import Demonstrandum.Bridge.Opening.Names
public import Demonstrandum.Theory.Opening.HashOpenings
public import Demonstrandum.Theory.Opening.HashBound
public import Demonstrandum.Theory.Opening.Acceptance
public import Demonstrandum.Theory.Opening.Independent
public import Demonstrandum.Bridge.Opening.Budget
import Quod.Bytes.Natural.Laws

/-!
# An entry opened: the rules of its commitment

The use of the scheme's deployment serves one label, the kind's (`served_label`), and at every other
label a commitment and an occurrence have no value. The theory's hash of a tree over four naturals,
at depth two and digests of one byte (`hash`), beside rules with no commitment at the labels that
nothing serves (`target`), is presented at the types of the code (`across`). It gives the rules of
the scheme's commitment (`rules`): their read is the interpretation's (`rules_read`), and they
extract a payload at every label (`extracts`).

The test of an occurrence is the unit's check of a path (`test`), and it is what the code of the use
runs (`shares`). At fixed functions whose answers are the theory's, it decides the condition of the
occurrence (`tests`), and the check of the rules passes exactly where every occurrence meets its
condition (`separate`).

The game of the commitment, at the tariff of three hashes at the kind's label, is bounded by the
loss of the theory's hash (`bounded`), at the classes that count every query of the tree's hash by
one key.
-/

namespace QuodSchemes.OpenedEntry.Committed.Tree

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp
open QuodLibrary.Commitment
open QuodLibrary.HashTree (Digest digestType Asked TreeInstallation Scoped checkPath)
open QuodSchemes.OpenedEntry.Committed.Protocol QuodSchemes.OpenedEntry.Committed.Generated
open scoped Classical

@[expose] public section

variable (I : Interpretation vocabulary)

/-! ## The label served -/

/-- The ground types of the scheme's commitments. -/
abbrev grounds : Grounds := groundsOf uses

/-- The use serves no label but the kind's. -/
theorem served_label {label : OracleLabel} (serves : grounds.serves label = true) :
    label = entriesLabel := by
  obtain ⟨kind, naturals, types⟩ := label
  simp only [grounds, uses, groundsOf, useAt?, List.find?_isSome, List.mem_singleton,
    exists_eq_left, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, beq_iff_eq] at serves
  obtain ⟨⟨rfl, rfl⟩, count⟩ := serves
  obtain rfl := List.length_eq_zero_iff.mp (show naturals.length = 0 from count)
  rfl

/-- At a label that the use does not serve, a commitment and the evidence have the empty type. -/
theorem unserved_types {label : OracleLabel} (unserved : grounds.serves label = false) :
    grounds.com label = .variant [] ∧ grounds.evidence label = .variant [] := by
  simp only [grounds, groundsOf, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
    at unserved ⊢
  simp only [unserved, and_self]

variable {I}

/-- A label with a commitment is the kind's. -/
theorem com_label {label : OracleLabel} (com : ComOf I grounds label) : label = entriesLabel :=
  served_label (groundsOf_only I uses label com)

/-- A label with evidence is the kind's. -/
theorem evidence_label {label : OracleLabel} (proof : EvidenceOf I grounds label) :
    label = entriesLabel := by
  cases serves : grounds.serves label with
  | true => exact served_label serves
  | false =>
    unfold EvidenceOf at proof
    rw [(unserved_types serves).2] at proof
    exact nomatch proof

/-- A label with a position is the kind's. -/
theorem position_label (label : OracleLabel) (place : QueryPosition I label) :
    label = entriesLabel := by
  have admitted := place.property
  rcases label with ⟨kind, naturals, types⟩
  by_cases same : entries.key = kind
  · subst kind
    change admits vocabulary (entries.operation .query) naturals types = true at admitted
    have readable := readable_of_admits (kind := entries) admitted
    obtain rfl := List.length_eq_zero_iff.mp (show naturals.length = 0 from readable.count)
    obtain rfl := List.length_eq_zero_iff.mp (show types.length = 0 from readable.length)
    rfl
  · exfalso
    simp [OracleLabel.admitted, Vocabulary.kind?, vocabulary, same] at admitted

/-! ## The rules -/

/-- The primitive of the tree: the hash of a leaf at bytes and of a node at two digests. -/
abbrev Prim := TreeHash (List UInt8) (Digest 1)

/-- The primitive of the list of the scheme's hashes: the tree's beside the empty one. -/
abbrev Family := Prim + []ₒ

/-- The layout of the vector: four entries at depth two. -/
def shape : Opening.Tree.Layout Unit := ⟨fun _ => length, fun _ => 2, fun _ => by decide⟩

variable (I)

/-- A natural as the bytes of a leaf, written in its format at the profile 0; bytes that read as no
natural are read as zero. -/
def encoding : Opening.Encoding (fun _ : Unit => Nat) (List UInt8) where
  put _ value := writeValue I.formats 0 .nat value
  get _ bytes := ((readValue I.formats 0 .nat bytes).map Prod.fst : Option Nat).getD 0
  roundtrip _ value := by
    have read := Quod.Datum.Bytes.readNatural_writeNatural value []
    rw [List.append_nil] at read
    change ((Quod.Datum.Bytes.readNatural (Quod.Datum.Bytes.writeNatural value)).map
      Prod.fst).getD 0 = value
    rw [read]
    rfl

/-- The theory's hash of the tree of the vector. -/
noncomputable abbrev hash := Opening.Tree.hash (Digest 1) (encoding I) shape

/-- The rules at the labels that nothing serves, over the empty primitive. -/
abbrev missing := unserved []ₒ (L := OracleLabel) (Y := PayloadOf I) (N := QueryPosition I)
  (R := AnswerOf I) I.read

/-- The rules of the tree beside those at the labels that nothing serves. -/
noncomputable abbrev target := (hash I).rules.separate (missing I)

/-- The label of the rules at a label of the code. -/
def tag (label : OracleLabel) : Unit ⊕ OracleLabel :=
  if label = entriesLabel then .inl () else .inr label

/-- The commitment of the rules at a label. -/
abbrev Root := Sum.elim (fun _ : Unit => Digest 1) (fun _ : OracleLabel => Empty)
/-- The payload of the rules at a label. -/
abbrev Payload := Sum.elim (fun _ : Unit => Fin length → Nat) (PayloadOf I)
/-- The position of the rules at a label. -/
abbrev Position := Sum.elim shape.Index (QueryPosition I)
/-- The reply of the rules at a label. -/
abbrev Reply := Sum.elim (fun _ : Unit => Nat) (AnswerOf I)
/-- The evidence of the rules at a label. -/
abbrev Siblings := Sum.elim (fun _ : Unit => List (Digest 1)) (fun _ : OracleLabel => Empty)

/-- A commitment of the code as one of the rules: the root itself. -/
def root (label : OracleLabel) (com : ComOf I grounds label) : Root (tag label) := by
  obtain rfl := com_label com
  exact com

/-- A position of the code as one of the rules: the place in the vector. -/
def position (label : OracleLabel) (place : QueryPosition I label) :
    Position I (tag label) := by
  obtain rfl := position_label label place
  exact place.val

/-- The answers of the code and the replies of the rules at a label. -/
def reply (label : OracleLabel) : AnswerOf I label ≃ Reply I (tag label) := by
  by_cases same : label = entriesLabel
  · subst label
    exact Equiv.refl _
  · rw [tag, ite_eq_right same]
    exact Equiv.refl _

/-- The siblings of an occurrence, from the root down. -/
def siblings (proof : EvidenceOf I grounds entriesLabel) : List (Digest 1) :=
  (List.ofFn (show Fin 2 → Digest 1 from proof)).reverse

/-- The evidence of the code as that of the rules: the siblings, turned round. -/
def evidence (label : OracleLabel) (proof : EvidenceOf I grounds label) :
    Siblings (tag label) := by
  obtain rfl := evidence_label proof
  exact siblings I proof

/-- A payload of the rules as one of the code. -/
def back (label : OracleLabel) : Payload I (tag label) → PayloadOf I label := by
  by_cases same : label = entriesLabel
  · subst label
    exact id
  · rw [tag, ite_eq_right same]
    exact id

/-- Two commitments, each with its label, have two images. -/
theorem apart : Function.Injective fun entry : (label : OracleLabel) × ComOf I grounds label =>
    (⟨tag entry.1, root I entry.1 entry.2⟩ : (label : Unit ⊕ OracleLabel) × Root label) := by
  rintro ⟨first, left⟩ ⟨second, right⟩ same
  obtain rfl := com_label left
  obtain rfl := com_label right
  exact congrArg (Sigma.mk entriesLabel)
    (show left = right from eq_of_heq (Sigma.mk.inj_iff.mp same).2)

/-- **The rules of the tree at the types of the code.** -/
noncomputable def across : Presentation (C := ComOf I grounds) (E := EvidenceOf I grounds)
    (target I) I.read where
  label := tag
  com := root I
  position := position I
  reply label := reply I label
  evidence := evidence I
  back := back I
  apart := apart I
  replies label := (reply I label).injective
  reads label payload place := by
    obtain rfl := position_label label place
    rfl

/-- The rules of the scheme's commitment. -/
noncomputable abbrev rules := (across I).rules

/-- The rules read a payload as the interpretation does. -/
theorem rules_read : (rules I).read = I.read := rfl

/-- The rules extract a payload at every label. -/
theorem extracting (label : OracleLabel) :
    ∃ extract, (rules I).holding label = .extracts extract := by
  have every (other : Unit ⊕ OracleLabel) :
      ∃ extract, (target I).holding other = .extracts extract := by
    cases other <;> exact ⟨_, rfl⟩
  obtain ⟨extract, equal⟩ := every ((across I).label label)
  dsimp only [rules, Presentation.rules]
  rw [equal]
  exact ⟨_, rfl⟩

/-- The extraction of a payload from a root and a log. -/
noncomputable def extract (label : OracleLabel) := (extracting I label).choose

theorem extracts (label : OracleLabel) : (rules I).holding label = .extracts (extract I label) :=
  (extracting I label).choose_spec

/-! ## The test of an occurrence -/

/-- The tree's hashes are installed at every interpretation of the scheme's vocabulary. -/
theorem installed : TreeInstallation I entries.key 1 :=
  QuodLibrary.HashTree.installed (types := []) (by decide +kernel)

/-- **The test of an occurrence**: the unit's check of the path from the entry answered, at the
siblings, to the root. -/
def test : Occurrence I grounds → Process I Bool := by
  rintro ⟨label, com, place, answer, proof⟩
  obtain rfl := com_label com
  exact checkPath (installed I) 0 com (show Fin length from place.val).val (item := .nat) answer
    (List.ofFn (show Fin 2 → Digest 1 from proof))

/-- The sizes of the layout are in scope at no naturals. -/
theorem layout_scoped : Scoped layout [] := by
  constructor <;> decide +kernel

/-- **The code of the use runs the test**, at any values of the setups. -/
theorem shares (setups : SetupsOf I uses) : ∀ entry ∈ withSetups I setups,
    CheckShare I grounds (test I) entry.1 entry.2 := by
  intro entry member
  obtain rfl := List.mem_singleton.mp member
  rintro ⟨label, com, place, answer, proof⟩ _
  obtain rfl := com_label com
  exact QuodLibrary.HashTree.checkBody layout_scoped shaped (installed I) 0 com
    (show Fin length from place.val).val (show Fin length from place.val).isLt answer proof

/-- The answers of the tree's primitive in answers of the list of the scheme's hashes. -/
def treeAnswers (answers : QueryImpl Family Id) : QueryImpl Prim Id :=
  ⟨fun asked => answers (.inl asked)⟩

/-- The condition of an occurrence at answers of the hashes: its opening passes the theory's
check. -/
noncomputable def valid (answers : QueryImpl Family Id) (occurrence : Occurrence I grounds) :
    Prop :=
  sideTest (fun asserted => (simulateQ (treeAnswers answers) ((hash I).test asserted).run).run =
    some ⟨⟩) (fun _ => True) ((across I).item occurrence)

/-- **The check of the rules passes exactly where every occurrence meets its condition.** -/
theorem separate (answers : QueryImpl Family Id) :
    Opening.Separate (rules I) answers (valid I answers) := by
  apply (across I).separate answers
  apply Opening.Separate.sum
  · intro items
    simp only [Opening.Rules.extend, simulateQ_liftComp_restrict]
    exact (hash I).separate (treeAnswers answers) items
  · intro items
    exact iff_of_true rfl fun _ _ => trivial

/-- An occurrence of the kind meets its condition exactly where the theory's path recomputes the
root. -/
theorem valid_iff (answers : QueryImpl Family Id) (com : ComOf I grounds entriesLabel)
    (place : QueryPosition I entriesLabel) (answer : AnswerOf I entriesLabel)
    (proof : EvidenceOf I grounds entriesLabel) :
    valid I answers ⟨entriesLabel, com, place, answer, proof⟩ ↔
      (simulateQ (treeAnswers answers) (pathRoot (writeValue I.formats 0 .nat answer)
        (siblings I proof) (show Fin length from place.val).val)).run = com := by
  change (simulateQ (treeAnswers answers) (checkOpening (OpeningFormat.self (List UInt8) (Digest 1))
    2 com ⟨(show Fin length from place.val).val, writeValue I.formats 0 .nat answer,
      siblings I proof⟩).run).run = some ⟨⟩ ↔ _
  have small : (show Fin length from place.val).val < 2 ^ 2 := (show Fin length from place.val).isLt
  have long : (siblings I proof).length = 2 :=
    List.length_reverse.trans List.length_ofFn
  simp only [checkOpening, OpeningFormat.self, small, long, and_self, ↓reduceIte,
    OptionT.run_bind, Option.elimM, OptionT.run_lift, bind_assoc, pure_bind, Option.elim_some,
    simulateQ_bind, Id.run_bind]
  split
  · rename_i same
    exact iff_of_true rfl same
  · rename_i other
    exact iff_of_false (by simp) other

/-- **The test decides the condition of an occurrence**, at fixed functions whose answers are the
theory's and that give nothing at an operation of the interaction. -/
theorem tests {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl Family Id)
    (same : TreeAnswers I entries.key 1 (digestType 1) fixed (treeAnswers answers))
    (quiet : ∀ operation, Core.isInteraction operation.declaration.key = true →
      fixed operation = none) :
    Tests I grounds (test I) fixed (valid I answers) := by
  rintro ⟨label, com, place, answer, proof⟩
  obtain rfl := com_label com
  refine (QuodLibrary.HashTree.checkPath_settled same quiet (installed I) 0 com
    (show Fin length from place.val).val (item := .nat) answer _).trans (congrArg pure ?_)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, valid_iff]
  exact @decide_eq_true_iff _ (El.decEq I.carrier I.equal (digestType 1) _ _)

/-! ## The bound of the commitment's game -/

/-- The tariff of a label: the hashes of one opening, a leaf and two nodes, at the kind's. -/
noncomputable def tariff (label : OracleLabel) : Nat :=
  Sum.elim (hash I).tariff (fun _ => 0) ((across I).label label)

theorem tariff_entries : tariff I entriesLabel = 3 := rfl

/-- The rules at the labels that nothing serves are never broken: there is no commitment to break
them at. -/
theorem missing_bounded {τ : Type} (cost : OracleLabel → Nat) (count work : Nat)
    (world : QueryImpl []ₒ (StateT τ ProbComp)) (start : τ)
    (classes : List (Key × (PEmpty → Bool))) :
    ((missing I).game cost count work world start classes).bounded fun _ => 0 := by
  have unbroken (seen : Seen []ₒ OracleLabel fun _ => Empty)
      (items : List (Opening.Assertion (fun _ : OracleLabel => Empty) (QueryPosition I)
        (AnswerOf I) fun _ => Empty)) : ¬ (missing I).Broken seen items := by
    rintro (⟨_, com, _⟩ | ⟨_, com, _⟩) <;> exact nomatch com
  have refused (state : CommitmentPackage.Trace τ []ₒ OracleLabel fun _ => Empty)
      (items : List (Opening.Assertion (fun _ : OracleLabel => Empty) (QueryPosition I)
        (AnswerOf I) fun _ => Empty)) :
      (missing I).referee cost count work world state items = pure false := by
    unfold Opening.Rules.referee
    split
    · simp [show ∀ items, (missing I).check items = pure .pass from fun _ => rfl, unbroken]
    · rfl
  intro budget player _
  simp only [Opening.Rules.game]
  simp [refused]

/-- The empty primitive has no answer to draw. -/
@[instance_reducible]
def emptyDraws (index : PEmpty.{1}) : SampleableType (([]ₒ : OracleSpec PEmpty.{1}).Range index) :=
  nomatch index

attribute [local instance] emptyDraws

/-- **The game of the scheme's commitment is bounded by the loss of the tree's hash**, at the
classes that count every query of the hash by one key. -/
theorem bounded (counted : Key) (count work : Nat) :
    ((rules I).game (tariff I) count work Family.randomOracle ∅
      (twoClasses (Hashed.classes (Asked 1) counted) [])).bounded
      (Hash.loss (Digest 1) counted 3 count work) := by
  refine (across I).game (Sum.elim (hash I).tariff fun _ => 0) count work Family.randomOracle ∅
    _ _ ?_
  have both := ((hash I).rules.independent (missing I) (hash I).tariff (fun _ => 0) count work
    (Hashed.classes (Asked 1) counted) []).bounded
    ((hash I).bounded (Opening.Tree.sound (Digest 1) (encoding I) shape) counted count work)
    (missing_bounded I _ _ _ _ _ _)
  intro budget player held
  exact (both budget player held).trans_eq (add_zero _)

/-! ## What the decision asks -/

/-- A computation that fits a count of queries at the price of one each fits the count and that many
times the price of the kind's label: every query is at that label. -/
theorem reprice {Result : Type} {cost : OracleLabel → Nat}
    {program : OracleComp (Queries OracleLabel (Name OracleLabel) (QueryPosition I) (AnswerOf I))
      Result} {count work : Nat} (fits : Opening.Fits (fun _ => 1) program count work) :
    Opening.Fits cost program count (count * cost entriesLabel) := by
  induction program using OracleComp.inductionOn generalizing count work with
  | pure _ => trivial
  | query_bind asked next ih =>
    change 0 < count ∧ 1 ≤ work ∧ ∀ answer, Opening.Fits (fun _ => 1) (next answer)
      (count - 1) (work - 1) at fits
    cases count with
    | zero => exact (Nat.lt_irrefl 0 fits.1).elim
    | succ rest =>
      change 0 < rest + 1 ∧ cost asked.1 ≤ (rest + 1) * cost entriesLabel ∧
        ∀ answer, Opening.Fits cost (next answer) rest
          ((rest + 1) * cost entriesLabel - cost asked.1)
      rw [congrArg cost (position_label asked.1 asked.2.2), Nat.succ_mul, Nat.add_sub_cancel]
      exact ⟨by omega, Nat.le_add_left _ _, fun answer => ih answer (fits.2.2 answer)⟩

/-- **The decision asks one opening, at three hashes**, at every claim and view. -/
theorem asksOne (stated view : Val I.carrier) :
    Opening.Fits (tariff I) (decidingOf I (meaning I decision [] [stated, view])).run 1 3 := by
  let price : Performing := fun _ _ => Cost.one (.operation (.ofKind entries.key .query))
  have pays : Charges I (fun _ => 1) price
      (.operation (.ofKind entries.key .query)) (.operation (.ofKind entries.key .query)) :=
    fun _ _ _ => ⟨le_rfl, le_rfl⟩
  have cost : costIn decision price [] (.operation (.ofKind entries.key .query)) = 1 := by
    decide +kernel
  have fits := fits_of_within pays
    (within_meaning (I := I) decision price [] [stated, view])
  rw [cost] at fits
  exact reprice I fits

end

end QuodSchemes.OpenedEntry.Committed.Tree
