module

public import QuodSchemes.OpenedEntry.Generated
public import QuodSchemes.OpenedEntry.Installation
public import QuodLibrary.HashTree.Asked
public import QuodLibrary.HashTree.Programs
public import Demonstrandum.Bridge.Opening.Names
public import Demonstrandum.Bridge.Opening.Budget

/-!
# An entry opened: the tree of its commitment

The use of the scheme's deployment serves one label, the kind's (`served_label`), and at every other
label a commitment and an occurrence have no value.

The library's tree at the labels that a use serves is taken at this use, at the interpretation of
the scheme's library (`served`): its kind is declared with the tree's shape, its code is the
tree's, its digests are packed and unpacked by the functions of its unit, and the formats of the
types that the units supply read back. Its side, with the side of the labels that no commitment
serves beside it, is the side of every label of code over the table's one hash (`whole`). It gives
the rules of the scheme's commitment (`rules`), whose read is the
interpretation's and which extract a payload at every label (`extracts`); the condition of an
occurrence (`valid`), which the test that the code gives decides at fixed functions whose answers
are the theory's (`tests`), and which every occurrence meets exactly where the check of the rules
passes (`separate`); and the bound of the commitment's game by the loss of the tree's hash
(`bounded`), at the tariff of three hashes at the kind's label (`tariff_entries`).

The honest prover of that side (`honest`, `prover`), with the tree kept as its rows (`keptAs`),
opens the rules, read at the payloads that the use commits (`sent`, `opens`), and at fixed
functions whose answers are the theory's the two programs that the code gives are this prover
(`commits`).

The decision asks one opening, at three hashes (`asksOne`).
-/

namespace QuodSchemes.OpenedEntry.Tree

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp
open QuodLibrary.Commitment
open QuodLibrary (Digest)
open QuodLibrary.Digest (Packs digestType digestIs)
open QuodLibrary.HashTree (Asked TreeInstallation Serves space answersAlong)
open QuodSchemes.OpenedEntry.Protocol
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

variable (I) in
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

/-! ## The tree at the scheme's use -/

/-- The scheme's use. -/
abbrev use : Use := ⟨entries, QuodLibrary.HashTree.code entries.key 0 digest [] entries layout⟩

/-- The units of the scheme's library own every declaration of its vocabulary but the kind, and no
two own one. -/
theorem library_valid : Ownership.valid vocabulary library.declarations = true := by
  decide +kernel

/-- The scheme's library packs and unpacks the digests that the tree says. -/
theorem packs : Packs L digestNames digest :=
  QuodLibrary.HashTree.packs_of_valid library library_valid rfl
    (List.mem_cons_of_mem _ List.mem_cons_self)

/-- **The tree serves the scheme's use**, at the interpretation of the scheme's library. -/
theorem served : Serves L use entries.key 0 digest [] layout where
  declared := by decide +kernel
  shaped := shaped
  coded := rfl
  packs := packs
  readsBack := SuppliedType.formats_readsBack types 0

/-- The scheme's vocabulary holds the vocabulary of the tree's code. -/
theorem holds : vocabulary.holds (space entries.key digest []) = true := by decide +kernel

/-- The tree's hashes are installed. -/
theorem installed : TreeInstallation L entries.key digest :=
  QuodLibrary.HashTree.installed (types := []) holds

/-- The labels that the scheme's use serves. -/
abbrev Mine (label : OracleLabel) : Prop := useAt? uses label = some use

/-- A label that the use does not serve is served by no commitment. -/
theorem unserved (label : { label : OracleLabel // ¬ Mine label }) :
    grounds.serves label.val = false := by
  cases found : useAt? uses label.val with
  | none => exact congrArg Option.isSome found
  | some other =>
    obtain rfl : other = use := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
    exact (label.property found).elim

/-- The primitive of the rules: the hashes of the table, the tree's two hashes at a digest of 32
bytes. -/
abbrev Family := HashService.spec [treeHash]

/-- **The side of the deployment's commitments**: the tree's at the labels that the use serves,
and no commitment at the others, over the hashes of the table. -/
noncomputable def whole : Side L grounds (fun label : OracleLabel => label) Family
    Family.randomOracle (HashService.classes [treeHash]) :=
  Side.cons Mine treeHash [] (served.side uses treeCounted)
    (Side.none (groundsOf_only L uses) unserved)

/-- The rules of the scheme's commitment. -/
noncomputable abbrev rules : Opening.Rules Family (ComOf L grounds) (PayloadOf L)
    (QueryPosition L) (AnswerOf L) (EvidenceOf L grounds) :=
  whole.rules

/-- The rules extract a payload at every label. -/
theorem extracting : whole.Extracts :=
  Side.Extracts.cons Mine treeHash [] (served.side_extracts uses treeCounted)
    (Side.none_extracts (groundsOf_only L uses) unserved)

/-- The extraction of a payload from a commitment and a log. -/
noncomputable def extract (label : OracleLabel) := (extracting label).choose

theorem extracts (label : OracleLabel) : rules.holding label = .extracts (extract label) :=
  (extracting label).choose_spec

/-- The answers of the tree's primitive in answers of the rules' primitive. -/
abbrev treeAnswers (answers : QueryImpl Family Id) :
    QueryImpl (TreeHash (List UInt8) (Digest digest)) Id :=
  ⟨fun asked => answers (.inl asked)⟩

/-- The condition of an occurrence at answers of the hashes: its opening passes the theory's
check. -/
noncomputable abbrev valid (answers : QueryImpl Family Id) : Occurrence L grounds → Prop :=
  whole.valid answers

/-- **The check of the rules passes exactly where every occurrence meets its condition.** -/
theorem separate (answers : QueryImpl Family Id) :
    Opening.Separate rules answers (valid answers) :=
  whole.separate answers

/-- **The test that the code gives decides the condition of an occurrence**, at fixed functions
whose answers are the theory's. -/
theorem tests (setups : SetupsOf L uses)
    {fixed : (operation : Operation L) → Option (El L.carrier operation.reply)}
    (answers : QueryImpl Family Id)
    (same : TreeAnswers L entries.key digest (digestType digest) fixed
      (answersAlong (digestIs L digest) (treeAnswers answers))) :
    Tests L grounds (testOf L setups) fixed (valid answers) :=
  TestsAt.tests (TestsAt.cons Mine treeHash [] answers
    (served.tests treeCounted setups (List.nodup_singleton _) (List.mem_singleton.mpr rfl) holds
      (treeAnswers answers) same)
    (TestsAt.none (groundsOf_only L uses) unserved _))

/-! ## The bound of the commitment's game -/

/-- The tariff of a label: the hashes of one opening, a leaf and two nodes, at the kind's. -/
noncomputable abbrev tariff (label : OracleLabel) : Nat := whole.tariff label

theorem tariff_entries : tariff entriesLabel = 3 :=
  Side.cons_tariff_first Mine treeHash [] _ _ (l := entriesLabel) rfl

/-- **The game of the scheme's commitment is bounded by the loss of the tree's hash**, at the
classes of the table's hashes. -/
theorem bounded (count work : Nat) :
    (rules.game tariff count work Family.randomOracle ∅ (HashService.classes [treeHash])).bounded
      (Hash.loss (Digest digest) treeCounted 3 count work) := by
  intro budget player held
  exact (whole.bounded count work budget player held).trans_eq (add_zero _)

/-! ## The prover -/

/-- The rules read at the payloads that the use commits. -/
noncomputable abbrev sent := sentRules L (groundsOf_only L uses) rules

/-- The types of what a prover keeps of the scheme's commitments. -/
abbrev keeps : OracleLabel → GroundTy := keptOf uses runs

/-- The honest prover of the deployment's commitments: the tree's at the labels that the use
serves. -/
noncomputable def honest : whole.Honest keeps :=
  Side.Honest.cons Mine treeHash [] (served.honest uses rfl treeCounted)
    (Side.Honest.none (groundsOf_only L uses) unserved)

/-- The theory's prover of the tree, at the types of the code. -/
noncomputable abbrev prover : Opening.Prover Family (ComOf L grounds) (SentOf L grounds)
    (QueryPosition L) (EvidenceOf L grounds) :=
  honest.prover

/-- What the prover keeps, in the type of the code. -/
noncomputable abbrev keptAs (label : OracleLabel) (served : grounds.serves label = true) :
    prover.Kept label → KeptOf L keeps label :=
  honest.keptAs label served

/-- **The prover opens the rules of the scheme's commitment.** -/
theorem opens : Opening.Opens sent prover := honest.opens (groundsOf_only L uses)

/-- **The two programs that the code gives are the theory's prover**, at fixed functions whose
answers are the theory's and that give nothing at an operation of the interaction. -/
theorem commits (setups : SetupsOf L uses) (answers : QueryImpl Family Id)
    {fixed : (operation : Operation L) → Option (El L.carrier operation.reply)}
    (same : TreeAnswers L entries.key digest (digestType digest) fixed
      (answersAlong (digestIs L digest) (treeAnswers answers)))
    (quiet : ∀ operation, Core.isInteraction operation.declaration.key = true →
      fixed operation = none) :
    Commits L grounds (programsOf L setups runs) prover keptAs fixed answers :=
  Side.Honest.Runs.commits quiet (Side.Honest.Runs.cons Mine treeHash [] answers
    (Tree.served.runs_honest holds rfl treeCounted setups (List.nodup_singleton _)
      (List.mem_singleton.mpr rfl) (treeAnswers answers) same)
    (Side.Honest.none_runs (groundsOf_only L uses) unserved _ _ _))

/-! ## What the decision asks -/

/-- **The decision asks one opening, at three hashes**, at every claim and view. -/
theorem asksOne (stated view : Val L.carrier) :
    Opening.Fits tariff (decidingOf L (meaning L decision [] [stated, view])).run 1 3 := by
  let price : Performing := fun _ _ => Cost.one (.operation (.ofKind entries.key .query))
  have pays : Charges L (fun _ => 1) price
      (.operation (.ofKind entries.key .query)) (.operation (.ofKind entries.key .query)) :=
    fun _ _ _ => ⟨le_rfl, le_rfl⟩
  have cost : costIn decision price [] (.operation (.ofKind entries.key .query)) = 1 := by
    decide +kernel
  have fits := fits_of_within pays
    (within_meaning (I := L) decision price [] [stated, view])
  rw [cost] at fits
  have priced := reprice L (cost := tariff) fits
  rwa [Nat.one_mul, tariff_entries] at priced

end

end QuodSchemes.OpenedEntry.Tree
