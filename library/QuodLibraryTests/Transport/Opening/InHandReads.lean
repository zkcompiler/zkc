module

public import QuodLibrary.Transport.Opening.Reads
public import QuodLibraryTests.HashTree.Reads
public import QuodLibraryTests.Transport.Opening.Agreement
public import QuodLibraryTests.Transport.Opening.Exact
public import QuodLibraryTests.Transport.Opening.InHand

/-! The verifier in hand at the test library's stage against the line of wire messages, at its tree
and at its payload in the clear.

**The premise of a kind** (`Tree.decides`, `Clear.decides`): at every table of cells the stage's
test code decides the condition that the stage's rules check at the table's primitive. At the tree
the test asks the tree's two hashes, and the fixed functions of the table answer them as the
table's side of the primitive does, by computation at an open table.

**The comparison** (`Tree.inHand_reads`, `Clear.inHand_reads`): `reads_of_inHand` at the stage, with
every premise had from the stage's own facts. Its right side is that of `tree_reads` and
`clear_reads`, which are proved at the wrapper run by `eval`.

**Control** (`Tree.unchecked`): a code whose check passes every occurrence serves the kind of the
stage, at the grounds of the stage (`Tree.passing_grounds`). The test that it gives decides no
condition that the rules check, at the table of the test functions: an occurrence whose root is not
the root recomputed passes it (`Tree.wrong_passes`), and the rules refuse that one
(`Tree.wrong_refused`). So the premise of the comparison that joins the two (`Tests`,
`Opening.Separate`) is of the check of the code, and refuses this one. -/

@[expose] public section

namespace QuodLibraryTests.Commitment.Premises.Tree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.Commitment.Premises.Finite (Submitted LC)
open scoped Classical

/-- The answers of the tree's family that a table of cells gives. -/
abbrev answersOf
    (table : (index : ByteArray ⊕ HashService.Asked services.hashes) → services.Cells.Range index) :
    QueryImpl family Id := ⟨fun q => table (.inr q)⟩

/-- **The tree's test decides what its rules check, at every table**: at the fixed functions of a
table the test decides validity at the table's answers of the tree's family, and the rules are
separate there. -/
theorem decides
    (table : (index : ByteArray ⊕ HashService.Asked services.hashes) → services.Cells.Range index) :
    ∃ (valid : Occurrence J g → Prop) (_ : DecidablePred valid),
      Tests J g test (services.fixedAt table) valid ∧
        Opening.Separate provider ⟨fun q => table (.inr q)⟩ valid := by
  have same : extend (underlying (answersOf table)) = answersOf table := by
    apply QueryImpl.ext
    rintro (q | q)
    · rfl
    · exact nomatch q
  refine ⟨valid (answersOf table), inferInstance, ?_, separate (answersOf table)⟩
  intro a
  have at_f := testsAt (f := underlying (answersOf table)) a
  rw [same] at at_f
  refine Eq.trans ?_ at_f
  obtain ⟨l, c, p, r, e⟩ := a
  obtain rfl := at_served c
  have eq (root : Word) (i : Fin 3) (x : Nat) (w : Siblings) :
      simulateQ (settling J (services.fixedAt table)) (compareAt root i x w) =
        simulateQ (settling J (fixedAt (underlying (answersOf table)))) (compareAt root i x w) := by
    fin_cases i <;> kernel_rfl
  exact eq c p.val r e

/-- **The verifier in hand at the tree accepts at most as often as its proof is accepted on the line
of wire messages**, at every submission and two caches. -/
theorem inHand_reads (given : Submitted) (lc : LC) (cache : services.prim.QueryCache) :
    Pr{let accepted ← (Demonstrandum.accepts <$> services.model.runs (verifierAt Run.uses reader) []
      (encodeAll J.carrier _ given)).run' (services.state lc cache)}[accepted = true] ≤
    Pr{let accepted ← (wireAccepts provider taggedWire written drawing world
      (read given) lc cache)}[accepted = true] := by
  refine @reads_of_inHand _ 1 1 services
    (fun type => inferInstanceAs (SampleableType (CoinOf J type)))
    serviceInstalled ?apart install (jointAt 3) Run.uses _ provider 0 exact canonical said
    serves setups Run.root (hearerAt 3) (decisionAt 3 2) reader []
    verifierTypes claim typedInHand kindAt kinds ?hears ?asks ?carried ?injective ?paid ?projected
    ?decides ?checked ?covered given lc cache
  case apart => decide +kernel
  case decides => exact testOf_of_shares setups (by decide +kernel) shares ▸ decides
  case hears => exact fun stated => hears stated
  case asks => exact fun stated view => decision_only stated view
  case carried => exact fun stated => carried stated
  case paid => exact fun _ => rfl
  case projected => exact fun _ => rfl
  case checked => decide +kernel
  case covered => decide +kernel

end QuodLibraryTests.Commitment.Premises.Tree


namespace QuodLibraryTests.Commitment.Premises.Clear

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.Commitment.Premises.Finite (Submitted LC)
open scoped Classical

/-- **The test of the payload in the clear decides what its rules check, at every table**: the test
asks nothing, and the family of the rules has no query. -/
theorem decides
    (table : (index : ByteArray ⊕ HashService.Asked services.hashes) → services.Cells.Range index) :
    ∃ (valid : Occurrence J g → Prop) (_ : DecidablePred valid),
      Tests J g test (services.fixedAt table) valid ∧
        Opening.Separate provider ⟨fun q => table (.inr q)⟩ valid := by
  have none : (⟨fun q => table (.inr q)⟩ : QueryImpl []ₒ Id) = answers := by
    apply QueryImpl.ext
    intro q
    exact nomatch q
  refine ⟨valid, inferInstance, ?_, none ▸ separate⟩
  intro a
  refine Eq.trans ?_ (tests a)
  obtain ⟨l, c, p, r, e⟩ := a
  obtain rfl := at_served c
  simp only [test, simulateQ_pure]

/-- **The verifier in hand at the payload in the clear accepts at most as often as its proof is
accepted on the line of wire messages**, at every submission and two caches. -/
theorem inHand_reads (given : Submitted) (lc : LC) (cache : services.prim.QueryCache) :
    Pr{let accepted ← (Demonstrandum.accepts <$> services.model.runs (verifierAt Run.clear reader)
      [] (encodeAll J.carrier _ given)).run' (services.state lc cache)}[accepted = true] ≤
    Pr{let accepted ← (wireAccepts provider taggedWire written drawing world
      (read given) lc cache)}[accepted = true] := by
  refine @reads_of_inHand _ 1 1 services
    (fun type => inferInstanceAs (SampleableType (CoinOf J type)))
    serviceInstalled ?apart install (jointAt 3) Run.clear _ provider 0 exact canonical
    said serves setups Run.root (hearerAt 3) (decisionAt 3 2) reader []
    verifierTypes claim Tree.typedInHand kindAt kinds ?hears ?asks ?carried ?injective ?paid
    ?projected ?decides ?checked ?covered given lc cache
  case apart => decide +kernel
  case decides => exact testOf_of_shares setups (by decide +kernel) shares ▸ decides
  case hears => exact fun stated => hears stated
  case asks => exact fun stated view => decision_only stated view
  case carried => exact fun stated => carried stated
  case paid => exact fun _ => rfl
  case projected => exact fun _ => rfl
  case checked => decide +kernel
  case covered => decide +kernel

end QuodLibraryTests.Commitment.Premises.Clear

namespace QuodLibraryTests.Commitment.Premises.Tree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.FixedRun (digestOf)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

/-- A table of cells whose side of the tree's primitive is the test functions. -/
def tableAt :
    (index : ByteArray ⊕ HashService.Asked services.hashes) → services.Cells.Range index
  | .inl _ => fun _ _ => ⟨0, by decide⟩
  | .inr q => worldAt q

/-- An occurrence whose root is not the root recomputed. -/
def wrong : Item :=
  ⟨served, digestOf 0, address 0, (show Nat from 5), (show Siblings from fun _ => digestOf 0)⟩

/-- The occurrence `wrong` is not valid at the test functions: its test gives `false` there. -/
theorem wrong_refused : ¬ valid worldAt wrong := by
  have decided := tests wrong
  have computed : simulateQ (settling J fixed) (test wrong) = pure false := by kernel_rfl
  rw [computed] at decided
  intro holds
  rw [decide_eq_true holds] at decided
  cases decided

/-! ### Control: a code whose check passes every occurrence -/

/-- A use with the check of its code exchanged for one that returns `true` at every occurrence. The
kind and the types of the code are those of the use. -/
def lenient (use : Use) : Use :=
  ⟨use.kind, { use.code with
    check := Resolved.closed ⟨use.code.vocabulary.types, [], [], []⟩ 0
      use.code.check.signature.parameters .bool ⟨[], []⟩
      ((Binders.Code.compute (V := Nat) .bool (.boolean true) .ret).body 5) }⟩

/-- The uses of the stage with the lenient check. -/
def passing : List Use := Run.uses.map lenient

/-- The lenient code serves the kind of the stage. -/
example : passing.all (fun use => use.code.serves (jointAt 3) use.kind) = true := by decide +kernel

/-- The grounds of the lenient uses are those of the stage: the grounds read the kind and the types
of a code, and not its check. -/
theorem passing_grounds : groundsOf passing = g := by
  have found (label : OracleLabel) :
      useAt? passing label = (useAt? Run.uses label).map lenient := by
    unfold useAt? passing
    rw [List.find?_map]
    rfl
  unfold g groundsOf
  simp only [found]
  congr 1 <;> funext label <;> cases useAt? Run.uses label <;> rfl

/-- The setup values of the lenient uses. -/
def setupsPassing : SetupsOf J passing := ((), ())

/-- The occurrence `wrong`, written at the grounds of the lenient uses. -/
def wrongPassing : Occurrence J (groundsOf passing) :=
  ⟨served, digestOf 0, address 0, (show Nat from 5), (show Siblings from fun _ => digestOf 0)⟩

/-- The test that the lenient code gives passes the occurrence. -/
theorem wrong_passes :
    simulateQ (settling J (services.fixedAt tableAt)) (testOf J setupsPassing wrongPassing) =
      pure true := by
  kernel_rfl

/-- The rules of the stage, at grounds equal to the stage's. -/
noncomputable def rulesAt {g' : Grounds} (same : g' = g) :
    Rules family (ComOf J g') (SentOf J g') (QueryPosition J) (AnswerOf J) (EvidenceOf J g') :=
  cast (congrArg (fun x => Rules family (ComOf J x) (SentOf J x) (QueryPosition J) (AnswerOf J)
    (EvidenceOf J x)) same.symm) provider

/-- An occurrence at grounds equal to the stage's, at the stage's. -/
def itemAt {g' : Grounds} (same : g' = g) (item : Occurrence J g') : Item :=
  cast (congrArg (Occurrence J) same) item

/-- The occurrence written at the grounds of the lenient uses is `wrong`. -/
theorem wrongPassing_wrong : itemAt passing_grounds wrongPassing = wrong := by
  have general {g' : Grounds} (same : g' = g) (c : ComOf J g' served) (p) (a)
      (e : EvidenceOf J g' served) :
      itemAt same (⟨served, c, p, a, e⟩ : Occurrence J g') =
        ⟨served, cast (by rw [same]) c, p, a, cast (by rw [same]) e⟩ := by
    subst same
    rfl
  exact (general passing_grounds _ _ _ _).trans (by kernel_rfl)

/-- Where a test passes an occurrence that the rules of the stage refuse, no condition is both what
the test decides and what the rules check. -/
theorem undecided {g' : Grounds} (same : g' = g) (test' : Occurrence J g' → Process J Bool)
    {given : (operation : Operation J) → Option (El J.carrier operation.reply)}
    (item : Occurrence J g') (passes : simulateQ (settling J given) (test' item) = pure true)
    (refused : ¬ valid worldAt (itemAt same item)) :
    ¬ ∃ (valid' : Occurrence J g' → Prop) (_ : DecidablePred valid'),
      Tests J g' test' given valid' ∧ Opening.Separate (rulesAt same) worldAt valid' := by
  subst same
  rintro ⟨valid', decidable, tests', separate'⟩
  have holds : valid' item := by
    have decided := tests' item
    rw [passes] at decided
    by_contra fails
    rw [decide_eq_false fails] at decided
    cases decided
  have checked := (separate' [item]).mpr fun a member => by
    obtain rfl := List.mem_singleton.mp member
    exact holds
  exact refused (((separate worldAt) [item]).mp checked item (List.mem_singleton.mpr rfl))

/-- **Control**: at the code whose check passes every occurrence, no condition is both what the
test that the code gives decides and what the rules of the stage check. The code serves the kind,
and its grounds are the stage's; the comparison of a scheme asks for the condition, and so refuses
the code. -/
theorem unchecked : ¬ ∃ (valid' : Occurrence J (groundsOf passing) → Prop)
    (_ : DecidablePred valid'),
    Tests J (groundsOf passing) (testOf J setupsPassing) (services.fixedAt tableAt) valid' ∧
      Opening.Separate (rulesAt passing_grounds) ⟨fun q => tableAt (.inr q)⟩ valid' :=
  undecided passing_grounds _ wrongPassing wrong_passes (wrongPassing_wrong ▸ wrong_refused)

end QuodLibraryTests.Commitment.Premises.Tree

end
