module

public import QuodLibraryTests.HashTree.Matrix
public import QuodLibrary.Commitment.Together

/-! Sides of the labels together, at the matrix of the folding description.

The tree's hash is a service of a table (`treeHash`). The side of the labels that the use of the
matrix's tree serves, before the side of the labels that no commitment serves, is a side of every
label of code over the hashes of that table (`whole`): its rules extract, its loss is the tree's
with nothing added, its condition and its tariff at a label are those of the side of the label,
the test that the code gives decides its condition as the test of a deployment, its honest prover
opens its rules, and the two programs that the code gives are the programs of a deployment. The
two sides beside each other over the sum of two primitives say the same with no table.

Every instance here is one commitment beside none: no two commitments stand together in this
module.

Controls: the labels of code are not all without a commitment, so the side of no commitment is no
side of every label; among the two uses of the folding description the labels that the tree's use
does not serve are not without a commitment, so the tree's side before nothing is no side of
every label there; at a label that the use does not serve the tariff is zero, not the tree's; the
law of the programs of a deployment does not hold at functions that answer the interaction,
though the programs run the prover's side there; programs that exit run no prover's side. -/

namespace QuodLibraryTests.Commitment.Together

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.HashTree
open QuodLibraryTests.Transport.Opening.Folding (J uses runs layer matrix)
open QuodLibraryTests.HashTree.Matrix
open scoped Classical

@[expose] public section

/-- The unit that owns the hashes of the matrix's tree. -/
abbrev owner : UnitName := (HashTree.declarations matrix.key 1).name

/-- The tree's hash of the matrix as a service of a table. -/
noncomputable def treeHash : HashService J where
  Input := Asked 1
  Digest := Digest 1
  name := key% "tree.random"
  charge := key% "tree"
  counted := key% "nodes"
  ports := [leafPort owner matrix.key 1, nodePort owner matrix.key 1]
  port := treePort J install.leafFound install.nodeFound

/-- The primitive of the table's hashes. -/
abbrev Family := HashService.spec [treeHash]

/-- The primitive of no hash. -/
abbrev None := HashService.spec (I := J) []

/-- The labels that the use serves, in the list of this use. -/
abbrev Mine (label : OracleLabel) : Prop := useAt? [use] label = some use

theorem unserved (label : { label : OracleLabel // ¬ Mine label }) :
    (groundsOf [use]).serves label.val = false := by
  cases found : useAt? [use] label.val with
  | none => exact congrArg Option.isSome found
  | some other =>
    obtain rfl : other = use := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
    exact (label.property found).elim

/-- The side of every label of code: the tree's before no commitment. -/
noncomputable def whole : Side J (groundsOf [use]) (fun label : OracleLabel => label) Family
    Family.randomOracle (HashService.classes [treeHash]) :=
  Side.cons Mine treeHash [] (serves.side [use] treeHash.counted)
    (Side.none (groundsOf_only J [use]) unserved)

/-- The answers of the tree's hash among the answers of the table's hashes. -/
abbrev first (answers : QueryImpl Family Id) : QueryImpl Hashes Id :=
  ⟨fun asked => answers (.inl asked)⟩

example : whole.Extracts :=
  Side.Extracts.cons Mine treeHash [] (serves.side_extracts [use] treeHash.counted)
    (Side.none_extracts (groundsOf_only J [use]) unserved)

-- The loss is the tree's, with the loss of no commitment added.
example (count work : Nat) :
    whole.loss count work = Hash.loss (Digest 1) treeHash.counted 3 count work + 0 := rfl

example (count work : Nat) :
    (whole.rules.game whole.tariff count work Family.randomOracle ∅
      (HashService.classes [treeHash])).bounded (whole.loss count work) :=
  whole.bounded count work

-- At a label that the use serves the condition is the tree's side's, at the tree's part of the
-- answers; at any other it is that of no commitment.
example (answers : QueryImpl Family Id) (label : OracleLabel) (mine : Mine label)
    (said : ComOf J (groundsOf [use]) label × QueryPosition J label × AnswerOf J label ×
      EvidenceOf J (groundsOf [use]) label) :
    whole.valid answers ⟨label, said⟩ ↔
      (serves.side [use] treeHash.counted).valid (first answers) ⟨⟨label, mine⟩, said⟩ :=
  Side.beside_valid_first (lab := fun label : OracleLabel => label) Mine answers mine said

example (answers : QueryImpl Family Id) (label : OracleLabel) (apart : ¬ Mine label)
    (said : ComOf J (groundsOf [use]) label × QueryPosition J label × AnswerOf J label ×
      EvidenceOf J (groundsOf [use]) label) :
    whole.valid answers ⟨label, said⟩ ↔ True :=
  Side.beside_valid_second (lab := fun label : OracleLabel => label) Mine answers apart said

-- At a label that the use serves the tariff is the tree's: two hashes at two columns.
example : whole.tariff (at_ 1 1).val = 2 :=
  (Side.cons_tariff_first Mine treeHash [] _ _ (l := (at_ 1 1).val) rfl).trans
    (serves.tariff_served treeHash.counted (at_ 1 1))

/-- A label of a layer, which the use of the matrix's tree does not serve. -/
def other : OracleLabel := ⟨layer.key, [1], []⟩

theorem other_apart : ¬ Mine other := fun same =>
  absurd (congrArg (Option.map (·.kind.key)) same) (by decide +kernel)

-- Control: at a label that the use does not serve the tariff is zero, not the tree's.
example : whole.tariff other = 0 :=
  Side.cons_tariff_second Mine treeHash [] _ _ other_apart

example (answers : QueryImpl Family Id) :
    Tests J (groundsOf [use]) (testOf J setups) (fixed (first answers)) (whole.valid answers) :=
  TestsAt.tests (TestsAt.cons Mine treeHash [] answers
    (serves.tests treeHash.counted setups apart inside holds (first answers) (same (first answers)))
    (TestsAt.none (groundsOf_only J [use]) unserved _))

/-- The honest prover of every label of code: the tree's before no commitment. -/
noncomputable def honest : whole.Honest (keptOf [use] runs) :=
  Side.Honest.cons Mine treeHash [] (serves.honest [use] ran treeHash.counted)
    (Side.Honest.none (groundsOf_only J [use]) unserved)

example : Opening.Opens (sentRules J (groundsOf_only J [use]) whole.rules) honest.prover :=
  honest.opens (groundsOf_only J [use])

theorem runs_honest (answers : QueryImpl Family Id) :
    honest.Runs (programsOf J setups runs) (fixed (first answers)) answers :=
  Side.Honest.Runs.cons Mine treeHash [] answers
    (serves.runs_honest holds ran treeHash.counted setups apart inside (first answers)
      (same (first answers)))
    (Side.Honest.none_runs (groundsOf_only J [use]) unserved _ _ _)

example (answers : QueryImpl Family Id) :
    Commits J (groundsOf [use]) (programsOf J setups runs) honest.prover honest.keptAs
      (fixed (first answers)) answers :=
  (runs_honest answers).commits (quiet (first answers))

-- Control: the law of the programs of a deployment asks functions with nothing at the
-- interaction, and does not hold at functions that answer the send.
example (answers : QueryImpl Family Id) :
    ¬ Commits J (groundsOf [use]) (programsOf J setups runs) honest.prover honest.keptAs
      (loud (first answers) sent sentReply) answers :=
  fun commits => loud_speaks (first answers) commits.quiet

-- The programs run the prover's side at those functions all the same: running by label says
-- nothing of the interaction, which is why the law above asks for it.
example (answers : QueryImpl Family Id) :
    honest.Runs (programsOf J setups runs) (loud (first answers) sent sentReply) answers :=
  Side.Honest.Runs.cons Mine treeHash [] answers
    (serves.runs_honest holds ran treeHash.counted setups apart inside (first answers)
      (loud_same (first answers) sent sentReply sent_spoken))
    (Side.Honest.none_runs (groundsOf_only J [use]) unserved _ _ _)

/-- Programs that speak: COMMIT sends a Boolean, and then is the commit that the code gives. -/
noncomputable def speaking : Programs J (groundsOf [use]) (keptOf [use] runs) :=
  ⟨fun label payload => perform sent >>= fun _ => (programsOf J setups runs).commit label payload,
    (programsOf J setups runs).present⟩

-- Programs that first speak run the prover's side too, at functions that answer them.
example (answers : QueryImpl Family Id) :
    honest.Runs speaking (loud (first answers) sent sentReply) answers := by
  have quietly : honest.Runs (programsOf J setups runs) (loud (first answers) sent sentReply)
      answers :=
    Side.Honest.Runs.cons Mine treeHash [] answers
      (serves.runs_honest holds ran treeHash.counted setups apart inside (first answers)
        (loud_same (first answers) sent sentReply sent_spoken))
      (Side.Honest.none_runs (groundsOf_only J [use]) unserved _ _ _)
  refine ⟨fun label payload => ?_, quietly.present⟩
  refine Eq.trans ?_ (quietly.commit label payload)
  change simulateQ _ (perform sent >>= fun _ => _) = _
  rw [simulateQ_bind, simulateQ_perform]
  have answered : loud (first answers) sent sentReply sent = some sentReply := by simp [loud]
  change (loud (first answers) sent sentReply sent).bind _ = _
  rw [answered]
  rfl

-- Control: programs that exit run no prover's side: at a served label COMMIT gives nothing.
example (answers : QueryImpl Family Id) (payload : SentOf J (groundsOf [use]) (at_ 1 1).val) :
    ¬ honest.Runs
      (⟨fun _ _ => exit .reject, fun _ _ _ _ => exit .reject⟩ :
        Programs J (groundsOf [use]) (keptOf [use] runs))
      (fixed (first answers)) answers := fun held =>
  nomatch held.commit (at_ 1 1).val payload

/-! The tree's side beside that of no commitment, over the sum of the tree's primitive and that
of no hash. -/

/-- The side of the labels that the use does not serve: no commitment. -/
noncomputable abbrev nothing : Side J (groundsOf [use])
    (fun label : { label : OracleLabel // ¬ Mine label } => label.val) None None.randomOracle
    (HashService.classes (I := J) []) :=
  Side.none (groundsOf_only J [use]) unserved

/-- The honest prover of the labels that the use does not serve. -/
noncomputable abbrev idle : nothing.Honest (keptOf [use] runs) :=
  Side.Honest.none (groundsOf_only J [use]) unserved

/-- The tree's side beside the side of no commitment. -/
noncomputable abbrev joined :=
  Side.beside (lab := fun label : OracleLabel => label) Mine (serves.side [use] treeHash.counted)
    nothing

example : joined.Extracts :=
  Side.Extracts.beside (lab := fun label : OracleLabel => label) Mine
    (serves.side_extracts [use] treeHash.counted)
    (Side.none_extracts (groundsOf_only J [use]) unserved)

example (answers : QueryImpl (Hashes + None) Id) (label : OracleLabel)
    (mine : Mine label)
    (said : ComOf J (groundsOf [use]) label × QueryPosition J label × AnswerOf J label ×
      EvidenceOf J (groundsOf [use]) label) :
    joined.valid answers ⟨label, said⟩ ↔
      (serves.side [use] treeHash.counted).valid ⟨fun asked => answers (.inl asked)⟩
        ⟨⟨label, mine⟩, said⟩ :=
  Side.beside_valid_first (lab := fun label : OracleLabel => label) Mine answers mine said

-- At a label that the use does not serve the condition is that of no commitment.
example (answers : QueryImpl (Hashes + None) Id) (label : OracleLabel)
    (apart : ¬ Mine label)
    (said : ComOf J (groundsOf [use]) label × QueryPosition J label × AnswerOf J label ×
      EvidenceOf J (groundsOf [use]) label) :
    joined.valid answers ⟨label, said⟩ ↔
      nothing.valid ⟨fun asked => answers (.inr asked)⟩ ⟨⟨label, apart⟩, said⟩ :=
  Side.beside_valid_second (lab := fun label : OracleLabel => label) Mine answers apart said

example : joined.tariff (at_ 1 1).val = 2 :=
  (Side.beside_tariff_first (lab := fun label : OracleLabel => label) Mine (at_ 1 1).property).trans
    (serves.tariff_served treeHash.counted (at_ 1 1))

example : joined.tariff other = 0 :=
  Side.beside_tariff_second (lab := fun label : OracleLabel => label) Mine other_apart

example (answers : QueryImpl (Hashes + None) Id) :
    TestsAt (lab := fun label : OracleLabel => label) (testOf J setups)
      (fixed ⟨fun asked => answers (.inl asked)⟩) (joined.valid answers) :=
  TestsAt.beside (lab := fun label : OracleLabel => label) Mine answers
    (serves.tests treeHash.counted setups apart inside holds _ (same _))
    (TestsAt.none (groundsOf_only J [use]) unserved _)

example (answers : QueryImpl (Hashes + None) Id) :
    (Side.Honest.beside (lab := fun label : OracleLabel => label) Mine
      (serves.honest [use] ran treeHash.counted) idle).Runs (programsOf J setups runs)
      (fixed ⟨fun asked => answers (.inl asked)⟩) answers :=
  Side.Honest.Runs.beside (lab := fun label : OracleLabel => label) Mine answers
    (serves.runs_honest holds ran treeHash.counted setups apart inside _ (same _))
    (Side.Honest.none_runs (groundsOf_only J [use]) unserved _ _ _)

-- The honest occurrence of the two provers together, at a label that the use serves, is the
-- tree's prover's at its part of the answers.
example (answers : QueryImpl (Hashes + None) Id) (label : OracleLabel) (mine : Mine label)
    (payload : SentOf J (groundsOf [use]) label) (place : QueryPosition J label) :
    honestAt (proverBeside (lab := fun label : OracleLabel => label) Mine
        (serves.prover [use]) idle.prover) answers label payload place =
      ⟨label, (honestAt (serves.prover [use]) ⟨fun asked => answers (.inl asked)⟩ ⟨label, mine⟩
        payload place).2⟩ :=
  honestAt_first (lab := fun label : OracleLabel => label) Mine (serves.prover [use]) idle.prover
    answers mine payload place

-- At a label that the use does not serve it is the occurrence of the prover of no commitment.
example (answers : QueryImpl (Hashes + None) Id) (label : OracleLabel) (apart : ¬ Mine label)
    (payload : SentOf J (groundsOf [use]) label) (place : QueryPosition J label) :
    honestAt (proverBeside (lab := fun label : OracleLabel => label) Mine
        (serves.prover [use]) idle.prover) answers label payload place =
      ⟨label, (honestAt idle.prover ⟨fun asked => answers (.inr asked)⟩ ⟨label, apart⟩
        payload place).2⟩ :=
  honestAt_second (lab := fun label : OracleLabel => label) Mine (serves.prover [use]) idle.prover
    answers apart payload place

-- Control: at such a label no payload is sent, so the provers have no occurrence there.
example (label : { label : OracleLabel // ¬ Mine label })
    (payload : SentOf J (groundsOf [use]) label.val) : False :=
  noSent_of_unserved unserved label payload

/-! Controls on the side of no commitment. -/

-- The labels of code are not all without a commitment: the matrix's is served.
example : ¬ ∀ label : OracleLabel, (groundsOf [use]).serves label = false := fun none =>
  absurd (none (at_ 1 1).val) (by decide +kernel)

-- Among the two uses of the folding description, the labels that the tree's use does not serve
-- are not without a commitment: a layer's is served by the flat hash.
example : ¬ ∀ label : { label : OracleLabel // useAt? uses label ≠ some use },
    (groundsOf uses).serves label.val = false := fun none =>
  absurd (none ⟨other, fun same =>
    absurd (congrArg (Option.map (·.kind.key)) same) (by decide +kernel)⟩) (by decide +kernel)

end

end QuodLibraryTests.Commitment.Together
