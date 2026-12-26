module

public import QuodLibraryTests.Commitment.Together
public import QuodLibraryTests.Flat.Layer

/-! Two commitments together, at the two uses of the folding description: the hash tree of the
matrix and the flat hash of a layer, each over its own hash.

The two hashes are the services of a table (`treeHash`, `flatHash`). The side of the labels that
the tree's use serves stands before the rest, and in the rest the side of the flat hash's use
stands along the map of the labels that the tree leaves to the labels that the flat hash's use
serves (`into`), before the side of the labels that no commitment serves. The whole is a side of
every label of code over the hashes of the table (`whole`): its rules extract, its loss is the sum
of the tree's and the flat hash's, its game is bounded by it, its condition at a label of a layer
is the flat hash's at the flat hash's part of the answers and at a label of the matrix the tree's
at the tree's part, and its tariff is that of the side of the label.

At fixed functions that answer the tree's two hashes by the tree's port and the flat hash by its
own (`fixed`), which are the theory's answers of each (`treeSame`, `flatSame`) and give nothing at
the interaction (`quiet`), the test that the code gives decides the condition as the test of a
deployment, the honest prover of the whole opens its rules (`honest`), and the two programs that
the code gives are the programs of a deployment with two commitments (`runs`).

Controls: at a label of a layer the tariff is the flat hash's one query, not the tree's; at a label
that neither use serves it is zero; the test refuses an occurrence at a label of a layer whose
payload does not read as the answer (`layer_refuses`), as the layer of one pair with another
answer; programs that exit run no prover's side. -/

namespace QuodLibraryTests.Commitment.Folding

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.HashTree
open QuodLibraryTests.Transport.Opening.Folding (J uses layer matrix vocabulary)
open QuodLibraryTests.HashTree.Matrix
open QuodLibraryTests.Commitment.Together (treeHash)
open QuodLibraryTests.Flat.Layer (flat flatServes flatHolds flatAmong flatAdmitted flatFound
  layerAt onePair only nines misread)
open scoped Classical

@[expose] public section

/-- The flat hash of a layer as a service of a table. -/
noncomputable def flatHash : HashService J where
  Input := List UInt8
  Digest := Digest 1
  name := key% "flat.random"
  charge := key% "flat"
  counted := key% "payloads"
  ports := [⟨⟨key% "layer.flat", 1⟩, (Flat.payloadHash layer.key 1).key, key% "flat.payload"⟩]
  port := Flat.port J flatFound

/-- The primitive of the table's two hashes. -/
abbrev Family := HashService.spec [treeHash, flatHash]

/-- The answers of the tree's hash among the answers of the table's hashes. -/
abbrev first (answers : QueryImpl Family Id) : QueryImpl Hashes Id :=
  ⟨fun asked => answers (.inl asked)⟩

/-- The answers of the hashes after the tree's. -/
abbrev rest (answers : QueryImpl Family Id) : QueryImpl (HashService.spec [flatHash]) Id :=
  ⟨fun asked => answers (.inr asked)⟩

/-- The answers of the flat hash among the answers of the table's hashes. -/
abbrev second (answers : QueryImpl Family Id) : QueryImpl (List UInt8 →ₒ Digest 1) Id :=
  ⟨fun asked => answers (.inr (.inl asked))⟩

/-- The labels that the tree's use serves. -/
abbrev Tree (label : OracleLabel) : Prop := useAt? uses label = some use

/-- The labels that the flat hash's use serves, among those that the tree's does not. -/
abbrev Layer (label : { label : OracleLabel // ¬ Tree label }) : Prop :=
  useAt? uses label.val = some flat

/-- A label of a layer as a label that the flat hash's use serves. -/
abbrev into : { label // Layer label } → Served uses flat :=
  Served.of fun label : { label : OracleLabel // ¬ Tree label } => label.val

theorem into_apart : Function.Injective into := Served.of_injective Subtype.val_injective

theorem unserved (label : { label : { label : OracleLabel // ¬ Tree label } // ¬ Layer label }) :
    (groundsOf uses).serves label.val.val = false := by
  cases found : useAt? uses label.val.val with
  | none => exact congrArg Option.isSome found
  | some other =>
    have among := List.mem_of_find?_eq_some found
    simp only [uses, List.mem_cons, List.not_mem_nil, or_false] at among
    rcases among with rfl | rfl
    · exact (label.property found).elim
    · exact (label.val.property found).elim

/-- The side of the labels that the tree's use does not serve: the flat hash's before no
commitment. -/
noncomputable def layers : Side J (groundsOf uses)
    (fun label : { label : OracleLabel // ¬ Tree label } => label.val)
    (HashService.spec [flatHash]) (HashService.spec [flatHash]).randomOracle
    (HashService.classes [flatHash]) :=
  Side.cons Layer flatHash [] ((flatServes.side uses flatHash.counted).along into into_apart)
    (Side.none (groundsOf_only J uses) unserved)

/-- **The side of every label of code**: the tree's, the flat hash's, and no commitment. -/
noncomputable def whole : Side J (groundsOf uses) (fun label : OracleLabel => label) Family
    Family.randomOracle (HashService.classes [treeHash, flatHash]) :=
  Side.cons Tree treeHash [flatHash] (serves.side uses treeHash.counted) layers

example : whole.Extracts :=
  Side.Extracts.cons Tree treeHash [flatHash] (serves.side_extracts uses treeHash.counted)
    (Side.Extracts.cons Layer flatHash []
      ((flatServes.side_extracts uses flatHash.counted).along into into_apart)
      (Side.none_extracts (groundsOf_only J uses) unserved))

-- The loss is the sum of the two: the tree's at three hashes an opening, the flat hash's at one.
example (count work : Nat) :
    whole.loss count work = Hash.loss (Digest 1) treeHash.counted 3 count work +
      (Hash.loss (Digest 1) flatHash.counted 1 count work + 0) := rfl

example (count work : Nat) :
    (whole.rules.game whole.tariff count work Family.randomOracle ∅
      (HashService.classes [treeHash, flatHash])).bounded (whole.loss count work) :=
  whole.bounded count work

theorem layer_apart (exponent : Nat) : ¬ Tree (layerAt exponent).val := fun same =>
  absurd (show matrix.key = layer.key from (Served.facts ⟨_, same⟩).1) (by decide +kernel)

theorem layer_mine (exponent : Nat) : Layer ⟨(layerAt exponent).val, layer_apart exponent⟩ := rfl

-- Along the map of labels the tariff and the condition are the side's at the label that the map
-- gives.
example (label : { label // Layer label }) :
    ((flatServes.side uses flatHash.counted).along into into_apart).tariff label =
      (flatServes.side uses flatHash.counted).tariff (into label) := rfl

example (answers : QueryImpl (List UInt8 →ₒ Digest 1) Id) (label : { label // Layer label })
    (said : ComOf J (groundsOf uses) label.val.val × QueryPosition J label.val.val ×
      AnswerOf J label.val.val × EvidenceOf J (groundsOf uses) label.val.val) :
    ((flatServes.side uses flatHash.counted).along into into_apart).valid answers ⟨label, said⟩ ↔
      (flatServes.side uses flatHash.counted).valid answers ⟨into label, said⟩ := Iff.rfl

/-- At a label of a layer the condition is the flat hash's, at the flat hash's part of the
answers: the hash of the payload in evidence is the commitment, and the payload reads as the
answer. -/
theorem layer_valid (answers : QueryImpl Family Id) (exponent : Nat)
    (com : ComOf J (groundsOf uses) (layerAt exponent).val)
    (place : QueryPosition J (layerAt exponent).val) (answer : AnswerOf J (layerAt exponent).val)
    (proof : EvidenceOf J (groundsOf uses) (layerAt exponent).val) :
    whole.valid answers ⟨(layerAt exponent).val, com, place, answer, proof⟩ ↔
      second answers ((flatServes.encoding uses).put (layerAt exponent)
          ((flatServes.presented uses).evidence (layerAt exponent) proof)) =
            flatServes.root (layerAt exponent) com ∧
        J.read (layerAt exponent).val
          ((flatServes.presented uses).evidence (layerAt exponent) proof) place = answer :=
  (Side.beside_valid_second (lab := fun label : OracleLabel => label) Tree answers
      (layer_apart exponent) (com, place, answer, proof)).trans <|
    (Side.beside_valid_first
      (lab := fun label : { label : OracleLabel // ¬ Tree label } => label.val) Layer
      (rest answers) (layer_mine exponent) (com, place, answer, proof)).trans <|
    flatServes.valid_iff flatHash.counted (second answers) (layerAt exponent) com place answer
      proof

-- At a label of the matrix the condition is the tree's, at the tree's part of the answers.
example (answers : QueryImpl Family Id) (label : OracleLabel) (mine : Tree label)
    (said : ComOf J (groundsOf uses) label × QueryPosition J label × AnswerOf J label ×
      EvidenceOf J (groundsOf uses) label) :
    whole.valid answers ⟨label, said⟩ ↔
      (serves.side uses treeHash.counted).valid (first answers) ⟨⟨label, mine⟩, said⟩ :=
  Side.beside_valid_first (lab := fun label : OracleLabel => label) Tree answers mine said

/-- The tariff at a label of the matrix is the tree's, one more than the depth. -/
theorem matrix_tariff : whole.tariff (both 3 5).val = 4 :=
  (Side.cons_tariff_first Tree treeHash [flatHash] _ _ (l := (both 3 5).val) rfl).trans
    (serves.tariff_served treeHash.counted (both 3 5))

theorem layer_tariff (exponent : Nat) : whole.tariff (layerAt exponent).val = 1 :=
  (Side.cons_tariff_second Tree treeHash [flatHash] _ _ (layer_apart exponent)).trans <|
    (Side.cons_tariff_first Layer flatHash [] _ _
      (l := ⟨(layerAt exponent).val, layer_apart exponent⟩) (layer_mine exponent)).trans
      (flatServes.tariff_served flatHash.counted (layerAt exponent))

-- Control: at a label of a layer the tariff is the flat hash's one query at every exponent, not
-- the tree's, which grows with the depth.
example : whole.tariff (layerAt 3).val ≠ whole.tariff (both 3 5).val := by
  rw [layer_tariff, matrix_tariff]
  decide

/-- A label of neither kind. -/
def stray : OracleLabel := ⟨key% "stray", [], []⟩

theorem stray_apart : ¬ Tree stray := fun same => absurd same (by decide +kernel)

theorem stray_other : ¬ Layer ⟨stray, stray_apart⟩ := fun same => absurd same (by decide +kernel)

-- Control: at a label that neither use serves the tariff is zero.
example : whole.tariff stray = 0 :=
  (Side.cons_tariff_second Tree treeHash [flatHash] _ _ stray_apart).trans
    (Side.cons_tariff_second Layer flatHash [] _ _ (l := ⟨stray, stray_apart⟩) stray_other)

/-! ## Fixed functions that answer the two commitments' hashes -/

/-- The fixed functions of answers of the table's hashes: the tree's two hashes by the tree's
port, the flat hash by its own, and nothing else. -/
noncomputable def fixed (answers : QueryImpl Family Id) (operation : Operation J) :
    Option (El J.carrier operation.reply) :=
  if within (hashKeys matrix.key 1) operation = true then
    QuodLibraryTests.HashTree.Matrix.fixed (first answers) operation
  else Flat.portAnswers J flatFound (second answers) operation

theorem quiet (answers : QueryImpl Family Id) (operation : Operation J)
    (is : Core.isInteraction operation.declaration.key = true) :
    fixed answers operation = none := by
  unfold fixed
  split
  · exact QuodLibraryTests.HashTree.Matrix.quiet (first answers) operation is
  · exact Flat.portAnswers_quiet J flatFound (second answers) operation is

/-- Those functions are the theory's answers of the tree's hashes. -/
theorem treeSame (answers : QueryImpl Family Id) :
    TreeAnswers J matrix.key 1 (digestType 1) (fixed answers)
      (answersAlong (digestIs J 1) (first answers)) :=
  TreeAnswers.ofPort J install.leafFound install.nodeFound install (first answers)
    fun _ inside => by
      unfold fixed
      split
      · exact dite_eq_left_of_eq_true (eq_true inside)
      · contradiction

/-- They are the theory's answers of the flat hash. -/
theorem flatSame (answers : QueryImpl Family Id) :
    Flat.Answers J layer.key 1 (fixed answers) (second answers) :=
  Flat.Answers.ofPort J flatFound flatAdmitted (second answers) fun operation inside => by
    have other : ¬ within (hashKeys matrix.key 1) operation = true := fun tree => by
      rw [within, List.contains_iff_mem] at inside tree
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside tree
      rw [inside] at tree
      exact absurd tree (by decide +kernel)
    unfold fixed
    split
    · contradiction
    · exact dite_eq_left_of_eq_true (eq_true inside)

/-! ## The test, the prover and the programs of the two together -/

/-- The test that the code gives decides the condition of the whole, by label. -/
theorem testsAt (answers : QueryImpl Family Id) :
    TestsAt (lab := fun label : OracleLabel => label) (testOf J two) (fixed answers)
      (whole.valid answers) :=
  TestsAt.cons Tree treeHash [flatHash] answers
    (serves.tests treeHash.counted two keys among holds (first answers) (treeSame answers))
    (TestsAt.cons Layer flatHash [] (rest answers)
      ((flatServes.tests flatHash.counted two keys flatAmong flatHolds (second answers)
        (flatSame answers)).along into into_apart)
      (TestsAt.none (groundsOf_only J uses) unserved _))

example (answers : QueryImpl Family Id) :
    Tests J (groundsOf uses) (testOf J two) (fixed answers) (whole.valid answers) :=
  TestsAt.tests (testsAt answers)

/-- Control: among the two commitments the test refuses an occurrence at a label of a layer whose
payload in evidence does not read as the answer. -/
theorem layer_refuses (answers : QueryImpl Family Id) (exponent : Nat)
    (com : ComOf J (groundsOf uses) (layerAt exponent).val)
    (place : QueryPosition J (layerAt exponent).val) (answer : AnswerOf J (layerAt exponent).val)
    (proof : EvidenceOf J (groundsOf uses) (layerAt exponent).val)
    (other : J.read (layerAt exponent).val
      ((flatServes.presented uses).evidence (layerAt exponent) proof) place ≠ answer) :
    simulateQ (settling J (fixed answers))
      (testOf J two ⟨(layerAt exponent).val, com, place, answer, proof⟩) = pure false := by
  obtain ⟨verdict, ran, means⟩ := testsAt answers (layerAt exponent).val (com, place, answer, proof)
  cases verdict with
  | false => exact ran
  | true => exact (other ((layer_valid answers exponent com place answer proof).mp
      (means.mp rfl)).2).elim

-- There is one: the layer of one pair with another answer, whatever the commitment is.
example (answers : QueryImpl Family Id) (com : ComOf J (groundsOf uses) (layerAt 0).val) :
    simulateQ (settling J (fixed answers))
      (testOf J two ⟨(layerAt 0).val, com, only, nines,
        flatServes.evidenceOf (layerAt 0) onePair⟩) = pure false :=
  layer_refuses answers 0 com only nines _ misread

/-- The honest prover of every label of code: the tree's, the flat hash's, and none. -/
noncomputable def honest : whole.Honest :=
  Side.Honest.cons Tree treeHash [flatHash] (serves.honest uses treeHash.counted)
    (Side.Honest.cons Layer flatHash []
      ((flatServes.honest uses flatHash.counted).along into into_apart)
      (Side.Honest.none (groundsOf_only J uses) unserved))

example : Opening.Opens (sentRules J (groundsOf_only J uses) whole.rules) honest.prover :=
  honest.opens (groundsOf_only J uses)

theorem runs (answers : QueryImpl Family Id) :
    honest.Runs (programsOf J two) (fixed answers) answers :=
  Side.Honest.Runs.cons Tree treeHash [flatHash] answers
    (serves.runs holds treeHash.counted two keys among (first answers) (treeSame answers))
    (Side.Honest.Runs.cons Layer flatHash [] (rest answers)
      ((flatServes.runs flatHash.counted two keys flatAmong flatHolds (second answers)
        (flatSame answers)).along into into_apart)
      (Side.Honest.none_runs (groundsOf_only J uses) unserved _ _ _))

-- The two programs that the code gives are the programs of a deployment with two commitments.
example (answers : QueryImpl Family Id) :
    Commits J (groundsOf uses) (programsOf J two) honest.prover honest.keptAs (fixed answers)
      answers :=
  (runs answers).commits (quiet answers)

-- Control: programs that exit run no prover's side: at a label of a layer COMMIT gives nothing.
example (answers : QueryImpl Family Id)
    (payload : SentOf J (groundsOf uses) (layerAt 1).val) :
    ¬ honest.Runs
      (⟨fun _ _ => exit .reject, fun _ _ _ _ => exit .reject⟩ : Programs J (groundsOf uses))
      (fixed answers) answers := fun runs =>
  nomatch runs.commit (layerAt 1).val payload

end

end QuodLibraryTests.Commitment.Folding
