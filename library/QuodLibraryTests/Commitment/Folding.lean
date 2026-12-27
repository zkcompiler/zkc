module

public import QuodLibraryTests.Commitment.Together
public import QuodLibraryTests.Flat.Layer
public import QuodLibraryTests.Support.Uncoined
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Bridge.Opening.Cells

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

The two hashes stand with the line's in a table of services (`table`), whose assembly is valid.
At the fixed functions of the table (`fixed`), which are the theory's answers of each hash
(`treeSame`, `flatSame`) and give nothing at the interaction (`quiet`), the test that the code
gives decides the condition as the test of a deployment, the honest prover of the whole opens its
rules (`honest`), and the two programs that the code gives are the programs of a deployment with
two commitments (`runs_honest`).

Controls: at a label of a layer the tariff is the flat hash's one query, not the tree's; at a label
that neither use serves it is zero; the test refuses an occurrence at a label of a layer whose
payload does not read as the answer (`layer_refuses`), as the layer of one pair with another
answer, and it refuses that layer with a commitment that is not the hash of its payload, whatever
the hashes answer (`wrong_refused`); programs that exit run no prover's side. -/

namespace QuodLibraryTests.Commitment.Folding

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.HashTree
open QuodLibrary.Digest (digestType digestIs)
open QuodLibraryTests.Transport.Opening.Folding (J uses runs layer matrix vocabulary library)
open QuodLibraryTests.HashTree.Matrix hiding fixed same quiet
open QuodLibraryTests.Commitment.Together (treeHash)
open QuodLibraryTests.Flat.Layer (flat flatServes flatRan flatHolds flatAmong flatAdmitted flatFound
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
  ports := [Flat.payloadPort (Flat.declarations layer.key 1).name layer.key 1]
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
    simp only [uses, Transport.Opening.Folding.committed, checkedUses, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at among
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

/-! ## A table of services with the two hashes, and its fixed functions -/

/-- The draws of the library: there is no primitive coin type to draw. -/
def sampling : Sampling J := QuodLibraryTests.uncoined J (by decide +kernel)

theorem lineFound : vocabulary.operationInScope? (QuodLibrary.Transport.hash 1 4).key =
    some (QuodLibrary.Transport.hash 1 4) := by decide +kernel

/-- The table of the deployment's services: the line's hash, and the two hashes of the
commitments. -/
noncomputable def table : ServiceTable vocabulary ByteArray (QuodLibrary.Transport.Seed 1 4) where
  library := library
  sampling := sampling
  lineName := key% "line.random"
  lineCharge := key% "line"
  linePorts := [QuodLibrary.Transport.port 1 4]
  linePort := QuodLibrary.Transport.linePort J lineFound
  hashes := [treeHash, flatHash]

-- The service of the flat hash in the table's assembly is the library's random function of the
-- flat hash at the use.
example : table.assembly.services[2]? =
    some (Flat.oracle J flatFound key% "flat.random" key% "flat") := rfl

-- The assembly of the table is valid, and the classes of its hashes are apart.
example : table.assembly.valid = true := by decide +kernel

example : (table.hashes.map (·.counted)).Nodup := by
  rw [show table.hashes.map (·.counted) = [key% "nodes", key% "payloads"] from rfl]
  decide +kernel

/-- No operation that the table serves is of the interaction. -/
theorem servedPlain : ∀ key ∈ table.served, Core.isInteraction key = false := by decide +kernel

/-- The answers of the table's cells: the line's and the two hashes'. -/
abbrev Cells := (index : ByteArray ⊕ HashService.Asked table.hashes) → table.Cells.Range index

/-- The answers of the two hashes among the answers of the cells. -/
def side (cells : Cells) : QueryImpl Family Id := ⟨fun asked => cells (.inr asked)⟩

/-- The fixed functions of the table at answers of its cells. -/
noncomputable abbrev fixed (cells : Cells) := table.fixedAt cells

theorem quiet (cells : Cells) (operation : Operation J)
    (is : Core.isInteraction operation.declaration.key = true) : fixed cells operation = none :=
  table.fixedAt_quiet servedPlain cells operation is

/-- The functions of the table are the theory's answers of the tree's hashes. -/
theorem treeSame (cells : Cells) :
    TreeAnswers J matrix.key 1 (digestType 1) (fixed cells)
      (answersAlong (digestIs J 1) (first (side cells))) where
  type := rfl
  leaf bytes := by
    unfold askAt
    rw [ofValues_leaf install]
    rfl
  node left right := by
    unfold askAt
    rw [ofValues_node install]
    rfl

/-- They are the theory's answers of the flat hash. -/
theorem flatSame (cells : Cells) :
    Flat.Answers J layer.key 1 (fixed cells) (second (side cells)) := by
  intro bytes
  unfold askAt
  rw [Flat.ofValues_hash J flatAdmitted]
  rfl

/-! ## The test, the prover and the programs of the two together -/

/-- The test that the code gives decides the condition of the whole, by label. -/
theorem testsAt (cells : Cells) :
    TestsAt (lab := fun label : OracleLabel => label) (testOf J two) (fixed cells)
      (whole.valid (side cells)) :=
  TestsAt.cons Tree treeHash [flatHash] (side cells)
    (serves.tests treeHash.counted two keys among holds (first (side cells)) (treeSame cells))
    (TestsAt.cons Layer flatHash [] (rest (side cells))
      ((flatServes.tests flatHash.counted two keys flatAmong flatHolds (second (side cells))
        (flatSame cells)).along into into_apart)
      (TestsAt.none (groundsOf_only J uses) unserved _))

example (cells : Cells) :
    Tests J (groundsOf uses) (testOf J two) (fixed cells) (whole.valid (side cells)) :=
  TestsAt.tests (testsAt cells)

/-- Control: among the two commitments the test refuses an occurrence at a label of a layer whose
payload in evidence does not read as the answer. -/
theorem layer_refuses (cells : Cells) (exponent : Nat)
    (com : ComOf J (groundsOf uses) (layerAt exponent).val)
    (place : QueryPosition J (layerAt exponent).val) (answer : AnswerOf J (layerAt exponent).val)
    (proof : EvidenceOf J (groundsOf uses) (layerAt exponent).val)
    (other : J.read (layerAt exponent).val
      ((flatServes.presented uses).evidence (layerAt exponent) proof) place ≠ answer) :
    simulateQ (settling J (fixed cells))
      (testOf J two ⟨(layerAt exponent).val, com, place, answer, proof⟩) = pure false := by
  obtain ⟨verdict, ran, means⟩ := testsAt cells (layerAt exponent).val (com, place, answer, proof)
  cases verdict with
  | false => exact ran
  | true => exact (other ((layer_valid (side cells) exponent com place answer proof).mp
      (means.mp rfl)).2).elim

-- There is one: the layer of one pair with another answer, whatever the commitment is.
example (cells : Cells) (com : ComOf J (groundsOf uses) (layerAt 0).val) :
    simulateQ (settling J (fixed cells))
      (testOf J two ⟨(layerAt 0).val, com, only, nines,
        flatServes.evidenceOf (layerAt 0) onePair⟩) = pure false :=
  layer_refuses cells 0 com only nines _ misread

/-- A digest that is not a given one. -/
def otherThan (digest : Digest 1) : Digest 1 := fun byte => digest byte + 1

/-- Control: among the two commitments the test refuses the layer of one pair with a commitment
that is not the hash of its payload, whatever the hashes answer. -/
theorem wrong_refused (cells : Cells) :
    simulateQ (settling J (fixed cells))
      (testOf J two ⟨(layerAt 0).val,
        flatServes.comOf (layerAt 0) (otherThan (second (side cells)
          ((flatServes.encoding uses).put (layerAt 0) onePair))),
        only, J.read (layerAt 0).val onePair only, flatServes.evidenceOf (layerAt 0) onePair⟩) =
      pure false := by
  obtain ⟨verdict, ran, means⟩ := testsAt cells (layerAt 0).val
    (flatServes.comOf (layerAt 0) (otherThan (second (side cells)
      ((flatServes.encoding uses).put (layerAt 0) onePair))),
      only, J.read (layerAt 0).val onePair only, flatServes.evidenceOf (layerAt 0) onePair)
  cases verdict with
  | false => exact ran
  | true =>
    have hashed := ((layer_valid (side cells) 0 _ _ _ _).mp (means.mp rfl)).1
    rw [flatServes.evidence_evidenceOf, flatServes.root_comOf] at hashed
    have byte := congrArg Fin.val (congrFun hashed 0)
    simp only [otherThan, Fin.val_add] at byte
    omega

/-- The honest prover of every label of code: the tree's, the flat hash's, and none. -/
noncomputable def honest : whole.Honest (keptOf uses runs) :=
  Side.Honest.cons Tree treeHash [flatHash] (serves.honest uses ran treeHash.counted)
    (Side.Honest.cons Layer flatHash []
      ((flatServes.honest uses flatRan flatHash.counted).along into into_apart)
      (Side.Honest.none (groundsOf_only J uses) unserved))

example : Opening.Opens (sentRules J (groundsOf_only J uses) whole.rules) honest.prover :=
  honest.opens (groundsOf_only J uses)

theorem runs_honest (cells : Cells) :
    honest.Runs (programsOf J two runs) (fixed cells) (side cells) :=
  Side.Honest.Runs.cons Tree treeHash [flatHash] (side cells)
    (serves.runs_honest holds ran treeHash.counted two keys among (first (side cells))
      (treeSame cells))
    (Side.Honest.Runs.cons Layer flatHash [] (rest (side cells))
      ((flatServes.runs_honest flatRan flatHash.counted two keys flatAmong flatHolds
        (second (side cells)) (flatSame cells)).along into into_apart)
      (Side.Honest.none_runs (groundsOf_only J uses) unserved _ _ _))

-- The two programs that the code gives are the programs of a deployment with two commitments.
example (cells : Cells) :
    Commits J (groundsOf uses) (programsOf J two runs) honest.prover honest.keptAs (fixed cells)
      (side cells) :=
  (runs_honest cells).commits (quiet cells)

-- Control: programs that exit run no prover's side: at a label of a layer COMMIT gives nothing.
example (cells : Cells)
    (payload : SentOf J (groundsOf uses) (layerAt 1).val) :
    ¬ honest.Runs
      (⟨fun _ _ => exit .reject, fun _ _ _ _ => exit .reject⟩ :
        Programs J (groundsOf uses) (keptOf uses runs))
      (fixed cells) (side cells) := fun held =>
  nomatch held.commit (layerAt 1).val payload

end

end QuodLibraryTests.Commitment.Folding
