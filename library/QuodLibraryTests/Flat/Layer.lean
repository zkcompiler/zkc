module

public import QuodLibraryTests.HashTree.Matrix
public import QuodLibrary.Flat.Asked

/-! The flat hash at the labels that its use serves, at a layer of the folding description: a kind
with one natural, an exponent. The use of the layer's flat hash serves every label of the kind
(`flatServes`), among the two uses of the description, beside the tree of the matrix. At a served
label the commitment is a digest, the evidence the payload, and nothing is kept.

At fixed functions that answer the hash by its port (`fixed`), which are the theory's answers at a
digest of one byte (`same`) and give nothing at the interaction (`quiet`), the laws hold at every
exponent: the rules of the side extract, its game is bounded by the loss of the hash at one query
an opening, its tariff is one, an occurrence meets its condition exactly where the hash of the
payload in evidence is the commitment and the payload reads as the answer, the test that the code
gives decides the condition (`tests`), the theory's prover is the honest prover of the side, and
the two programs that a deployment runs of the code run that prover (`runs_honest`). The commit is
the hash of the payload with nothing kept, and the present is the payload. The programs of the
deployment at a label of a layer are the commit and the present of the use, and the setup of the use
is the empty tuple.

Controls: an occurrence whose payload does not read as the answer does not meet the condition
(`unread`), and there is one, a layer of one pair with another answer (`misread`); where the hash
gives one digest everywhere, a closed occurrence with a commitment to another does not meet it
(`refused`); at one evidence the condition holds of one commitment at most; the test refuses an
occurrence that does not meet the condition (`refuses`), and so it refuses those two; programs
that exit run no prover's side; the use serves no label of the matrix, and a label of the matrix
is not of its kind; a kind that is not declared is not served; the flat hash serves the use of the
matrix's tree at no key, profile, width, types or functions; it serves no use at an interpretation
whose formats read nothing; fixed functions that answer nothing are not the theory's answers; the
functions of the port give nothing at the hash of a leaf of the matrix's tree; labels of a
deployment that are not apart give labels of the use that are not apart. -/

namespace QuodLibraryTests.Flat.Layer

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (digestType digestIs)
open QuodLibraryTests.Transport.Opening.Folding (J uses runs layer matrix vocabulary library valid)
open QuodLibraryTests.HashTree.Matrix (two keys sent sentReply)

@[expose] public section

/-- The primitive of the flat hash at digests of one byte. -/
abbrev Hashes := List UInt8 →ₒ Digest 1

/-- The use of the flat hash of a layer. -/
def flat : Use := ⟨layer, Flat.code layer.key 0 1 [] [] layer⟩

/-- The use of the flat hash serves the labels of its kind. -/
theorem flatServes : Flat.Serves J flat layer.key 0 1 [] [] where
  declared := by decide +kernel
  plain := rfl
  inhabited := by decide +kernel
  coded := rfl
  packs := Flat.packs_of_valid library valid rfl (List.mem_cons_of_mem _ List.mem_cons_self)
  readsBack := SuppliedType.formats_readsBack _ 0

/-- What a prover runs of the use is the flat hash's. -/
theorem flatRan : runs flat = Flat.committing layer.key 0 1 [] [] flat.kind := rfl

theorem flatHolds :
    vocabulary.holds (Flat.code layer.key 0 1 [] [] flat.kind).vocabulary = true := by
  decide +kernel

theorem flatAmong : (flat, Val.tuple []) ∈ withSetups J two := List.mem_cons_self

theorem flatAdmitted : admits vocabulary (Flat.payloadHash layer.key 1) [] [] = true :=
  Flat.admitted J (types := []) (functions := []) flatHolds

theorem flatFound : vocabulary.operationInScope? (Flat.payloadHash layer.key 1).key =
    some (Flat.payloadHash layer.key 1) := found_of_admits flatAdmitted

/-- The label of a layer at an exponent. -/
def layerAt (exponent : Nat) : Served uses flat := ⟨⟨layer.key, [exponent], []⟩, rfl⟩

/-- The fixed functions of answers of the hash. -/
noncomputable def fixed (answers : QueryImpl Hashes Id) (operation : Operation J) :
    Option (El J.carrier operation.reply) :=
  portAnswers J (Flat.port J flatFound) answers operation

theorem same (answers : QueryImpl Hashes Id) : Flat.Answers J layer.key 1 (fixed answers) answers :=
  Flat.portAnswers_same J flatFound flatAdmitted answers

theorem quiet (answers : QueryImpl Hashes Id) (operation : Operation J)
    (is : Core.isInteraction operation.declaration.key = true) : fixed answers operation = none :=
  portAnswers_quiet J (Flat.port J flatFound) (Flat.hash_plain layer.key 1) answers operation is

-- Fixed functions that answer the hash by the port are the theory's answers.
example (answers : QueryImpl Hashes Id) : Flat.Answers J layer.key 1 (fixed answers) answers :=
  Flat.Answers.ofPort J flatFound flatAdmitted answers fun _ inside =>
    dite_eq_left_of_eq_true (eq_true inside)

/-- Functions that answer the hash by the port and a send of the interaction too. -/
noncomputable def loud (answers : QueryImpl Hashes Id) (operation : Operation J) :
    Option (El J.carrier operation.reply) :=
  open Classical in
  if same : operation = sent then some (same ▸ sentReply)
  else portAnswers J (Flat.port J flatFound) answers operation

-- They are the theory's answers too: the law asks nothing of what is given at other operations.
example (answers : QueryImpl Hashes Id) : Flat.Answers J layer.key 1 (loud answers) answers :=
  Flat.Answers.ofPort J flatFound flatAdmitted answers fun operation inside => by
    have other : operation ≠ sent := by
      rintro rfl
      exact absurd inside (by decide +kernel)
    unfold loud
    rw [dite_eq_right_of_eq_false (eq_false other)]
    exact dite_eq_left_of_eq_true (eq_true inside)

-- The port asks the hash at its bytes.
example (bytes : ByteArray) :
    ((Flat.port J flatFound).project
      ⟨Flat.hashAt J flatAdmitted bytes, Flat.hash_within J flatAdmitted bytes⟩).val =
        bytes.data.toList :=
  Flat.port_hash J flatFound flatAdmitted bytes

example (bytes : ByteArray) :
    Operation.ofValues J (Flat.payloadHash layer.key 1).key [] [] [.bytes bytes] =
      .ok (Flat.hashAt J flatAdmitted bytes) :=
  Flat.ofValues_hash J flatAdmitted bytes

/-! ## The types of the grounds at a served label -/

example (exponent : Nat) : (groundsOf uses).com (layerAt exponent).val =
    .primitive (Flat.names layer.key).type :=
  flatServes.com_type (layerAt exponent)

example (exponent : Nat) :
    (groundsOf uses).evidence (layerAt exponent).val = (layerAt exponent).val.payload vocabulary :=
  flatServes.evidence_type (layerAt exponent)

example (exponent : Nat) : keptOf uses runs (layerAt exponent).val = .tuple [] :=
  Flat.Serves.kept_type flatRan (layerAt exponent)

-- There is a payload at a served label, and the theory's hash over the served labels is sound.
example (exponent : Nat) : Nonempty (PayloadOf J (layerAt exponent).val) :=
  flatServes.payload_nonempty (layerAt exponent)

example : (flatServes.hash uses).Sound := flatServes.sound uses

/-! ## The side -/

example (counted : Key) : (flatServes.side uses counted).Extracts :=
  flatServes.side_extracts uses counted

-- The bound of the side's game: the loss of the hash at one query an opening.
open scoped Classical in
example (counted : Key) (count work : Nat) :
    ((flatServes.side uses counted).rules.game (flatServes.side uses counted).tariff count work
      Hashes.randomOracle ∅ (Hashed.classes (List UInt8) counted)).bounded
      (Hash.loss (Digest 1) counted 1 count work) :=
  (flatServes.side uses counted).bounded count work

example (counted : Key) (exponent : Nat) :
    (flatServes.side uses counted).tariff (layerAt exponent) = 1 :=
  flatServes.tariff_served counted (layerAt exponent)

example (counted : Key) (answers : QueryImpl Hashes Id) (label : Served uses flat)
    (com : ComOf J (groundsOf uses) label.val) (place : QueryPosition J label.val)
    (answer : AnswerOf J label.val) (proof : EvidenceOf J (groundsOf uses) label.val) :
    (flatServes.side uses counted).valid answers ⟨label, com, place, answer, proof⟩ ↔
      answers ((flatServes.encoding uses).put label
          ((flatServes.presented uses).evidence label proof)) = flatServes.root label com ∧
        J.read label.val ((flatServes.presented uses).evidence label proof) place = answer :=
  flatServes.valid_iff counted answers label com place answer proof

/-- Control: an occurrence whose payload in evidence does not read as the answer does not meet the
condition, whatever the hash answers. -/
theorem unread (counted : Key) (answers : QueryImpl Hashes Id) (label : Served uses flat)
    (com : ComOf J (groundsOf uses) label.val) (place : QueryPosition J label.val)
    (answer : AnswerOf J label.val) (proof : EvidenceOf J (groundsOf uses) label.val)
    (other : J.read label.val ((flatServes.presented uses).evidence label proof) place ≠ answer) :
    ¬ (flatServes.side uses counted).valid answers ⟨label, com, place, answer, proof⟩ :=
  fun valid =>
    other ((flatServes.valid_iff counted answers label com place answer proof).mp valid).2

-- Control: at one evidence the condition holds of one commitment at most.
example (counted : Key) (answers : QueryImpl Hashes Id) (label : Served uses flat)
    (one other : ComOf J (groundsOf uses) label.val) (place : QueryPosition J label.val)
    (answer : AnswerOf J label.val) (proof : EvidenceOf J (groundsOf uses) label.val)
    (first : (flatServes.side uses counted).valid answers ⟨label, one, place, answer, proof⟩)
    (second : (flatServes.side uses counted).valid answers ⟨label, other, place, answer, proof⟩) :
    flatServes.root label one = flatServes.root label other :=
  ((flatServes.valid_iff counted answers label one place answer proof).mp first).1.symm.trans
    ((flatServes.valid_iff counted answers label other place answer proof).mp second).1

/-! A closed occurrence that the condition refuses, at a layer of one pair. -/

/-- A layer at the exponent 0: one pair. -/
def onePair : PayloadOf J (layerAt 0).val := show Fin 1 → Fin 2 → Nat from fun _ _ => 4

/-- Its one position. -/
def only : QueryPosition J (layerAt 0).val := ⟨(show Fin 1 from 0), by decide +kernel⟩

/-- Two digests. -/
def low : Digest 1 := fun _ => 0

/-- The other. -/
def high : Digest 1 := fun _ => 1

/-- Where the hash gives one digest everywhere, an occurrence with a commitment to another does not
meet the condition, though its payload reads as its answer. -/
theorem refused (counted : Key) :
    ¬ (flatServes.side uses counted).valid ⟨fun _ => low⟩
      ⟨layerAt 0, flatServes.comOf (layerAt 0) high, only, J.read (layerAt 0).val onePair only,
        flatServes.evidenceOf (layerAt 0) onePair⟩ := fun valid =>
  absurd (congrFun (((flatServes.valid_iff counted _ _ _ _ _ _).mp valid).1.trans
    (flatServes.root_comOf (layerAt 0) high)) 0) (by decide)

/-- Another answer than the pair. -/
def nines : AnswerOf J (layerAt 0).val := show Fin 2 → Nat from fun _ => 9

/-- The read of the layer at its position is the pair, which is not the other answer. -/
theorem misread : J.read (layerAt 0).val ((flatServes.presented uses).evidence (layerAt 0)
    (flatServes.evidenceOf (layerAt 0) onePair)) only ≠ nines := by
  rw [flatServes.evidence_evidenceOf]
  exact fun same => absurd (show (4 : Nat) = 9 from congrFun same (show Fin 2 from 0)) (by decide)

/-! ## The test that the code gives -/

theorem tests (counted : Key) (answers : QueryImpl Hashes Id) :
    TestsAt (lab := fun label : Served uses flat => label.val) (testOf J two) (fixed answers)
      ((flatServes.side uses counted).valid answers) :=
  flatServes.tests counted two keys flatAmong flatHolds answers (same answers)

/-- Control: the test refuses an occurrence that does not meet the condition. -/
theorem refuses (counted : Key) (answers : QueryImpl Hashes Id) (label : Served uses flat)
    (said : ComOf J (groundsOf uses) label.val × QueryPosition J label.val ×
      AnswerOf J label.val × EvidenceOf J (groundsOf uses) label.val)
    (fails : ¬ (flatServes.side uses counted).valid answers ⟨label, said⟩) :
    simulateQ (settling J (fixed answers)) (testOf J two ⟨label.val, said⟩) = pure false := by
  obtain ⟨verdict, ran, means⟩ := tests counted answers label said
  cases verdict with
  | false => exact ran
  | true => exact (fails (means.mp rfl)).elim

-- It refuses the closed occurrence whose commitment is not the hash of its payload, and the one
-- whose answer is not the pair, whatever the hash answers and the commitment is.
example (counted : Key) :
    simulateQ (settling J (fixed ⟨fun _ => low⟩))
      (testOf J two ⟨(layerAt 0).val, flatServes.comOf (layerAt 0) high, only,
        J.read (layerAt 0).val onePair only, flatServes.evidenceOf (layerAt 0) onePair⟩) =
      pure false :=
  refuses counted _ (layerAt 0) _ (refused counted)

example (counted : Key) (answers : QueryImpl Hashes Id)
    (com : ComOf J (groundsOf uses) (layerAt 0).val) :
    simulateQ (settling J (fixed answers))
      (testOf J two ⟨(layerAt 0).val, com, only, nines,
        flatServes.evidenceOf (layerAt 0) onePair⟩) = pure false :=
  refuses counted answers (layerAt 0) _
    (unread counted answers (layerAt 0) com only nines _ misread)

/-! ## The prover and the programs -/

example (answers : QueryImpl Hashes Id) (label : Served uses flat)
    (payload : SentOf J (groundsOf uses) label.val) :
    (simulateQ answers ((flatServes.prover uses).commit label payload)).run =
      (flatServes.comOf label (answers ((flatServes.encoding uses).put label payload.val)), ()) :=
  flatServes.committed answers label payload

example (label : Served uses flat) (digest : Digest 1) :
    flatServes.root label (flatServes.comOf label digest) = digest :=
  flatServes.root_comOf label digest

-- The evidence that the prover presents is the payload.
example (label : Served uses flat) (payload : PayloadOf J label.val) :
    (flatServes.presented uses).evidence label (flatServes.evidenceOf label payload) = payload :=
  flatServes.evidence_evidenceOf label payload

example (counted : Key) (answers : QueryImpl Hashes Id) (label : Served uses flat)
    (payload : SentOf J (groundsOf uses) label.val) (place : QueryPosition J label.val) :
    (flatServes.side uses counted).valid answers
      (honestAt (flatServes.prover uses) answers label payload place) :=
  flatServes.prover_honest counted answers label payload place

example (counted : Key) (answers : QueryImpl Hashes Id) (label : Served uses flat)
    (payload : SentOf J (groundsOf uses) label.val) (place : QueryPosition J label.val) :
    (flatServes.side uses counted).valid answers
      (honestAt (flatServes.honest uses flatRan counted).prover answers label payload place) :=
  (flatServes.honest uses flatRan counted).honest answers label payload place

theorem runs_honest (counted : Key) (answers : QueryImpl Hashes Id) :
    (flatServes.honest uses flatRan counted).Runs (programsOf J two runs) (fixed answers) answers :=
  flatServes.runs_honest flatRan counted two keys flatAmong flatHolds answers (same answers)

-- Control: programs that exit run no prover's side: at a served label COMMIT gives nothing.
example (counted : Key) (answers : QueryImpl Hashes Id)
    (payload : SentOf J (groundsOf uses) (layerAt 1).val) :
    ¬ (flatServes.honest uses flatRan counted).Runs
      (⟨fun _ _ => exit .reject, fun _ _ _ _ => exit .reject⟩ :
        Programs J (groundsOf uses) (keptOf uses runs))
      (fixed answers) answers := fun held =>
  nomatch held.commit (layerAt 1) payload

/-! ## The code -/

-- The commit of the code under the fixed functions: the hash of the payload, written, and
-- nothing kept.
example (answers : QueryImpl Hashes Id) (exponent : Nat)
    (payload : PayloadOf J ⟨layer.key, [exponent], []⟩) :
    simulateQ (fixedAll J (fixed answers))
        (meaning J (runs flat).commit [exponent] [.tuple [], encode J.carrier _ payload]) =
      some (.tuple [flatServes.packs.written
        (cast (digestIs J 1).symm (answers (writeValue J.formats 0 _ payload))), .tuple []]) :=
  Flat.flatCommit_law J layer.key 0 1 [] [] layer (by decide +kernel) (fixed answers)
    (fun bytes => cast (digestIs J 1).symm (answers bytes)) (same answers) flatHolds
    flatServes.packs [exponent] rfl payload

-- The present of the code is the payload.
example (exponent : Nat) (setup payload kept index : Val J.carrier) :
    meaning J (runs flat).present [exponent] [setup, payload, kept, index] = pure payload :=
  Flat.flatPresent J layer.key 0 1 [] [] layer flatHolds [exponent] rfl setup payload kept index

-- The setup of the use is the empty tuple, as its code has no setup.
example {setup : Val J.carrier} (inside : (flat, setup) ∈ withSetups J two) : setup = .tuple [] :=
  Opening.setup_unit two inside rfl

example {setup : Val J.carrier} (inside : (flat, setup) ∈ withSetups J two) : setup = .tuple [] :=
  flatServes.setup_unit two inside

-- The programs that the code gives at a label of a layer are the COMMIT and the PRESENT of the
-- use, under the fixed functions.
example (answers : QueryImpl Hashes Id) (exponent : Nat)
    (payload : SentOf J (groundsOf uses) (layerAt exponent).val)
    (made : ComOf J (groundsOf uses) (layerAt exponent).val ×
      KeptOf J (keptOf uses runs) (layerAt exponent).val)
    (share : simulateQ (fixedAll J (fixed answers)) (meaning J (runs flat).commit [exponent]
        [Val.tuple [], encode J.carrier ((layerAt exponent).val.payload _) payload.val]) =
      some (Val.tuple [encode J.carrier _ made.1, encode J.carrier _ made.2])) :
    simulateQ (fixedAll J (fixed answers))
      ((programsOf J two runs).commit (layerAt exponent).val payload) = some made :=
  programsOf_commit_fixed two runs keys flatAmong payload rfl made share

example (answers : QueryImpl Hashes Id) (exponent : Nat)
    (payload : SentOf J (groundsOf uses) (layerAt exponent).val)
    (kept : KeptOf J (keptOf uses runs) (layerAt exponent).val)
    (index : QueryPosition J (layerAt exponent).val)
    (evidence : EvidenceOf J (groundsOf uses) (layerAt exponent).val)
    (share : simulateQ (fixedAll J (fixed answers)) (meaning J (runs flat).present [exponent]
        [Val.tuple [], encode J.carrier ((layerAt exponent).val.payload _) payload.val,
          encode J.carrier _ kept, encode J.carrier _ index.val]) =
      some (encode J.carrier _ evidence)) :
    simulateQ (fixedAll J (fixed answers))
      ((programsOf J two runs).present (layerAt exponent).val payload kept index) =
        some evidence :=
  programsOf_present_fixed two runs keys flatAmong payload kept index rfl evidence share

/-! ## Controls -/

-- The use of the flat hash serves no label of the matrix, so its side says nothing there.
example (naturals : List Nat) (types : List GroundTy) :
    useAt? uses ⟨matrix.key, naturals, types⟩ ≠ some flat := fun same =>
  absurd (show layer.key = matrix.key from (Served.facts ⟨_, same⟩).1) (by decide +kernel)

-- A label of the matrix is not of the kind of the flat hash's use, so the law of the code's
-- programs at a label says nothing of this use there.
example (exponent rows : Nat) :
    (⟨matrix.key, [exponent, rows], []⟩ : OracleLabel).kind ≠ flat.kind.key :=
  show matrix.key ≠ layer.key by decide +kernel

-- The use of the matrix's tree has the flat code at no parameters, so the flat hash serves it at
-- none.
example (key : Key) (profile width : Nat) (types : List TypeDecl) (functions : List FunctionDecl) :
    ¬ Flat.Serves J uses[1] key profile width types functions := fun served =>
  nomatch congrArg (·.evidence) served.coded

-- A kind that the vocabulary does not declare is not served, whatever the code.
example (code : CommitmentCode) (key : Key) (profile width : Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) :
    ¬ Flat.Serves J ⟨{ layer with key := key% "absent" }, code⟩ key profile width types
      functions := fun served =>
  absurd (show vocabulary.kind? key% "absent" = some { layer with key := key% "absent" } from
    served.declared) (by decide +kernel)

-- At the interpretation of a test whose formats read nothing, no use is served.
example (use : Use) (key : Key) (profile width : Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) :
    ¬ Flat.Serves QuodLibraryTests.VectorStage.unread.interpretation use key profile width types
      functions := fun served =>
  nomatch (served.readsBack key% "word" () .empty :
    (none : Option (Unit × ByteArray)) = some ((), .empty))

-- Fixed functions that answer nothing are not the theory's answers.
example (answers : QueryImpl Hashes Id) : ¬ Flat.Answers J layer.key 1 (fun _ => none) answers := by
  intro same
  have asked := same .empty
  unfold askAt at asked
  rw [Flat.ofValues_hash J flatAdmitted] at asked
  dsimp only at asked
  rw [simulateQ_map, simulateQ_perform] at asked
  cases asked

-- The functions of the port answer the flat hash alone: at the hash of a leaf of the matrix's
-- tree they give nothing.
example (answers : QueryImpl Hashes Id) (bytes : ByteArray) :
    fixed answers (HashTree.leafAt J QuodLibraryTests.HashTree.Matrix.install.leafAdmitted bytes) =
      none := by
  unfold fixed portAnswers
  refine dite_eq_right_of_eq_false (eq_false fun inside => ?_)
  rw [within, List.contains_iff_mem] at inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  exact absurd (show (HashTree.leafHash matrix.key 1).key = (Flat.payloadHash layer.key 1).key
    from inside) (by decide +kernel)

-- Labels that are not apart give labels of the use that are not apart: the map of the labels of a
-- deployment to the labels that a use serves is one to one only where the deployment's labels are.
example : ¬ Function.Injective
    (Served.of (uses := uses) (use := flat) fun _ : Bool => (layerAt 0).val) := fun apart =>
  Bool.noConfusion (congrArg Subtype.val (apart (a₁ := ⟨true, rfl⟩) (a₂ := ⟨false, rfl⟩) rfl))

end

end QuodLibraryTests.Flat.Layer
