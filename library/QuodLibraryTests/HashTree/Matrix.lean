module

public import QuodLibraryTests.Transport.Opening.Folding.Shares
public import QuodLibrary.HashTree.Programs
public import QuodLibrary.HashTree.Asked
public import QuodLibraryTests.Support.VectorStage

/-! The tree at the labels that its use serves, at the matrix of the folding description: a kind
with two naturals, an exponent and a count of rows. The use of the matrix's tree serves every label
of the kind (`serves`). At fixed functions that answer the two hashes by the tree's port (`fixed`),
which are the theory's answers at a digest of one byte (`same`), the four laws hold at every list
of naturals: the test that the code gives decides the condition of an occurrence of the use's side,
the game of the side is bounded by the loss of the hash, the theory's prover is the honest prover
of the side, and the two programs that the code gives run that prover. The tariff of an opening is
one more than the depth at the label's naturals. The rules of the side extract.

The four laws hold at the same use beside the flat hash of a layer, in the two uses of the folding
description (`among`): the side of the use asks nothing of the other uses.

The sizes of the layout are in scope at every served label, from the vocabulary's check alone.
The keys of the two hashes are two and neither is of the interaction, at every use and width.

Fixed functions that answer the send of a Boolean beside the two hashes (`loud`) are the theory's
answers too (`loud_same`): the test's law holds at them, and so do the theory's answers at those
functions with nothing at the interaction (`quieted`), at which the handler that settles is the
same and the hash of a leaf has one answer.

Controls: the use of the matrix's tree serves no label of a layer, so its side says nothing there;
at one position, answer and evidence its condition holds of one commitment at most;
the tree serves the use of the flat hash at no key, profile, width, types or layout; it serves no
use at an interpretation whose formats read nothing; fixed functions that answer nothing are not
the theory's answers; with no natural given the sizes of the layout are out of scope, and so they
are at a layout whose length names a natural that is not given; at two widths one use has one key
for a leaf; the loud functions are not nothing at the interaction, so no programs are the programs
of a deployment at them; a label of a layer is not of the kind of the matrix's use, so the law of
the code's programs at a label says nothing of this use there. -/

namespace QuodLibraryTests.HashTree.Matrix

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.HashTree
open QuodLibrary.Digest (D digestType digestIs)
open QuodLibraryTests.Transport.Opening.Folding

@[expose] public section

/-- The primitive of the tree's hash at digests of one byte. -/
abbrev Hashes := TreeHash (List UInt8) (Digest 1)

/-- The use of the matrix's tree. -/
def use : Use := ⟨matrix, HashTree.code matrix.key 0 1 [] matrix layout⟩

/-- The use of the matrix's tree serves the labels of its kind. -/
theorem serves : Serves J use matrix.key 0 1 [] layout where
  declared := by decide +kernel
  shaped := (Option.some_get _).symm
  coded := rfl
  packs := packs_of_valid library valid rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self))
  readsBack := SuppliedType.formats_readsBack digests 0

theorem holds : vocabulary.holds (space matrix.key 1 []) = true := by decide +kernel

def setups : SetupsOf J [use] := ((), ())

/-- What a prover runs of the use is the tree's. -/
theorem ran : runs use = HashTree.committing matrix.key 0 1 [] use.kind layout := rfl

theorem apart : ([use].map (·.kind.key)).Nodup := List.nodup_singleton _

theorem inside : (use, Val.tuple []) ∈ withSetups J setups := List.mem_singleton.mpr rfl

theorem install : TreeInstallation J matrix.key 1 := installed (types := []) holds

/-- The fixed functions of answers of the hashes. -/
noncomputable def fixed (answers : QueryImpl Hashes Id) (operation : Operation J) :
    Option (El J.carrier operation.reply) :=
  portAnswers J (treePort J install.leafFound install.nodeFound) answers operation

theorem same (answers : QueryImpl Hashes Id) :
    TreeAnswers J matrix.key 1 (digestType 1) (fixed answers)
      (answersAlong (digestIs J 1) answers) :=
  portAnswers_same J install.leafFound install.nodeFound install _

theorem quiet (answers : QueryImpl Hashes Id) (operation : Operation J)
    (is : Core.isInteraction operation.declaration.key = true) : fixed answers operation = none :=
  portAnswers_quiet J (treePort J install.leafFound install.nodeFound)
    (hashKeys_plain matrix.key 1) _ operation is

example (counted : Key) (answers : QueryImpl Hashes Id) :
    TestsAt (lab := fun label : Served [use] use => label.val) (testOf J setups) (fixed answers)
      ((serves.side [use] counted).valid answers) :=
  serves.tests counted setups apart inside holds answers (same answers)

-- The bound of the side's game, at every count of openings and of hashes.
open scoped Classical in
example (counted : Key) (count work : Nat) :
    ((serves.side [use] counted).rules.game (serves.side [use] counted).tariff count work
      Hashes.randomOracle ∅ (Hashed.classes (Asked 1) counted)).bounded
      (Hash.loss (Digest 1) counted 3 count work) :=
  (serves.side [use] counted).bounded count work

example (counted : Key) : (serves.side [use] counted).Extracts := serves.side_extracts [use] counted

-- The theory's prover is the honest prover of the side: its occurrence meets the condition.
example (counted : Key) (answers : QueryImpl Hashes Id) (label : Served [use] use)
    (payload : SentOf J (groundsOf [use]) label.val) (place : QueryPosition J label.val) :
    (serves.side [use] counted).valid answers
      (honestAt (serves.honest [use] ran counted).prover answers label payload place) :=
  (serves.honest [use] ran counted).honest answers label payload place

example (counted : Key) (answers : QueryImpl Hashes Id) :
    (serves.honest [use] ran counted).Runs (programsOf J setups runs) (fixed answers) answers :=
  serves.runs_honest holds ran counted setups apart inside answers (same answers)

-- The two programs that the code gives at a served label are the use's commit and present.
example (label : Served [use] use) (payload : SentOf J (groundsOf [use]) label.val) :
    (programsOf J setups runs).commit label.val payload =
      serves.committing holds ran label payload.val :=
  serves.programs_commit holds ran setups apart inside label payload

example (label : Served [use] use) (payload : SentOf J (groundsOf [use]) label.val)
    (kept : KeptOf J (keptOf [use] runs) label.val) (index : QueryPosition J label.val) :
    (programsOf J setups runs).present label.val payload kept index =
      serves.presenting ran label kept index :=
  serves.programs_present holds ran setups apart inside label payload kept index

-- They are the programs that the COMMIT and the PRESENT of the use are, by the law of the code's
-- programs at a label of the use's kind.
example (label : Served [use] use) (payload : SentOf J (groundsOf [use]) label.val)
    {program : Process J
      (ComOf J (groundsOf [use]) label.val × KeptOf J (keptOf [use] runs) label.val)}
    (share : meaning J (runs use).commit label.val.naturals
        [Val.tuple [], encode J.carrier (label.val.payload _) payload.val] =
      (fun made => Val.tuple [encode J.carrier _ made.1, encode J.carrier _ made.2]) <$>
        program) :
    (programsOf J setups runs).commit label.val payload = program :=
  programsOf_commit setups runs apart inside payload label.facts.1.symm share

example (label : Served [use] use) (payload : SentOf J (groundsOf [use]) label.val)
    (kept : KeptOf J (keptOf [use] runs) label.val) (index : QueryPosition J label.val)
    {program : Process J (EvidenceOf J (groundsOf [use]) label.val)}
    (share : meaning J (runs use).present label.val.naturals
        [Val.tuple [], encode J.carrier (label.val.payload _) payload.val,
          encode J.carrier _ kept, encode J.carrier _ index.val] =
      encode J.carrier _ <$> program) :
    (programsOf J setups runs).present label.val payload kept index = program :=
  programsOf_present setups runs apart inside payload kept index label.facts.1.symm share

-- Control: a label of a layer is not of the kind of the matrix's use, which that law asks.
example : (⟨layer.key, [1], []⟩ : OracleLabel).kind ≠ use.kind.key := by decide +kernel

-- At answers of the hash, the prover commits by the root of the tree that it builds, and keeps
-- the tree.
example (answers : QueryImpl Hashes Id) (label : Served [use] use)
    (payload : SentOf J (groundsOf [use]) label.val) :
    (simulateQ answers ((serves.prover [use]).commit label payload)).run =
      (serves.comOf label (serves.built answers label payload.val).digest,
        serves.built answers label payload.val) :=
  serves.committed_built answers label payload

-- The prover's occurrence meets the side's condition.
example (counted : Key) (answers : QueryImpl Hashes Id) (label : Served [use] use)
    (payload : SentOf J (groundsOf [use]) label.val) (place : QueryPosition J label.val) :
    (serves.side [use] counted).valid answers
      (honestAt (serves.prover [use]) answers label payload place) :=
  serves.prover_honest counted answers label payload place

-- The side's condition is that the theory's path recomputes the commitment.
example (counted : Key) (answers : QueryImpl Hashes Id) (label : Served [use] use)
    (com : ComOf J (groundsOf [use]) label.val) (place : QueryPosition J label.val)
    (answer : AnswerOf J label.val) (proof : EvidenceOf J (groundsOf [use]) label.val) :
    (serves.side [use] counted).valid answers ⟨label, com, place, answer, proof⟩ ↔
      (simulateQ answers
        (pathRoot ((serves.encoding [use]).put label ((serves.presented [use]).reply label answer))
          ((serves.presented [use]).evidence label proof)
          ((serves.presented [use]).position label place).val)).run =
        (serves.presented [use]).com label com :=
  serves.valid_iff counted answers label com place answer proof

/-! The depth of the tree is that of the label's naturals: at two columns the tariff of an opening
is two hashes, at eight it is four. -/

/-- The label of the matrix at an exponent and a count of rows. -/
def at_ (exponent rows : Nat) : Served [use] use := ⟨⟨matrix.key, [exponent, rows], []⟩, rfl⟩

example (counted : Key) : (serves.side [use] counted).tariff (at_ 1 1) = 2 :=
  serves.tariff_served counted (at_ 1 1)

example : Scoped layout (at_ 3 5).val.naturals := serves.scope (at_ 3 5)

-- Control: the condition does not hold of every occurrence. At one position, answer and
-- evidence it holds of one commitment at most, at any answers of the hash.
example (counted : Key) (answers : QueryImpl Hashes Id)
    (place : QueryPosition J (at_ 1 1).val) (answer : AnswerOf J (at_ 1 1).val)
    (proof : EvidenceOf J (groundsOf [use]) (at_ 1 1).val)
    (com other : ComOf J (groundsOf [use]) (at_ 1 1).val) (differ : com ≠ other) :
    ¬ ((serves.side [use] counted).valid answers ⟨at_ 1 1, com, place, answer, proof⟩ ∧
      (serves.side [use] counted).valid answers ⟨at_ 1 1, other, place, answer, proof⟩) :=
  fun both => by
    have recomputed :=
      ((serves.valid_iff counted answers (at_ 1 1) com place answer proof).mp both.1).symm.trans
        ((serves.valid_iff counted answers (at_ 1 1) other place answer proof).mp both.2)
    have presented := (serves.presented [use]).apart (a₁ := ⟨at_ 1 1, com⟩)
      (a₂ := ⟨at_ 1 1, other⟩) (congrArg (Sigma.mk (at_ 1 1)) recomputed)
    exact differ (eq_of_heq (Sigma.mk.inj_iff.mp presented).2)

-- Control: with no natural given, the sizes of the layout are out of scope: they name the exponent.
example : ¬ Scoped layout [] := fun inScope => absurd inScope.length (by decide +kernel)

example (counted : Key) : (serves.side [use] counted).tariff (at_ 3 5) = 4 :=
  serves.tariff_served counted (at_ 3 5)

/-! The same use beside the flat hash of a layer, in the two uses of the folding description: the
four laws hold at the labels that it serves there, at the setups of the two. -/

theorem keys : (uses.map (·.kind.key)).Nodup := by decide +kernel

/-- The setups of the folding's two uses. -/
abbrev two : SetupsOf J uses := Transport.Opening.Folding.setups

theorem among : (use, Val.tuple []) ∈ withSetups J two :=
  List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)

/-- The label of the matrix among the two uses. -/
def both (exponent rows : Nat) : Served uses use := ⟨⟨matrix.key, [exponent, rows], []⟩, rfl⟩

example (counted : Key) : (serves.side uses counted).Extracts := serves.side_extracts uses counted

example (counted : Key) (answers : QueryImpl Hashes Id) :
    TestsAt (lab := fun label : Served uses use => label.val) (testOf J two)
      (fixed answers) ((serves.side uses counted).valid answers) :=
  serves.tests counted two keys among holds answers (same answers)

open scoped Classical in
example (counted : Key) (count work : Nat) :
    ((serves.side uses counted).rules.game (serves.side uses counted).tariff count work
      Hashes.randomOracle ∅ (Hashed.classes (Asked 1) counted)).bounded
      (Hash.loss (Digest 1) counted 3 count work) :=
  (serves.side uses counted).bounded count work

example (counted : Key) (answers : QueryImpl Hashes Id) :
    (serves.honest uses ran counted).Runs (programsOf J two runs) (fixed answers) answers :=
  serves.runs_honest holds ran counted two keys among answers (same answers)

example (counted : Key) : (serves.side uses counted).tariff (both 3 5) = 4 :=
  serves.tariff_served counted (both 3 5)

/-! Controls. The use of the matrix's tree serves no label of a layer, so its side says nothing
there. The use of the flat hash has the tree's code at no parameters, so the tree serves it at
none. At the interpretation of a test whose formats read nothing, no use is served. Fixed functions
that answer nothing are not the theory's answers. -/

example (naturals : List Nat) (types : List GroundTy) :
    useAt? uses ⟨layer.key, naturals, types⟩ ≠ some use := fun same =>
  absurd (show matrix.key = layer.key from (Served.facts ⟨_, same⟩).1) (by decide +kernel)

example (key : Key) (profile width : Nat) (types : List TypeDecl) (layout : HashTree.Layout) :
    ¬ Serves J uses[0] key profile width types layout := fun served =>
  nomatch congrArg (·.evidence) served.coded

example (use : Use) (key : Key) (profile width : Nat) (types : List TypeDecl)
    (layout : HashTree.Layout) :
    ¬ Serves QuodLibraryTests.VectorStage.unread.interpretation use key profile width types
      layout := fun served =>
  nomatch (served.readsBack key% "word" () .empty :
    (none : Option (Unit × ByteArray)) = some ((), .empty))

example (answers : QueryImpl (TreeHash (List UInt8) (Digest 1)) Id) :
    ¬ TreeAnswers J matrix.key 1 (digestType 1) (fun _ => none) answers := by
  intro same
  have asked := same.leaf .empty
  unfold askAt at asked
  rw [ofValues_leaf (installed (types := []) holds)] at asked
  dsimp only at asked
  rw [simulateQ_map, simulateQ_perform] at asked
  cases asked

/-! The layout of a shaped kind is the layout of its length, and the sizes of a layout are in scope
where its length is. -/

example : layout? layout.length = some layout := layout_of_shape serves.shaped

example (naturals : List Nat) (two : naturals.length = 2) : ∀ layout,
    layout? ((Size.literal 3).mul (Size.two (Size.parameter 1))) = some layout →
      Scoped layout naturals := fun _ found =>
  Scoped.of_length found (by rw [two]; decide +kernel)

-- The layout of that length is one, so the law is not said of nothing.
example : (layout? ((Size.literal 3).mul (Size.two (Size.parameter 1)))).isSome = true := by
  decide +kernel

-- Control: with one natural given the length is out of scope, and so are the layout's sizes.
example : ((Size.literal 3).mul (Size.two (Size.parameter 1))).wellScoped 1 0 = false := by
  decide +kernel
example : (layout? ((Size.literal 3).mul (Size.two (Size.parameter 1)))).all
    (fun layout => !layout.depth.wellScoped 1 0 && !layout.pad.wellScoped 1 0) = true := by
  decide +kernel

/-! The keys of the two hashes of a use. -/

example (use : Key) : (leafHash use 32).key ≠ (nodeHash use 32).key := keys_apart use 32
example : (leafHash key% "send" 32).key ≠ (nodeHash key% "send" 32).key := by decide +kernel
example (use : Key) : Core.isInteraction (leafHash use 7).key = false := leaf_plain use 7
example (use : Key) : Core.isInteraction (nodeHash use 7).key = false := node_plain use 7
example : Core.isInteraction (nodeHash key% "coin" 7).key = false := by decide +kernel

-- Control: at two widths one use has one key for a leaf, so the law is at one width.
example : (leafHash key% "a" 1).key = (leafHash key% "a" 2).key := by decide +kernel

/-! The tree's port asks a leaf at its bytes and a node at its two digests, so the two are asked
apart; and fixed functions that answer by the port are the theory's answers. -/

example (bytes : ByteArray) :
    ((treePort J install.leafFound install.nodeFound).project
      ⟨leafAt J install.leafAdmitted bytes, leaf_within J install.leafAdmitted bytes⟩).val =
        .inl bytes.data.toList :=
  treePort_leaf J install.leafFound install.nodeFound install.leafAdmitted bytes

example (left right : D J 1) :
    ((treePort J install.leafFound install.nodeFound).project
      ⟨nodeAt J install.nodeAdmitted left right,
        node_within J install.nodeAdmitted left right⟩).val =
        .inr (cast (digestIs J 1) left, cast (digestIs J 1) right) :=
  treePort_node J install.leafFound install.nodeFound install.nodeAdmitted left right

-- Control: a leaf and a node are two questions of the theory's hash.
example (bytes : ByteArray) (left right : D J 1) :
    ((treePort J install.leafFound install.nodeFound).project
      ⟨leafAt J install.leafAdmitted bytes, leaf_within J install.leafAdmitted bytes⟩).val ≠
    ((treePort J install.leafFound install.nodeFound).project
      ⟨nodeAt J install.nodeAdmitted left right,
        node_within J install.nodeAdmitted left right⟩).val := by
  rw [treePort_leaf, treePort_node]
  exact Sum.inl_ne_inr

example (answers : QueryImpl Hashes Id) :
    TreeAnswers J matrix.key 1 (digestType 1) (fixed answers)
      (answersAlong (digestIs J 1) answers) :=
  TreeAnswers.ofPort J install.leafFound install.nodeFound install answers
    fun _ inside => dite_eq_left_of_eq_true (eq_true inside)

/-! ## Fixed functions that answer an operation of the interaction -/

theorem sends : admits vocabulary Core.send [] [.bool] = true := by decide +kernel

/-- The send of a Boolean, an operation of the interaction. -/
noncomputable def sent : Operation J := ⟨Core.send, [], [.bool], sends, (true, ())⟩

theorem sent_spoken : Core.isInteraction sent.declaration.key = true := by decide +kernel

open scoped Classical in
/-- The matrix's functions, and an answer at one operation. -/
noncomputable def loud (answers : QueryImpl Hashes Id) (spoken : Operation J)
    (reply : El J.carrier spoken.reply) (operation : Operation J) :
    Option (El J.carrier operation.reply) :=
  if same : spoken = operation then some (same ▸ reply) else fixed answers operation

/-- The loud functions are the theory's answers, where the operation is of the interaction. -/
theorem loud_same (answers : QueryImpl Hashes Id) (spoken : Operation J)
    (reply : El J.carrier spoken.reply)
    (is : Core.isInteraction spoken.declaration.key = true) :
    TreeAnswers J matrix.key 1 (digestType 1) (loud answers spoken reply)
      (answersAlong (digestIs J 1) answers) where
  type := (same answers).type
  leaf bytes := by
    have asked := (same answers).leaf bytes
    unfold askAt at asked ⊢
    rw [ofValues_leaf install] at asked ⊢
    dsimp only at asked ⊢
    rw [simulateQ_map, simulateQ_perform] at asked ⊢
    refine Eq.trans (congrArg (encode J.carrier _ <$> ·) ?_) asked
    refine dite_eq_right fun equal => ?_
    rw [equal] at is
    exact absurd is (by rw [show (leafAt J install.leafAdmitted bytes).declaration.key =
      (leafHash matrix.key 1).key from rfl, leaf_plain]; decide)
  node left right := by
    have asked := (same answers).node left right
    unfold askAt at asked ⊢
    rw [ofValues_node install] at asked ⊢
    dsimp only at asked ⊢
    rw [simulateQ_map, simulateQ_perform] at asked ⊢
    refine Eq.trans (congrArg (encode J.carrier _ <$> ·) ?_) asked
    refine dite_eq_right fun equal => ?_
    rw [equal] at is
    exact absurd is (by rw [show (nodeAt J install.nodeAdmitted left right).declaration.key =
      (nodeHash matrix.key 1).key from rfl, node_plain]; decide)

/-- The reply of the send. -/
noncomputable def sentReply : El J.carrier sent.reply := show El J.carrier (.tuple []) from ()

-- The loud functions answer the send, so they are not nothing at the interaction.
theorem loud_speaks (answers : QueryImpl Hashes Id) :
    ¬ ∀ operation : Operation J, Core.isInteraction operation.declaration.key = true →
      loud answers sent sentReply operation = none := fun quiet => by
  have answered := quiet sent sent_spoken
  simp [loud] at answered

-- The law of the test holds at them.
example (counted : Key) (answers : QueryImpl Hashes Id) :
    TestsAt (lab := fun label : Served [use] use => label.val) (testOf J setups)
      (loud answers sent sentReply) ((serves.side [use] counted).valid answers) :=
  serves.tests counted setups apart inside holds answers
    (loud_same answers sent sentReply sent_spoken)

-- Control: at them no programs are the programs of a deployment, since they answer the
-- interaction.
example (answers : QueryImpl Hashes Id)
    (programs : Programs J (groundsOf [use]) (keptOf [use] runs))
    (prover : Opening.Prover Hashes (ComOf J (groundsOf [use])) (SentOf J (groundsOf [use]))
      (QueryPosition J) (EvidenceOf J (groundsOf [use])))
    (keptAs : ∀ label, (groundsOf [use]).serves label = true → prover.Kept label →
      KeptOf J (keptOf [use] runs) label) :
    ¬ Commits J (groundsOf [use]) programs prover keptAs (loud answers sent sentReply) answers :=
  fun commits => loud_speaks answers commits.quiet

-- With nothing at the interaction they are the theory's answers still, and the send is silent.
example (answers : QueryImpl Hashes Id) :
    TreeAnswers J matrix.key 1 (digestType 1) (quieted (loud answers sent sentReply))
        (answersAlong (digestIs J 1) answers) ∧
      loud answers sent sentReply sent = some sentReply ∧
      quieted (loud answers sent sentReply) sent = none :=
  ⟨quieted_same (loud_same answers sent sentReply sent_spoken), by simp [loud],
    by simp [quieted, sent_spoken]⟩

-- The handler that settles is the same at both.
example (answers : QueryImpl Hashes Id) :
    settling J (quieted (loud answers sent sentReply)) = settling J (loud answers sent sentReply) :=
  settling_quieted _

-- The hash of a leaf, asked at bytes, has one answer at both.
example (answers : QueryImpl Hashes Id) (bytes : ByteArray) :
    simulateQ (fixedAll J (quieted (loud answers sent sentReply)))
        (askAt J (leafHash matrix.key 1).key [.bytes bytes]) =
      simulateQ (fixedAll J (loud answers sent sentReply))
        (askAt J (leafHash matrix.key 1).key [.bytes bytes]) :=
  ask_quieted _ _ _ (leaf_plain matrix.key 1)

-- At the matrix's functions, which are nothing at the interaction, the handler that settles
-- gives the hash of a leaf its answer.
example (answers : QueryImpl Hashes Id) (bytes : ByteArray) :
    simulateQ (settling J (fixed answers)) (askAt J (leafHash matrix.key 1).key [.bytes bytes]) =
      pure (encode J.carrier (digestType 1)
        (answersAlong (digestIs J 1) answers (.inl bytes.data.toList))) :=
  settling_of_fixed (quiet answers) _ _ ((same answers).leaf bytes)

-- Control: functions that answer nothing, with nothing at the interaction, are not the theory's.
example (answers : QueryImpl (TreeHash (List UInt8) (Digest 1)) Id) :
    ¬ TreeAnswers J matrix.key 1 (digestType 1) (quieted fun _ => none) answers := by
  intro same
  have asked := same.leaf .empty
  unfold askAt at asked
  rw [ofValues_leaf install] at asked
  dsimp only at asked
  rw [simulateQ_map, simulateQ_perform] at asked
  have nothing : ∀ operation : Operation J,
      quieted (I := J) (fun _ => none) operation = none := fun operation => by
    unfold quieted; split <;> rfl
  change Option.map _ (quieted (I := J) (fun _ => none) _) = _ at asked
  rw [nothing] at asked
  cases asked

end

end QuodLibraryTests.HashTree.Matrix
