module

public import QuodLibraryTests.Transport.Opening.Folding.Shares
public import QuodLibrary.HashTree.Programs
public import QuodLibrary.HashTree.Asked
public import QuodLibraryTests.Support.VectorStage

/-! The tree at every label, at the matrix of the folding description: a kind with two naturals, an
exponent and a count of rows. The use of the matrix's tree, alone, serves every label of the kind
(`serves`). At fixed functions that answer the two hashes by the tree's port (`fixed`), which are
the theory's answers at a digest of one byte (`same`), the four laws hold at every list of
naturals: the test that the code gives decides the condition of an occurrence, the game of the
commitment is bounded by the loss of the hash, the theory's prover opens the rules, and the two
programs that the code gives are that prover. The tariff of an opening is one more than the depth
at the label's naturals.

The sizes of the layout are in scope at every served label, from the vocabulary's check alone.
The keys of the two hashes are two and neither is of the interaction, at every use and width.

Fixed functions that answer the send of a Boolean beside the two hashes (`loud`) are the theory's
answers too (`loud_same`): the test's law holds at them, and so do the theory's answers at those
functions with nothing at the interaction (`quieted`), at which the handler that settles is the
same and the hash of a leaf has one answer.

Controls: beside the flat hash of a layer the tree's use is not alone; the tree serves the use of
the flat hash at no key, profile, width, types or layout; it serves no use at an interpretation
whose formats read nothing; fixed functions that answer nothing are not the theory's answers; with
no natural given the sizes of the layout are out of scope, and so they are at a layout whose
length names a natural that is not given; at two widths one use has one key for a leaf; the loud
functions are not nothing at the interaction, and the law of the two programs is false at
them. -/

namespace QuodLibraryTests.HashTree.Matrix

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.HashTree
open QuodLibraryTests.Transport.Opening.Folding
open QuodLibrary.HashTree.Serves (Family treeAnswers)

@[expose] public section

/-- The use of the matrix's tree. -/
def use : Use := ⟨matrix, HashTree.code matrix.key 0 1 [] matrix layout⟩

/-- The use of the matrix's tree serves the labels of its kind. -/
theorem serves : Serves J use matrix.key 0 1 [] layout where
  declared := by decide +kernel
  shaped := (Option.some_get _).symm
  coded := rfl
  readsBack := SuppliedType.formats_readsBack [] 0

theorem holds : vocabulary.holds (space matrix.key 1 []) = true := by decide +kernel

def setups : SetupsOf J [use] := ((), ())

theorem apart : ([use].map (·.kind.key)).Nodup := List.nodup_singleton _

theorem inside : (use, Val.tuple []) ∈ withSetups J setups := List.mem_singleton.mpr rfl

theorem install : TreeInstallation J matrix.key 1 := installed (types := []) holds

/-- The fixed functions of answers of the hashes. -/
noncomputable def fixed (answers : QueryImpl (Family 1) Id) (operation : Operation J) :
    Option (El J.carrier operation.reply) :=
  portAnswers J install.leafFound install.nodeFound (treeAnswers answers) operation

theorem same (answers : QueryImpl (Family 1) Id) :
    TreeAnswers J matrix.key 1 (digestType 1) (fixed answers)
      (answersAlong (digestIs J 1) (treeAnswers answers)) :=
  portAnswers_same J install.leafFound install.nodeFound install _

theorem quiet (answers : QueryImpl (Family 1) Id) (operation : Operation J)
    (is : Core.isInteraction operation.declaration.key = true) : fixed answers operation = none :=
  portAnswers_quiet J install.leafFound install.nodeFound _ operation is

open scoped Classical in
example (answers : QueryImpl (Family 1) Id) :
    Tests J (groundsOf [use]) (testOf J setups) (fixed answers)
      (serves.valid (alone_single use) answers) :=
  serves.tests (alone_single use) setups apart inside holds answers (same answers)

-- The bound of the commitment's game, at every count of openings and of hashes.
example (counted : Key) (count work : Nat) :=
  serves.bounded (alone_single use) counted count work

example : Opening.Opens (sentRules J (groundsOf_only J [use]) (serves.rules (alone_single use)))
    (serves.prover (alone_single use)) :=
  serves.opens (alone_single use)

example (answers : QueryImpl (Family 1) Id) :
    Commits J (groundsOf [use]) (programsOf J setups) (serves.prover (alone_single use))
      (serves.keptAs (alone_single use)) (fixed answers) answers :=
  serves.commits (alone_single use) holds setups apart inside answers
    (same answers) (quiet answers)

/-! The depth of the tree is that of the label's naturals: at two columns the tariff of an opening
is two hashes, at eight it is four. -/

/-- The label of the matrix at an exponent and a count of rows. -/
def at_ (exponent rows : Nat) : Served [use] use := ⟨⟨matrix.key, [exponent, rows], []⟩, rfl⟩

example : serves.tariff (alone_single use) (at_ 1 1).val = 2 :=
  serves.tariff_served (alone_single use) (at_ 1 1)

example : Scoped layout (at_ 3 5).val.naturals := serves.scope (at_ 3 5)

-- Control: with no natural given, the sizes of the layout are out of scope: they name the exponent.
example : ¬ Scoped layout [] := fun inScope => absurd inScope.length (by decide +kernel)

example : serves.tariff (alone_single use) (at_ 3 5).val = 4 :=
  serves.tariff_served (alone_single use) (at_ 3 5)

/-! Controls. Beside the flat hash of a layer the tree's use is not alone, so the laws of this use
alone say nothing of the folding's two uses together. The use of the flat hash has the tree's code
at no parameters, so the tree serves it at none. At the interpretation of a test whose formats read
nothing, no use is served. Fixed functions that answer nothing are not the theory's answers. -/

example : ¬ Alone uses use := fun alone =>
  absurd (congrArg (·.kind.key) (alone ⟨layer.key, [1], []⟩ uses[0] rfl)) (by decide +kernel)

example (key : Key) (profile width : Nat) (types : List TypeDecl) (layout : HashTree.Layout) :
    ¬ Serves J uses[0] key profile width types layout := fun served =>
  nomatch congrArg (·.evidence) served.coded

example (use : Use) (key : Key) (profile width : Nat) (types : List TypeDecl)
    (layout : HashTree.Layout) :
    ¬ Serves QuodLibraryTests.VectorStage.library.interpretation use key profile width types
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

example (answers : QueryImpl (Family 1) Id) :
    TreeAnswers J matrix.key 1 (digestType 1) (fixed answers)
      (answersAlong (digestIs J 1) (treeAnswers answers)) :=
  TreeAnswers.ofPort J install.leafFound install.nodeFound install (treeAnswers answers)
    fun _ inside => dite_eq_left_of_eq_true (eq_true inside)

/-! ## Fixed functions that answer an operation of the interaction -/

theorem sends : admits vocabulary Core.send [] [.bool] = true := by decide +kernel

/-- The send of a Boolean, an operation of the interaction. -/
noncomputable def sent : Operation J := ⟨Core.send, [], [.bool], sends, (true, ())⟩

theorem sent_spoken : Core.isInteraction sent.declaration.key = true := by decide +kernel

open scoped Classical in
/-- The matrix's functions, and an answer at one operation. -/
noncomputable def loud (answers : QueryImpl (Family 1) Id) (spoken : Operation J)
    (reply : El J.carrier spoken.reply) (operation : Operation J) :
    Option (El J.carrier operation.reply) :=
  if same : spoken = operation then some (same ▸ reply) else fixed answers operation

/-- The loud functions are the theory's answers, where the operation is of the interaction. -/
theorem loud_same (answers : QueryImpl (Family 1) Id) (spoken : Operation J)
    (reply : El J.carrier spoken.reply)
    (is : Core.isInteraction spoken.declaration.key = true) :
    TreeAnswers J matrix.key 1 (digestType 1) (loud answers spoken reply)
      (answersAlong (digestIs J 1) (treeAnswers answers)) where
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
theorem loud_speaks (answers : QueryImpl (Family 1) Id) :
    ¬ ∀ operation : Operation J, Core.isInteraction operation.declaration.key = true →
      loud answers sent sentReply operation = none := fun quiet => by
  have answered := quiet sent sent_spoken
  simp [loud] at answered

-- The law of the test holds at them.
open scoped Classical in
example (answers : QueryImpl (Family 1) Id) :
    Tests J (groundsOf [use]) (testOf J setups) (loud answers sent sentReply)
      (serves.valid (alone_single use) answers) :=
  serves.tests (alone_single use) setups apart inside holds answers
    (loud_same answers sent sentReply sent_spoken)

-- Control: the law of the two programs is false at them, since they answer the interaction.
example (answers : QueryImpl (Family 1) Id) :
    ¬ Commits J (groundsOf [use]) (programsOf J setups) (serves.prover (alone_single use))
      (serves.keptAs (alone_single use)) (loud answers sent sentReply) answers :=
  fun commits => loud_speaks answers commits.quiet

-- With nothing at the interaction they are the theory's answers still, and the send is silent.
example (answers : QueryImpl (Family 1) Id) :
    TreeAnswers J matrix.key 1 (digestType 1) (quieted (loud answers sent sentReply))
        (answersAlong (digestIs J 1) (treeAnswers answers)) ∧
      loud answers sent sentReply sent = some sentReply ∧
      quieted (loud answers sent sentReply) sent = none :=
  ⟨quieted_same install (loud_same answers sent sentReply sent_spoken), by simp [loud],
    by simp [quieted, sent_spoken]⟩

-- The handler that settles is the same at both.
example (answers : QueryImpl (Family 1) Id) :
    settling J (quieted (loud answers sent sentReply)) = settling J (loud answers sent sentReply) :=
  settling_quieted _

-- The hash of a leaf, asked at bytes, has one answer at both.
example (answers : QueryImpl (Family 1) Id) (bytes : ByteArray) :
    simulateQ (fixedAll J (quieted (loud answers sent sentReply)))
        (askAt J (leafHash matrix.key 1).key [.bytes bytes]) =
      simulateQ (fixedAll J (loud answers sent sentReply))
        (askAt J (leafHash matrix.key 1).key [.bytes bytes]) :=
  ask_quieted _ _ _ _ (ofValues_leaf install bytes) (leaf_plain matrix.key 1)

-- At the matrix's functions, which are nothing at the interaction, the handler that settles
-- gives the hash of a leaf its answer.
example (answers : QueryImpl (Family 1) Id) (bytes : ByteArray) :
    simulateQ (settling J (fixed answers)) (askAt J (leafHash matrix.key 1).key [.bytes bytes]) =
      pure (encode J.carrier (digestType 1)
        (answersAlong (digestIs J 1) (treeAnswers answers) (.inl bytes.data.toList))) :=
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
