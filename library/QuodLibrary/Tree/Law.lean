module

public import QuodLibrary.Tree.Spec
public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Theory.Provider.Tree
public import Demonstrandum.Semantics.Value
public import Demonstrandum.Semantics.Steps
public import Demonstrandum.Semantics.Branch
public import Demonstrandum.Semantics.Binders.Rules
public import Demonstrandum.Bridge.World.Units
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Semantics.Format

/-!
# The law of the check of a path

The theory of the check of a path in code is the theory's path from a leaf to the root
(`Demonstrandum.pathRoot`), whose queries of the hash are performed as the unit's two
operations (`treeAnswer`): a leaf at its bytes, a node at its two children.

The law (`pathCheck_meaning`) is stated at an installation of the unit (`TreeInstallation`),
where the unit's vocabulary holds, its operations are admitted and its functions have their
meanings; a valid library that holds the unit is one (`TreeInstallation.ofLibrary`). At a
depth, a root and an opening of a position, a leaf and siblings from the leaf up, the check's
meaning is, where the position is below two to the depth, the theory's path from the bytes of
the leaf in the format of the profile and the siblings reversed, compared with the root by
bytes; and otherwise false, with nothing asked. A value is read in its universal form: a
digest is the sequence of its bytes.

The proof reads the theory's path, at a position below two to the number of siblings, as a
climb from the leaf, one level at a time, the level's bit ordering the node's sides
(`pathRoot_reverse`). The check's code is written with binders (`pathCode`), and its law is
proved on the run of that code by the rules of the run: a round of the check's loop is one level
of the climb (`climbCode_run`), the loop over the siblings is the rounds of that level over
their list (`Quod.Datum.Binders.Code.run_loop_over`), and those rounds are the climb
(`roundsOver_climb`). The law at a typed opening (`pathCheck_law`) is the run's, by adequacy of
the code; the law at an opening in the universal form (`pathCheck_meaning`) is that law at the
opening written.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

/-- The ground type of a digest. -/
abbrev digestType (width : Nat) : GroundTy := (digest width).eval [] [] []

/-- The bytes of a digest, in order. -/
def bytesOf {carrier : Carriers} {width : Nat} (value : El carrier (digestType width)) :
    List Nat :=
  digestBytes value

/-- An opening in the universal form: the position, the leaf and the siblings from the leaf
up. -/
def openingValue {carrier : Carriers} {width : Nat} (position : Nat) (leaf : Val carrier)
    (siblings : List (El carrier (digestType width))) : Val carrier :=
  .tuple [.nat position, leaf, .sequence (siblings.map (encode carrier _)).toArray]

/-! ## The theory's path as a climb from the leaf -/

section Climb

variable {Leaf Digest : Type}

/-- The climb from a digest at a level: at each sibling, the node of the digest computed and the
sibling, in the order that the bit of the position at that level says. -/
def climb (position : Nat) : Nat → List Digest → Digest →
    OracleComp (TreeHash Leaf Digest) Digest
  | _, [], computed => pure computed
  | level, sibling :: rest, computed =>
    (if position.testBit level then hashNode sibling computed else hashNode computed sibling) >>=
      climb position (level + 1) rest

theorem climb_append (position level : Nat) (lower : List Digest) (top : Digest)
    (computed : Digest) :
    climb (Leaf := Leaf) position level (lower ++ [top]) computed =
      climb position level lower computed >>= fun below =>
        if position.testBit (level + lower.length) then hashNode top below
        else hashNode below top := by
  induction lower generalizing level computed with
  | nil => simp [climb]
  | cons sibling rest ih =>
    simp only [List.cons_append, climb, bind_assoc, List.length_cons]
    congr 1
    funext below
    rw [ih, show level + 1 + rest.length = level + (rest.length + 1) by omega]

/-- The climb reads the position only at the bits of its levels. -/
theorem climb_bits (position other level : Nat) (siblings : List Digest) (computed : Digest)
    (same : ∀ index, index < siblings.length →
      position.testBit (level + index) = other.testBit (level + index)) :
    climb (Leaf := Leaf) position level siblings computed =
      climb other level siblings computed := by
  induction siblings generalizing level computed with
  | nil => rfl
  | cons sibling rest ih =>
    simp only [climb]
    rw [show position.testBit level = other.testBit level from by
      simpa using same 0 (by simp)]
    congr 1
    funext below
    exact ih (level + 1) below fun index below' => by
      simpa [Nat.add_assoc, Nat.add_comm 1 index] using
        same (index + 1) (by simp; omega)

/-- **The theory's path from the root down is the climb from the leaf up**, at a position below
two to the number of siblings. -/
theorem pathRoot_reverse (leaf : Leaf) (siblings : List Digest) (position : Nat)
    (inside : position < 2 ^ siblings.length) :
    pathRoot leaf siblings.reverse position =
      hashLeaf leaf >>= climb position 0 siblings := by
  induction siblings using List.reverseRecOn generalizing position with
  | nil => simp [pathRoot, climb]
  | append_singleton lower top ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, pathRoot,
      List.length_reverse]
    simp only [List.length_append, List.length_singleton, Nat.pow_succ] at inside
    by_cases low : position < 2 ^ lower.length
    · simp only [low, ↓reduceIte]
      rw [ih position low, bind_assoc]
      congr 1
      funext computed
      rw [climb_append, Nat.zero_add, Nat.testBit_lt_two_pow low]
      rfl
    · simp only [low, ↓reduceIte]
      have split : position = 2 ^ lower.length + (position - 2 ^ lower.length) := by omega
      rw [ih (position - 2 ^ lower.length) (by omega), bind_assoc]
      congr 1
      funext computed
      rw [climb_append, Nat.zero_add]
      have top : position.testBit lower.length = true := by
        rw [split, Nat.testBit_two_pow_add_eq,
          Nat.testBit_lt_two_pow (show position - 2 ^ lower.length < 2 ^ lower.length by omega)]
        rfl
      simp only [top, ↓reduceIte]
      rw [climb_bits (position - 2 ^ lower.length) position 0 lower computed
        fun index below => by
          rw [split, Nat.zero_add, Nat.testBit_two_pow_add_gt below]
          congr 1
          omega]

end Climb

section Answer

variable {v : Vocabulary} (I : Interpretation v) {width : Nat}
  (leafAdmitted : admits v (leafHash width) [] [] = true)
  (nodeAdmitted : admits v (nodeHash width) [] [] = true)

/-- The hash of a leaf asked at bytes, as an operation of the unit. -/
def leafAt (bytes : ByteArray) : Operation I :=
  ⟨leafHash width, [], [], leafAdmitted, (bytes, ())⟩

/-- The hash of a node asked at two children, as an operation of the unit. -/
def nodeAt (left right : El I.carrier (digestType width)) : Operation I :=
  ⟨nodeHash width, [], [], nodeAdmitted, (left, right, ())⟩

/-- The theory's hash of the tree answered by the unit's operations, performed. -/
def treeAnswer : QueryImpl (TreeHash ByteArray (El I.carrier (digestType width))) (Process I) :=
  ⟨fun
    | .inl bytes => perform (leafAt I leafAdmitted bytes)
    | .inr (left, right) => perform (nodeAt I nodeAdmitted left right)⟩

/-- What the law says the check of a path gives: where the position is below two to the depth,
the theory's path from the bytes of the leaf and the siblings reversed, under the unit's
operations, compared with the root by bytes; otherwise false. -/
def pathTheory (profile depth : Nat) (leaf : GroundTy) (value : El I.carrier leaf)
    (position : Nat) (siblings : List (El I.carrier (digestType width)))
    (root : El I.carrier (digestType width)) : Process I (Val I.carrier) :=
  if position < 2 ^ depth then
    (fun computed => Val.bool (decide (bytesOf computed = bytesOf root))) <$>
      simulateQ (treeAnswer I leafAdmitted nodeAdmitted)
        (pathRoot ⟨(writeValue I.formats profile leaf value).toArray⟩ siblings.reverse position)
  else pure (.bool false)

end Answer

/-! ## The functions at a library that holds the unit -/

/-- What an installation of the unit gives the check: the unit's vocabulary holds in the
interpretation's, its two operations are admitted at no static value, and its functions have
their meanings. -/
structure TreeInstallation {v : Vocabulary} (I : Interpretation v) (width : Nat) : Prop where
  holds : v.holds (vocabulary width) = true
  leafAdmitted : admits v (leafHash width) [] [] = true
  nodeAdmitted : admits v (nodeHash width) [] [] = true
  inside : ∀ position depth : Nat, I.apply inside.key ⟨[], []⟩ [.nat position, .nat depth] =
    .ok (.bool (decide (position < 2 ^ depth)))
  bit : ∀ position level : Nat, I.apply bit.key ⟨[], []⟩ [.nat position, .nat level] =
    .ok (.bool (position.testBit level))
  same : ∀ left right : El I.carrier (digestType width),
    I.apply (same width).key ⟨[], []⟩ [encode I.carrier _ left, encode I.carrier _ right] =
      .ok (.bool (decide (bytesOf left = bytesOf right)))

/-- **The installation at a library that holds the unit**, with whatever readers of deployments
the library ships it with (none, as `entry`, or the provider's, as `entryWithReader`): a valid
library whose vocabulary holds the unit's and admits its two operations. -/
theorem TreeInstallation.ofLibrary {v : Vocabulary} {width : Nat} (library : Library v)
    {readers : List DeploymentReader}
    (valid : Ownership.valid v library.declarations = true)
    (supplied : { entry library.carrier width with deploymentReaders := readers } ∈
      library.units)
    (holds : v.holds (vocabulary width) = true)
    (leafAdmitted : admits v (leafHash width) [] [] = true)
    (nodeAdmitted : admits v (nodeHash width) [] [] = true) :
    TreeInstallation library.interpretation width where
  holds := holds
  leafAdmitted := leafAdmitted
  nodeAdmitted := nodeAdmitted
  inside position depth :=
    (library.apply_of_valid valid supplied (key := QuodLibrary.Tree.inside.key)
      (found := ⟨QuodLibrary.Tree.inside,
      (entry library.carrier width).functions.2.2.1⟩) rfl (by decide) _ _).trans rfl
  bit position level :=
    (library.apply_of_valid valid supplied (key := QuodLibrary.Tree.bit.key)
      (found := ⟨QuodLibrary.Tree.bit,
      (entry library.carrier width).functions.1⟩) rfl (by decide) _ _).trans rfl
  same left right := by
    refine (library.apply_of_valid valid supplied (key := (QuodLibrary.Tree.same width).key)
      (found := ⟨QuodLibrary.Tree.same width,
      (entry library.carrier width).functions.2.1⟩) rfl
      (by exact (by decide : (QuodLibrary.Tree.same 0).key ∉ typedCore.map (·.key))) _ _).trans
      ?_
    unfold FunctionMeaning.call
    split
    · rename_i fits
      have decoded : decodeAll library.carrier
          (Ty.evalAll ((Statics.declared ⟨[], []⟩ (QuodLibrary.Tree.same width).statics
              fits).values.naturals)
            ((Statics.declared ⟨[], []⟩ (QuodLibrary.Tree.same width).statics
              fits).values.families) []
            (QuodLibrary.Tree.same width).parameters)
          [encode library.carrier _ left, encode library.carrier _ right] =
            some (left, right, ()) :=
        decodeAll_encodeAll library.carrier [digestType width, digestType width]
          (left, right, ())
      dsimp only
      erw [decoded]
      rfl
    · rename_i apart
      exact absurd rfl apart

/-! ## The steps of the check -/

section Steps

variable {v : Vocabulary} (I : Interpretation v) {width : Nat}

variable {I} (install : TreeInstallation I width)
include install

/-- The hash of a leaf at bytes, read off the code's values, is the unit's operation. -/
theorem ofValues_leaf (bytes : ByteArray) :
    Operation.ofValues I (leafHash width).key [] [] [.bytes bytes] =
      .ok (leafAt I install.leafAdmitted bytes) := by
  have inUnit : (vocabulary width).operationInScope? (leafHash width).key =
      some (leafHash width) := rfl
  unfold Operation.ofValues
  rw [Vocabulary.operationInScope?_of_holds install.holds inUnit]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true install.leafAdmitted)]
  rfl

/-- The hash of a node at two digests, read off the code's values, is the unit's operation. -/
theorem ofValues_node (left right : El I.carrier (digestType width)) :
    Operation.ofValues I (nodeHash width).key [] []
        [encode I.carrier _ left, encode I.carrier _ right] =
      .ok (nodeAt I install.nodeAdmitted left right) := by
  have inUnit : (vocabulary width).operationInScope? (nodeHash width).key =
      some (nodeHash width) := rfl
  unfold Operation.ofValues
  rw [Vocabulary.operationInScope?_of_holds install.holds inUnit]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true install.nodeAdmitted)]
  have decoded : decodeAll I.carrier [digestType width, digestType width]
      [encode I.carrier _ left, encode I.carrier _ right] = some (left, right, ()) :=
    decodeAll_encodeAll I.carrier [digestType width, digestType width] (left, right, ())
  erw [decoded]
  rfl

/-- One level of the climb: the node of the digest computed and the sibling, in the order that
the bit of the position at the level says. -/
def climbStep (nodeAdmitted : admits v (nodeHash width) [] [] = true) (position level : Nat)
    (sibling computed : El I.carrier (digestType width)) :
    Process I (El I.carrier (digestType width) × Unit) :=
  (if position.testBit level then perform (nodeAt I nodeAdmitted sibling computed)
    else perform (nodeAt I nodeAdmitted computed sibling)) >>= fun reply => pure (reply, ())

/-- **The rounds of the levels of the climb over the siblings are the climb**, under the unit's
operations. -/
theorem roundsOver_climb (position : Nat) (siblings : List (El I.carrier (digestType width))) :
    ∀ (level : Nat) (computed : El I.carrier (digestType width)),
      Prod.fst <$> roundsOver (climbStep install.nodeAdmitted position) level siblings
          computed =
        simulateQ (treeAnswer I install.leafAdmitted install.nodeAdmitted)
          (climb position level siblings computed) := by
  induction siblings with
  | nil =>
    intro level computed
    simp [roundsOver, climb]
  | cons sibling rest ih =>
    intro level computed
    simp only [roundsOver, climb, climbStep, simulateQ_bind, map_bind, bind_assoc, pure_bind,
      Functor.map_map]
    cases position.testBit level <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hashNode, simulateQ_spec_query] <;>
      refine bind_congr fun reply => ?_ <;>
      exact ih _ _

/-- One round of the climb, from its code: the level of the climb at the round, and the digest
it gives with no item. -/
theorem climbCode_run (environment : Environment I) (naturals : List Nat)
    (position level after : Nat) (indices : List Nat)
    (computed sibling : El I.carrier (digestType width)) :
    (climbCode width (.nat position) (encode I.carrier _ computed)
        (encode I.carrier _ sibling)).run I environment naturals (level :: after :: indices) =
      climbStep install.nodeAdmitted position level sibling computed >>= fun result =>
        pure (.tuple [encode I.carrier (digestType width) result.1, Val.tuple []]) := by
  unfold climbCode climbStep
  simp only [Binders.Code.run_ret, Binders.Code.run_compute, Binders.Code.run_op,
    Binders.Code.run_branch, Binders.Expression.value, orEnd, List.mapM_nil, List.map_nil,
    exceptBind_ok, except_pure_ok, except_map_ok, pure_bind, bind_pure,
    strict_index naturals (level :: after :: indices) 0 level rfl, noStatics,
    install.bit]
  cases position.testBit level <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      Binders.performAt_noStatics environment naturals _ _ _ _ (ofValues_node install _ _),
      bind_assoc, bind_map_left, pure_bind] <;>
    rfl

end Steps

/-! ## An opening, typed -/

/-- The ground type of an opening at a type of leaf and a depth: the position, the leaf and the
siblings from the leaf up. -/
abbrev openingGround (width : Nat) (leaf : GroundTy) (depth : Nat) : GroundTy :=
  .tuple [.nat, leaf, .sequence depth fun _ => digestType width]

section Opening

variable {v : Vocabulary} {I : Interpretation v} {width : Nat} {leaf : GroundTy} {depth : Nat}

/-- The position of an opening. -/
def positionOf (opening : El I.carrier (openingGround width leaf depth)) : Nat :=
  natOf (firstOf (itemsOf opening))

/-- The leaf of an opening. -/
def leafOf (opening : El I.carrier (openingGround width leaf depth)) : El I.carrier leaf :=
  firstOf (restOf (itemsOf opening))

/-- The siblings of an opening, from the leaf up. -/
def siblingsOf (opening : El I.carrier (openingGround width leaf depth)) :
    El I.carrier (.sequence depth fun _ => digestType width) :=
  firstOf (restOf (restOf (itemsOf opening)))

/-- The depth at the check's one natural. -/
theorem depthSize_sized (depth : Nat) (indices : List Nat) :
    sized [depth] indices depthSize = .ok depth := by
  simp [sized_eq, depthSize, Size.wellScoped_parameter, Size.eval_parameter]

variable (install : TreeInstallation I width) (environment : Environment I)
include install

/-- **The run of the code of the check of a path**, at a typed root and a typed opening of the
check's depth, where the environment's one family is the opening's type of leaf at no argument,
is what the theory's path gives. The loop is read by its rule, the operations by the unit's
operations at their values. -/
theorem pathCode_run (profile : Nat) (indices : List Nat)
    (opening : El I.carrier (openingGround width leaf depth))
    (root : El I.carrier (digestType width))
    (families : environment.families.getD 0 (fun _ => .tuple []) [] = leaf) :
    (pathCode profile width (encode I.carrier (digestType width) root)
        (encode I.carrier (openingGround width leaf depth) opening)).run I environment [depth]
        indices =
      pathTheory I install.leafAdmitted install.nodeAdmitted profile depth leaf (leafOf opening)
        (positionOf opening) (List.ofFn (itemAt (siblingsOf opening))) root := by
  unfold pathCode pathTheory positionOf
  simp only [Binders.Code.run_ret, Binders.Code.run_compute, Binders.Code.run_op,
    Binders.Code.run_branch, Binders.Expression.value, Binders.projectAt, inScope, orEnd,
    List.mapM_cons, List.mapM_nil, List.map_nil, List.map_cons, sized_literal, except_bind_ok,
    exceptBind_ok, except_pure_ok, except_map_ok, pure_bind, bind_pure, List.getElem?_cons_zero,
    List.getElem?_cons_succ, encode_nat, encode_tuple, encodeAll_cons, encodeAll_nil,
    strict_parameter [depth] indices 0 depth rfl, noStatics, install.inside]
  by_cases within : natOf (firstOf (itemsOf opening)) < 2 ^ depth
  · simp only [pure_bind, within, decide_true, ↓reduceIte, leafType,
      apply_formatWrite_parameter I profile [depth] environment.families indices 0 leaf families,
      Binders.performAt_noStatics environment [depth] _ _ _ _ (ofValues_leaf install _),
      bind_map_left]
    rw [pathRoot_reverse _ _ _ (by rw [List.length_ofFn]; exact within), simulateQ_bind]
    simp only [hashLeaf, simulateQ_spec_query, map_bind]
    refine bind_congr fun (reply : El I.carrier (digestType width)) => ?_
    refine (Binders.Code.run_loop_over environment [depth] (encode I.carrier (digestType width))
      (fun _ : Unit => Val.tuple []) _ _ _ _ _ _ indices depth (depthSize_sized depth indices)
      (siblingsOf opening) (climbStep install.nodeAdmitted (natOf (firstOf (itemsOf opening))))
      (fun round carried => by
        simp only [Binders.Round.run_item, Binders.Round.run_code]
        exact climbCode_run install environment [depth] _ round.val _ indices carried _)
      reply).trans ?_
    rw [← roundsOver_climb install]
    simp only [Binders.Code.run_ret, Binders.Code.run_compute, Binders.Expression.value,
      Binders.projectAt, inScope, orEnd, List.mapM_nil, List.map_nil, exceptBind_ok, except_pure_ok,
      pure_bind, bind_pure, List.getElem?_cons_zero, install.same]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  · simp only [within, decide_false, ↓reduceIte]
    rfl

/-- **The law of the check of a path at a typed opening**: the interpreter at the check's body
is what the theory's path gives, by adequacy of the code. -/
theorem pathCheck_law (profile : Nat) (indices : List Nat)
    (opening : El I.carrier (openingGround width leaf depth))
    (root : El I.carrier (digestType width))
    (families : environment.families.getD 0 (fun _ => .tuple []) [] = leaf) :
    evalBody I environment [depth] (pathCheck profile width).body indices
        [encode I.carrier _ opening, encode I.carrier _ root] =
      pathTheory I install.leafAdmitted install.nodeAdmitted profile depth leaf (leafOf opening)
        (positionOf opening) (List.ofFn (itemAt (siblingsOf opening))) root :=
  (Binders.Code.adequate_body I environment [depth]
    (values := [encode I.carrier _ opening, encode I.carrier _ root])
    (by repeat (first | intro _ | exact rfl | constructor)) indices).trans
    (pathCode_run install environment profile indices opening root families)

end Opening

/-- **The law of the check of a path.** At an installation of the tree's unit, at a type of
leaf, a root and an opening whose siblings are as many as the depth, the meaning of the check of
a path is what the theory's path gives (`pathTheory`): where the position is below two to the
depth, the theory's path from the bytes of the leaf and the siblings reversed, under the unit's
operations, compared with the root; otherwise false, with nothing asked. -/
theorem pathCheck_meaning {v : Vocabulary} {I : Interpretation v} {width : Nat}
    (install : TreeInstallation I width) (profile : Nat) (leaf : Ty)
    (value : El I.carrier (leaf.eval [] [] [])) (position : Nat)
    (siblings : List (El I.carrier (digestType width))) (root : El I.carrier (digestType width)) :
    meaning I (pathCheckAt profile width leaf) [siblings.length]
        [encode I.carrier _ root, openingValue position (encode I.carrier _ value) siblings] =
      pathTheory I install.leafAdmitted install.nodeAdmitted profile siblings.length
        (leaf.eval [] [] []) value position siblings root := by
  unfold pathCheckAt
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_cons, List.map_nil]
  unfold eval
  have cond : (v.holds (pathCheck profile width).vocabulary &&
      [siblings.length].length == (pathCheck profile width).signature.naturals &&
      [encode I.carrier _ root, openingValue position (encode I.carrier _ value) siblings].length ==
        (pathCheck profile width).signature.parameters.length) = true := by
    simp [pathCheck, install.holds]
  simp only [cond, ↓reduceIte]
  let opening : El I.carrier (openingGround width (leaf.eval [] [] []) siblings.length) :=
    (position, value, (fun level => siblings[level]), ())
  have written : openingValue position (encode I.carrier _ value) siblings =
      encode I.carrier _ opening := by
    have listed : (List.ofFn fun level : Fin siblings.length =>
        encode I.carrier (digestType width) siblings[level]) =
        siblings.map (encode I.carrier _) := by
      apply List.ext_getElem <;> simp
    simp only [opening, encode, encodeAll, openingValue, ← List.toArray_ofFn, listed]
  have listed : List.ofFn (itemAt (siblingsOf opening)) = siblings := by
    apply List.ext_getElem <;> simp [opening, siblingsOf, itemAt, itemsOf, restOf, firstOf]
  have law := pathCheck_law install ⟨[Ty.family [] [] [] leaf], [], []⟩ profile [] opening root rfl
  rw [listed] at law
  rw [written]
  exact law

/-! ## The unit's types, evaluated -/

/-- The ground type of a digest, at any static values. -/
theorem digest_eval (width : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (digest width).eval naturals families indices = digestType width := by
  simp only [digestType, digest, Ty.eval, Size.eval_literal]
  rw [Size.eval_literal, Size.eval_literal]

/-- A ground sequence at two equal lengths whose items are equal at each position. -/
theorem groundSequence_congr {length length' : Nat} {item : Fin length → GroundTy}
    {item' : Fin length' → GroundTy} (equal : length = length')
    (items : ∀ (position : Nat) (below : position < length),
      item ⟨position, below⟩ = item' ⟨position, equal ▸ below⟩) :
    GroundTy.sequence length item = GroundTy.sequence length' item' := by
  subst equal
  exact congrArg _ (funext fun position => items position.val position.isLt)

/-- The type of an opening heard, evaluated: the position, the item and the digests of the
siblings. -/
theorem openedType_eval (width : Nat) (item : Ty) (depth : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (openedType width item depth).eval naturals families indices =
      .tuple [.nat, item.eval naturals families indices,
        .sequence depth fun _ => digestType width] := by
  have siblings : (siblingsType width (.literal depth)).eval naturals families indices =
      .sequence depth fun _ => digestType width := by
    simp only [siblingsType, Ty.eval]
    exact groundSequence_congr (Size.eval_literal _ _ _) fun _ _ => digest_eval _ _ _ _
  simp only [openedType, openingType, Ty.eval, Ty.evalAll, siblings]

end

end QuodLibrary.Tree
