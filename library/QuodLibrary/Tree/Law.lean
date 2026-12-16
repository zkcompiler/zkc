module

public import QuodLibrary.Tree.Spec
public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Theory.Provider.Tree
public import Demonstrandum.Semantics.Value
public import Demonstrandum.Semantics.Steps
public import Demonstrandum.Semantics.Branch
public import Demonstrandum.Bridge.Units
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
(`pathRoot_reverse`); a round of the check's loop is one level (`climbRound_step`); and a loop
whose every round climbs one level is the climb, by the loop law of the interpreter
(`Demonstrandum.rounds_eq_mapM`, used in `rounds_climb_bind`).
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
  opened : ∀ (length position : Nat) (asked : Fin length),
    I.apply opened.key ⟨[length], []⟩ [.nat position, .nat asked.val] =
      .ok (.bool (decide (position = asked.val)))

/-- **The installation at a library that holds the unit**: a valid library whose vocabulary
holds the unit's and admits its two operations. -/
theorem TreeInstallation.ofLibrary {v : Vocabulary} {width : Nat} (library : Library v)
    (valid : Ownership.valid v library.declarations = true)
    (supplied : entry library.carrier width ∈ library.units)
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
  opened length position asked := by
    refine (library.apply_of_valid valid supplied (key := QuodLibrary.Tree.opened.key)
      (found := ⟨QuodLibrary.Tree.opened,
      (entry library.carrier width).functions.2.2.2.1⟩) rfl
      (by exact (by decide : QuodLibrary.Tree.opened.key ∉ typedCore.map (·.key))) _ _).trans ?_
    unfold FunctionMeaning.call
    split
    · have below : asked.val < (Size.parameter 0).eval [length] [] := by
        rw [Size.eval_parameter]
        exact asked.isLt
      have decoded : decodeAll library.carrier
          (Ty.evalAll [length] [] [] QuodLibrary.Tree.opened.parameters)
          [.nat position, .nat asked.val] = some (position, ⟨asked.val, below⟩, ()) :=
        decodeAll_encodeAll library.carrier
          [.nat, .bounded ((Size.parameter 0).eval [length] [])] (position, ⟨asked.val, below⟩, ())
      dsimp only
      erw [decoded]
      rfl
    · rename_i apart
      exact absurd rfl apart

private theorem except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

private theorem except_pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

private theorem except_map_ok {ε α β : Type} (a : α) (f : α → β) :
    (f <$> (Except.ok a : Except ε α)) = Except.ok (f a) := rfl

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

/-- One round of the climb: the node of the digest computed and the sibling, in the order that
the bit of the position at the round's level says, and the digest it gives with no item. -/
theorem climbRound_step (environment : Environment I) (naturals : List Nat) (done after : Nat)
    (computed sibling : El I.carrier (digestType width))
    (first second third fourth fifth sixth : Val I.carrier) (position : Nat)
    (tail : List (Val I.carrier)) :
    evalBody I environment naturals (climbRound width) [done, after]
        (encode I.carrier _ computed :: encode I.carrier _ sibling :: first ::
          second :: third :: fourth :: fifth :: sixth :: .nat position :: tail) =
      (if position.testBit done then perform (nodeAt I install.nodeAdmitted sibling computed)
      else perform (nodeAt I install.nodeAdmitted computed sibling)) >>=
        fun reply => pure (.tuple [encode I.carrier _ reply, .tuple []]) := by
  simp only [climbRound, evalBody_mk, evalStatements_cons, evalStatement_compute,
    evalExpression, strict, NatExpr.eval?, List.getElem?_cons_zero, List.getElem?_cons_succ,
    orEnd, pure_bind, noStatics, List.mapM_nil, valuesAt, inScope, except_bind_ok,
    List.map_nil, except_map_ok, install.bit]
  rw [evalStatement_branch_boolean I environment naturals _ 0 _ _ _ (position.testBit done) rfl]
  cases position.testBit done <;>
    simp only [evalArm_zero, evalArm_succ, evalBody_mk, evalStatements_cons, evalStatement_op,
      evalOperation, Bool.false_eq_true, ↓reduceIte, List.mapM_nil, valuesAt,
      List.getElem?_cons_zero, List.getElem?_cons_succ, inScope, except_bind_ok, List.map_nil,
      ofValues_node install, evalStatements_nil, orEnd, bind_assoc, pure_bind] <;>
    exact (bind_map_left _ _ _).trans rfl

/-- The rounds of a loop that climbs, from a round on, in order, are the climb from that
level, its digests written in the universal form. -/
theorem rounds_climb (siblings : List (El I.carrier (digestType width))) (position : Nat)
    (body : Nat → Val I.carrier → Process I (Val I.carrier × Val I.carrier))
    (step : ∀ round (below : round < siblings.length) computed,
      body round (encode I.carrier _ computed) =
        (if position.testBit round then
          perform (nodeAt I install.nodeAdmitted siblings[round] computed)
        else perform (nodeAt I install.nodeAdmitted computed siblings[round])) >>=
          fun reply => pure (encode I.carrier _ reply, .tuple [])) :
    ∀ (count start : Nat) (computed : El I.carrier (digestType width)),
      start + count = siblings.length →
      Prod.snd <$> ((List.range' start count).mapM fun round =>
          (StateT.mk fun state => Prod.swap <$> body round state :
            StateT (Val I.carrier) (Process I) (Val I.carrier))).run
          (encode I.carrier _ computed) =
        encode I.carrier _ <$> simulateQ (treeAnswer I install.leafAdmitted install.nodeAdmitted)
          (climb position start (siblings.drop start) computed) := by
  intro count
  induction count with
  | zero =>
    intro start computed ended
    rw [show siblings.drop start = [] from List.drop_eq_nil_of_le (by omega)]
    simp [climb]
  | succ count ih =>
    intro start computed ended
    have below : start < siblings.length := by omega
    rw [List.drop_eq_getElem_cons below, List.range'_succ, List.mapM_cons]
    simp only [StateT.run_bind, StateT.run_mk, map_bind, bind_assoc,
      step start below computed, climb, simulateQ_bind]
    simp only [map_pure, pure_bind, StateT.run_pure, Prod.swap]
    cases position.testBit start <;>
      simp only [Bool.false_eq_true, ↓reduceIte, hashNode, simulateQ_spec_query] <;>
      refine bind_congr fun reply => ?_ <;>
      rw [← ih (start + 1) reply (by omega)] <;>
      exact (bind_pure_comp Prod.snd _).trans rfl

/-- **A loop that climbs is the climb**: a loop over the siblings whose every round climbs one
level, from the digest of the leaf, followed by what reads its last digest, is the climb from
the leaf followed by the same on the climb's digest. -/
theorem rounds_climb_bind {β : Type} (siblings : List (El I.carrier (digestType width)))
    (position : Nat) (leafDigest : El I.carrier (digestType width))
    (round : Fin siblings.length → Val I.carrier → Process I (Val I.carrier × Val I.carrier))
    (step : ∀ (index : Fin siblings.length) computed,
      round index (encode I.carrier _ computed) =
        (if position.testBit index.val then
          perform (nodeAt I install.nodeAdmitted siblings[index] computed)
        else perform (nodeAt I install.nodeAdmitted computed siblings[index])) >>=
          fun reply => pure (encode I.carrier _ reply, .tuple []))
    (next : Val I.carrier → Process I β) :
    (rounds siblings.length (ι := fun _ => Val I.carrier) round (encode I.carrier _ leafDigest) >>=
        fun result => next result.1) =
      simulateQ (treeAnswer I install.leafAdmitted install.nodeAdmitted)
          (climb position 0 siblings leafDigest) >>= fun computed =>
        next (encode I.carrier _ computed) := by
  let body : Nat → Val I.carrier → Process I (Val I.carrier × Val I.carrier) :=
    fun index carried =>
      if within : index < siblings.length then round ⟨index, within⟩ carried else exit .fault
  have rounded : round = fun index carried => body index.val carried := by
    funext index carried
    simp [body, index.isLt]
  have ordered :=
    rounds_eq_mapM (m := Process I) siblings.length body (encode I.carrier _ leafDigest)
  have climbed := rounds_climb install siblings position body
    (fun index below computed => by simpa [body, below] using step ⟨index, below⟩ computed)
    siblings.length 0 leafDigest (by omega)
  rw [List.drop_zero] at climbed
  have first : Prod.fst <$> rounds siblings.length (ι := fun _ => Val I.carrier) round
      (encode I.carrier _ leafDigest) =
      encode I.carrier _ <$> simulateQ (treeAnswer I install.leafAdmitted install.nodeAdmitted)
        (climb position 0 siblings leafDigest) := by
    rw [← climbed, rounded]
    calc Prod.fst <$> rounds siblings.length (ι := fun _ => Val I.carrier)
          (fun index carried => body index.val carried) (encode I.carrier _ leafDigest)
        = Prod.fst <$> ((fun result => (result.1, List.ofFn result.2)) <$>
            rounds siblings.length (ι := fun _ => Val I.carrier)
              (fun index carried => body index.val carried) (encode I.carrier _ leafDigest)) := by
          rw [Functor.map_map]
      _ = _ := by rw [ordered, Functor.map_map]; rfl
  rw [← bind_map_left Prod.fst, first, bind_map_left]

end Steps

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
  simp only [pathCheck, evalBody_mk, evalStatements_cons, evalStatement_compute, evalExpression,
    strict, NatExpr.eval?, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ, openingValue, inScope,
    orEnd, pure_bind, noStatics, List.mapM_nil, valuesAt, except_bind_ok, except_map_ok,
    List.map_nil, install.inside]
  rw [evalStatement_branch_boolean I _ _ _ 0 _ _ _ (decide (position < 2 ^ siblings.length)) rfl]
  unfold pathTheory
  by_cases inside : position < 2 ^ siblings.length
  · simp only [inside, decide_true, ↓reduceIte, evalArm_succ, evalArm_zero, evalBody_mk,
      evalStatements_cons, evalStatement_compute, evalExpression, List.getElem?_cons_zero,
      List.getElem?_cons_succ, inScope, orEnd, pure_bind, except_bind_ok, List.mapM_nil,
      valuesAt, List.map_cons, List.map_nil, List.mapM_cons, sized_literal, evalStatements_nil]
    have written := I.apply_formatWrite profile
      (Ty.family [siblings.length] [Ty.family [] [] [] leaf] [] leafType) value
    rw [show I.apply Core.formatWrite.key ⟨[profile], [Ty.family [siblings.length]
        [Ty.family [] [] [] leaf] [] leafType]⟩ [encode I.carrier (Ty.eval [] [] [] leaf) value] =
          _ from written]
    have sizedDepth : sized [siblings.length] [] depthSize = .ok siblings.length := by
      simp [sized_eq, depthSize, Size.wellScoped_parameter, Size.eval_parameter]
    simp only [except_bind_ok, pure_bind, evalStatement_op, evalOperation, List.mapM_nil,
      valuesAt, List.getElem?_cons_zero, inScope, List.map_nil, ofValues_leaf install,
      evalStatement_loop, bind_map_left]
    simp only [loopMeaning, List.getElem?_cons_zero, inScope, sizedDepth, valuesAt,
      List.getElem?_cons_succ, except_bind_ok, pure_bind, bind_map_left, bind_assoc,
      except_pure_ok]
    rw [pathRoot_reverse _ _ _ inside, simulateQ_bind]
    simp only [hashLeaf, simulateQ_spec_query, map_bind, bind_pure]
    refine bind_congr fun reply => ?_
    change (rounds siblings.length _ (encode I.carrier (digestType width) reply) >>= _) = _
    refine (rounds_climb_bind install siblings position reply _ ?_ fun computed =>
      orEnd (I.apply (same width).key ⟨[], []⟩ [computed, encode I.carrier _ root])).trans ?_
    · intro index computed
      have items : itemsAt [Val.sequence (siblings.map (encode I.carrier _)).toArray] index.val =
          some [encode I.carrier _ siblings[index.val]] := by
        simp [itemsAt]
      simp only [items, List.reverse_singleton, List.cons_append, List.nil_append]
      rw [climbRound_step install, bind_assoc]
      simp only [pure_bind]
      rfl
    simp only [install.same, orEnd, bind_pure_comp]
  · simp only [inside, decide_false, Bool.false_eq_true, ↓reduceIte, evalArm_zero, evalBody_mk,
      evalStatements_cons, evalStatement_compute, evalExpression, evalStatements_nil,
      List.getElem?_cons_zero, inScope, orEnd, pure_bind]

end

end QuodLibrary.Tree
