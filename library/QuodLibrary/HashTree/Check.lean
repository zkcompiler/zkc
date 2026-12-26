module

public import QuodLibrary.HashTree.Spec
public import QuodLibrary.Commitment.Law
public import Demonstrandum.Semantics.Types.Size
public import Demonstrandum.Semantics.Checked.Function
public import Demonstrandum.Semantics.Positions
public import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.UseKey
import Quod.Datum.KeyBytes

/-!
# The tree's check is the theory's check of a path

**The meaning of the tree's check is the theory's check of the path** (`checkMeaning`). At a kind
that the tree serves (`shape?`), with the sizes of its layout in scope (`Scoped`) and the vocabulary
of the tree's code holding (`space`), the check at a root, an index below the length, an answer and
siblings as many as the depth is `checkPath`: the theory's path (`Demonstrandum.pathRoot`) from the
bytes of the answer in the format of the profile and the siblings turned round, its hashes asked as
the unit's two operations (`treeAnswer`), compared with the root.

The unit is installed where its two operations are admitted (`TreeInstallation`), as they are
wherever the vocabulary of the tree's code holds (`installed`); the two are then the vocabulary's
operations (`leafFound`, `nodeFound`). The keys of the two are apart (`keys_apart`), and neither is
an operation of the interaction (`leaf_plain`, `node_plain`). The theory's path from the root
down is a climb from the leaf up
(`climb`, `pathRoot_reverse`). A round of the check's loop is one level of the climb
(`climbCode_run`), and the rounds over the siblings are the climb (`roundsOver_climb`). The run of
the check's code is the path (`stepPath`), and so are its body (`checkBody`) and, by the meaning of
a closed program (`interpret`), its meaning. The length of a layout of a kind that the tree serves
and the leaves past it fill the tree (`sum`).

SKELETON: real.
-/

@[expose] public section

/-! ## The climb and the steps of the check, at the key of the use -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum OracleSpec OracleComp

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

/-- The climb over siblings with one more on top is the climb over the lower ones, then the node of
what it gives and the top sibling, in the order that the position's bit at the top level says. -/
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

variable {v : Vocabulary} (I : Interpretation v) {use : Key} {width : Nat}
  (leafAdmitted : admits v (leafHash use width) [] [] = true)
  (nodeAdmitted : admits v (nodeHash use width) [] [] = true)

/-- The hash of a leaf asked at bytes, as an operation of the unit. -/
def leafAt (bytes : ByteArray) : Operation I :=
  ⟨leafHash use width, [], [], leafAdmitted, (bytes, ())⟩

/-- The hash of a node asked at two children, as an operation of the unit. -/
def nodeAt (left right : El I.carrier (digestType width)) : Operation I :=
  ⟨nodeHash use width, [], [], nodeAdmitted, (left, right, ())⟩

/-- The theory's hash of the tree answered by the unit's operations, performed. -/
def treeAnswer : QueryImpl (TreeHash ByteArray (El I.carrier (digestType width))) (Process I) :=
  ⟨fun
    | .inl bytes => perform (leafAt I leafAdmitted bytes)
    | .inr (left, right) => perform (nodeAt I nodeAdmitted left right)⟩


end Answer

/-! ## The functions at a library that holds the unit -/

/-- What an installation of the unit gives the check: its two operations are admitted at no static
value. The functions that the check calls are the core's, whose laws hold at every
interpretation. -/
structure TreeInstallation {v : Vocabulary} (I : Interpretation v) (use : Key) (width : Nat) :
    Prop where
  /-- The hash of a leaf is admitted at no static value. -/
  leafAdmitted : admits v (leafHash use width) [] [] = true
  /-- The hash of a node is admitted at no static value. -/
  nodeAdmitted : admits v (nodeHash use width) [] [] = true

/-- At an installation, the hash of a leaf is the vocabulary's operation of its key. -/
theorem TreeInstallation.leafFound {v : Vocabulary} {I : Interpretation v} {use : Key}
    {width : Nat} (install : TreeInstallation I use width) :
    v.operationInScope? (leafHash use width).key = some (leafHash use width) :=
  found_of_admits install.leafAdmitted

/-- At an installation, the hash of a node is the vocabulary's operation of its key. -/
theorem TreeInstallation.nodeFound {v : Vocabulary} {I : Interpretation v} {use : Key}
    {width : Nat} (install : TreeInstallation I use width) :
    v.operationInScope? (nodeHash use width).key = some (nodeHash use width) :=
  found_of_admits install.nodeAdmitted

/-- **The keys of the two hashes are apart**, at every use and width: two declarations of one use
have two keys. -/
theorem keys_apart (use : Key) (width : Nat) :
    (leafHash use width).key ≠ (nodeHash use width).key := fun same =>
  absurd (Key.within_injective use (OperationKey.declared.inj same)) (by decide +kernel)

/-- The hash of a leaf is no operation of the interaction. -/
theorem leaf_plain (use : Key) (width : Nat) :
    Core.isInteraction (leafHash use width).key = false :=
  Core.isInteraction_within use _

/-- The hash of a node is no operation of the interaction. -/
theorem node_plain (use : Key) (width : Nat) :
    Core.isInteraction (nodeHash use width).key = false :=
  Core.isInteraction_within use _


/-! ## The steps of the check -/

section Steps

variable {v : Vocabulary} (I : Interpretation v) {use : Key} {width : Nat}

variable {I} (install : TreeInstallation I use width)
include install

/-- The hash of a leaf at bytes, read off the code's values, is the unit's operation. -/
theorem ofValues_leaf (bytes : ByteArray) :
    Operation.ofValues I (leafHash use width).key [] [] [.bytes bytes] =
      .ok (leafAt I install.leafAdmitted bytes) := by
  unfold Operation.ofValues
  rw [found_of_admits install.leafAdmitted]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true install.leafAdmitted)]
  rfl

/-- The hash of a node at two digests, read off the code's values, is the unit's operation. -/
theorem ofValues_node (left right : El I.carrier (digestType width)) :
    Operation.ofValues I (nodeHash use width).key [] []
        [encode I.carrier _ left, encode I.carrier _ right] =
      .ok (nodeAt I install.nodeAdmitted left right) := by
  unfold Operation.ofValues
  rw [found_of_admits install.nodeAdmitted]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true install.nodeAdmitted)]
  have decoded : decodeAll I.carrier [digestType width, digestType width]
      [encode I.carrier _ left, encode I.carrier _ right] = some (left, right, ()) :=
    decodeAll_encodeAll I.carrier [digestType width, digestType width] (left, right, ())
  erw [decoded]
  rfl

/-- One level of the climb: the node of the digest computed and the sibling, in the order that
the bit of the position at the level says. -/
def climbStep (nodeAdmitted : admits v (nodeHash use width) [] [] = true)
    (position level : Nat) (sibling computed : El I.carrier (digestType width)) :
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

/-- One round of the climb, from its code, at the side that the bit of a position at a level
says: the digest it gives with no item. -/
theorem climbCode_run (environment : Environment I) (naturals : List Nat)
    (position level : Nat) (indices : List Nat)
    (computed sibling : El I.carrier (digestType width)) :
    (climbCode use width (encode I.carrier _ computed) (encode I.carrier _ sibling)
        (.bool (position.testBit level))).run I environment naturals indices =
      climbStep install.nodeAdmitted position level sibling computed >>= fun result =>
        pure (.tuple [encode I.carrier (digestType width) result.1, Val.tuple []]) := by
  unfold climbCode climbStep
  simp only [Binders.Code.run_ret, Binders.Code.run_compute, Binders.Code.run_op,
    Binders.Code.run_branch, Binders.Expression.value, orEnd, pure_bind, bind_pure, noStatics]
  cases position.testBit level <;>
    simp only [Bool.false_eq_true, ↓reduceIte,
      Binders.performAt_noStatics environment naturals _ _ _ _ (ofValues_node install _ _),
      bind_assoc, bind_map_left, pure_bind] <;>
    rfl

end Steps

/-- The ground type of a digest, at any static values. -/
theorem digest_eval (width : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (digest width).eval naturals families indices = digestType width := by
  simp only [digestType, digest, Ty.eval, Size.eval_literal]
  rw [Size.eval_literal, Size.eval_literal]

/-- The family of a digest is its ground type wherever it is evaluated. -/
theorem digest_family (width : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) (indices : List Nat) :
    Ty.family naturals families indices (digest width) = fun _ => digestType width :=
  funext fun _ => digest_eval _ _ _ _


end QuodLibrary.HashTree


/-! ## What the size expressions must give the three loops -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

/-- The three sizes of a layout are in scope at the naturals: each names only naturals that are
given and no index, so each is computed as an instruction. -/
structure Scoped (s : Layout) (ns : List Nat) : Prop where
  /-- The length names only naturals that are given, and no index. -/
  length : s.length.wellScoped ns.length 0 = true
  /-- The depth names only naturals that are given, and no index. -/
  depth : s.depth.wellScoped ns.length 0 = true
  /-- The leaves past the length name only naturals that are given, and no index. -/
  pad : s.pad.wellScoped ns.length 0 = true

variable {s : Layout} {ns : List Nat}

/-- At sizes in scope, each of the three sizes of the layout is computed as its value. -/
theorem Scoped.sizes (scope : Scoped s ns) :
    sized ns [] s.length = .ok (s.length.eval ns []) ∧
    sized ns [] s.depth = .ok (s.depth.eval ns []) ∧
    sized ns [] s.pad = .ok (s.pad.eval ns []) := by
  simp only [sized_eq, List.length_nil, scope.length, scope.depth, scope.pad, ↓reduceIte, and_self]

/-- A natural is at most two to its least exponent. -/
theorem capacity (n : Nat) : n ≤ 2 ^ leastExponent n := by
  unfold leastExponent
  split
  · simpa
  · have := Nat.lt_log2_self (n := n - 1)
    omega

/-- The length of the layout of a length and the leaves past it add up to two to its depth, at any
naturals. -/
theorem filled {length : Size} (found : layout? length = some s) (ns : List Nat) :
    s.length.eval ns [] + s.pad.eval ns [] = 2 ^ s.depth.eval ns [] := by
  unfold layout? at found
  split at found
  · rename_i c e
    split at found
    · contradiction
    · obtain rfl := Option.some.inj found
      dsimp only
      rw [Size.eval_mul, Size.eval_two, Size.eval_add, Size.eval_literal, Size.eval_literal]
      have len : Size.eval ns [] (.mk [.mk c [] e]) = c * 2 ^ e.eval ns [] := by
        rw [Size.eval_mk, Term.evalAll, Term.eval, Atom.evalAll, Term.evalAll]
        simp
      rw [len, pow_add, ← Nat.add_mul, Nat.add_sub_of_le (capacity c)]
  · contradiction

/-- The length of the layout of a kind that the tree serves and the leaves past it add up to two to
its depth, at any naturals. -/
theorem sum {kind : KindDecl} (shaped : shape? kind = some s) (ns : List Nat) :
    s.length.eval ns [] + s.pad.eval ns [] = 2 ^ s.depth.eval ns [] := by
  unfold shape? at shaped
  split at shaped
  · split at shaped
    · exact filled shaped ns
    · contradiction
  · contradiction

variable {v : Vocabulary} {I : Interpretation v} {use : Key} {profile width : Nat}
  {types : List TypeDecl} {kind : KindDecl}

/-- The vocabulary of the tree's code: the unit's declarations, with the primitive types that the
item names. -/
abbrev space (use : Key) (width : Nat) (types : List TypeDecl) : Vocabulary :=
  { QuodLibrary.HashTree.vocabulary use width with types }

/-- Where the vocabulary of the tree's code holds, the unit is installed. -/
theorem installed (holds : v.holds (space use width types) = true) : TreeInstallation I use width
  := by
  have whole : v.holds (QuodLibrary.HashTree.vocabulary use width) = true := by
    simp only [Vocabulary.holds, QuodLibrary.HashTree.vocabulary, List.all_nil, Bool.and_true,
      Bool.true_and, Bool.and_eq_true] at holds ⊢
    exact holds.2
  have value : (digestType width).hasValue = true :=
    hasValue_of_El (carrier := I.carrier) _ (cast (QuodLibrary.HashTree.digest_values I.carrier
      width
      [] []) (fun _ => 0))
  have leaf : v.operationInScope? (leafHash use width).key = some (leafHash use width) :=
    Vocabulary.operationInScope?_of_check I.checked whole (by simp [vocabulary]) rfl
  have node : v.operationInScope? (nodeHash use width).key = some (nodeHash use width) :=
    Vocabulary.operationInScope?_of_check I.checked whole (by simp [vocabulary]) rfl
  refine ⟨?_, ?_⟩
  · rw [admits, leaf, beq_self_eq_true]
    exact value
  · rw [admits, node, beq_self_eq_true]
    exact value

/-- The environment with no family, no slot and no package. -/
def emptyEnv (I : Interpretation v) : Environment I := ⟨[], [], []⟩

/-- The meaning of a closed program whose vocabulary holds, at as many naturals as it has and at a
value for each parameter, is its body evaluated in the empty environment at the values reversed. -/
theorem interpret {W : Vocabulary} (holds : v.holds W = true)
    {n : Nat} (counted : ns.length = n) {params : List Ty}
    (values : List (Val I.carrier)) (arity : values.length = params.length)
    (result : Ty) (interface : Interface) (body : Body) :
    meaning I (Resolved.closed W n params result interface body) ns values =
      evalBody I (emptyEnv I) ns body [] values.reverse := by
  unfold Resolved.closed
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil, eval, holds, counted, arity, beq_self_eq_true,
    Bool.and_true]
  rfl

/-- A list of values, as a sequence of its length, is written as the sequence of its values
written. -/
theorem written {type : GroundTy} (xs : List (El I.carrier type)) :
    encode I.carrier (.sequence xs.length (fun _ => type)) (fun i => xs[i]) =
      .sequence (xs.map (encode I.carrier type)).toArray := by
  have listed : (List.ofFn fun i : Fin xs.length => encode I.carrier type xs[i]) =
      xs.map (encode I.carrier type) := by
    apply List.ext_getElem <;> simp
  simp only [encode, ← List.toArray_ofFn, listed]

end QuodLibrary.HashTree

/-! ## From the verifier body to the path asked at its position -/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {v : Vocabulary} {I : Interpretation v} {use : Key} {profile width : Nat}
  {types : List TypeDecl} {kind : KindDecl} {s : Layout} {ns : List Nat}

/-- A digest of the interpretation's carrier, at the digest's ground type. -/
abbrev D (I : Interpretation v) (width : Nat) := El I.carrier (digestType width)

/-- Whether two digests are equal, by the interpretation's equality of values. -/
def equal (I : Interpretation v) (a b : D I width) :=
  @decide (a = b) (El.decEq I.carrier I.equal (digestType width) a b)

/-- The theory's check of a path under the unit's operations: the root recomputed by the theory's
path from the bytes of the answer in the format of the profile and the siblings turned round,
compared with the root. -/
def checkPath (install : TreeInstallation I use width) (profile : Nat)
    (root : D I width) (index : Nat) {item : GroundTy} (answer : El I.carrier item)
    (siblings : List (D I width)) : Process I Bool :=
  (fun x => equal I x root) <$>
    simulateQ (treeAnswer I install.leafAdmitted install.nodeAdmitted)
      (pathRoot ⟨(writeValue I.formats profile item answer).toArray⟩ siblings.reverse index)

/-- The run of the check's code, at sizes in scope, a root, an index below the length and below two
to the depth, an answer and siblings, is the theory's check of the path at the siblings' list. -/
theorem stepPath (install : TreeInstallation I use width)
    (scope : Scoped s ns) (item : Ty) (profile : Nat) (root : D I width)
    (index : Nat) (inside : index < s.length.eval ns [])
    (below : index < 2 ^ s.depth.eval ns []) (answer : El I.carrier (item.eval ns [] []))
    (siblings : El I.carrier (.sequence (s.depth.eval ns []) (fun _ => digestType width))) :
    (checkCode use profile width item s (encode I.carrier _ root) (.nat index)
      (encode I.carrier _ answer)
      (encode I.carrier (.sequence (s.depth.eval ns []) (fun _ => digestType width)) siblings)).run
        I (emptyEnv I) ns [] =
      Val.bool <$> checkPath install profile root index answer (List.ofFn (itemAt siblings)) := by
  obtain ⟨length, depth, pad⟩ := scope.sizes
  have leaf := I.apply_boundedLeft _ (s.pad.eval ns []) ⟨index, inside⟩
  have sides := I.apply_boundedBits _ ⟨index, below⟩
  have format : I.apply Core.formatWrite.key ⟨[profile], [Ty.family ns [] [] item]⟩
      [encode I.carrier (item.eval ns [] []) answer] =
      .ok (.bytes ⟨(writeValue I.formats profile (item.eval ns [] []) answer).toArray⟩) :=
    I.apply_formatWrite profile (Ty.family ns [] [] item) answer
  unfold checkCode checkPath
  simp only [Binders.Code.run_compute, Binders.Code.run_op, Binders.Expression.value,
    orEnd, List.mapM_cons, List.mapM_nil, List.map_nil, List.map_cons, length, depth, pad,
    sized_literal, except_bind_ok, exceptBind_ok, except_pure_ok, pure_bind, leaf, sides,
    show (emptyEnv I).families = [] from rfl, format, QuodLibrary.HashTree.noStatics,
    Binders.performAt_noStatics (emptyEnv I) ns _ _ _ _ (ofValues_leaf install _),
    bind_map_left]
  rw [pathRoot_reverse _ _ _ (by rw [List.length_ofFn]; exact below), simulateQ_bind]
  simp only [hashLeaf, simulateQ_spec_query, map_bind]
  refine bind_congr fun (reply : D I width) => ?_
  refine (Binders.Code.run_loop (emptyEnv I) ns (encode I.carrier (digestType width))
    (fun _ : Unit => Val.tuple []) _ _ _ _ _ _ _ [] _ depth
    (List.ofFn (itemAt siblings)) List.length_ofFn
    (fun i => if ok : i < s.depth.eval ns [] then
      [encode I.carrier (digestType width) (itemAt siblings ⟨i, ok⟩), .bool (index.testBit i)]
      else [])
    (fun i ok => by
      simp only [ok, ↓reduceDIte]
      exact itemsAt_two _ (fun _ => digestType width) (fun _ => .bool) siblings
        (fun place => index.testBit place.val) ⟨i, ok⟩)
    (climbStep install.nodeAdmitted index)
    (fun i ok carried => by
      rw [List.length_ofFn] at ok
      simp only [ok, ↓reduceDIte, List.getElem_ofFn, Binders.Round.run_item,
        Binders.Round.run_code]
      exact climbCode_run install (emptyEnv I) ns _ i _ carried _) reply).trans ?_
  rw [← roundsOver_climb install]
  simp only [Binders.Code.run_ret, Binders.Code.run_compute, Binders.Expression.value,
    Binders.projectAt, inScope, orEnd, List.mapM_nil, List.map_nil,
    List.map_cons, exceptBind_ok, except_pure_ok, pure_bind, bind_pure,
    List.getElem?_cons_zero, digest_family, I.apply_dataEq]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind, equal]

/-- The check's body, evaluated at the setup, the root, the index, the answer and the siblings, is
the theory's check of the path, at a kind that the tree serves and an index below the length. -/
theorem checkBody (scope : Scoped s ns) (shaped : shape? kind = some s)
    (install : TreeInstallation I use width) (profile : Nat) (root : D I width)
    (index : Nat) (inside : index < s.length.eval ns [])
    (answer : El I.carrier (kind.answer.eval ns [] []))
    (siblings : El I.carrier (.sequence (s.depth.eval ns []) (fun _ => digestType width))) :
    let e := encode I.carrier (.sequence (s.depth.eval ns []) (fun _ => digestType width)) siblings
    evalBody I (emptyEnv I) ns
      ((checkCode use profile width kind.answer s (V := Nat) 1 2 3 4).body 5) []
      [e, encode I.carrier _ answer, .nat index, encode I.carrier _ root, .tuple []] =
      Val.bool <$> checkPath install profile root index answer (List.ofFn (itemAt siblings)) := by
  intro e
  have below : index < 2 ^ s.depth.eval ns [] := by rw [← sum shaped ns]; omega
  refine (Binders.Code.adequate_body I (emptyEnv I) ns
    (values := [e, encode I.carrier _ answer, .nat index, encode I.carrier _ root, .tuple []])
    ?_ []).trans (stepPath install scope kind.answer profile root index inside below answer
      siblings)
  repeat (first | intro _ | exact rfl | constructor)

/-- **The meaning of the tree's check is the theory's check of the path**, at a kind that the tree
serves, sizes in scope, an index below the length and siblings as many as the depth. -/
theorem checkMeaning (scope : Scoped s ns) (shaped : shape? kind = some s)
    (holds : v.holds (space use width types) = true) (counted : ns.length = kind.statics.naturals)
    (profile : Nat) (root : D I width) (index : Nat) (inside : index < s.length.eval ns [])
    (answer : El I.carrier (kind.answer.eval ns [] [])) (siblings : List (D I width))
    (long : siblings.length = s.depth.eval ns []) :
    meaning I (code use profile width types kind s).check ns
      [.tuple [], encode I.carrier _ root, .nat index, encode I.carrier _ answer,
        .sequence (siblings.map (encode I.carrier _)).toArray] =
      Val.bool <$> checkPath (installed holds) profile root index answer siblings := by
  let vector : El I.carrier (.sequence (s.depth.eval ns []) (fun _ => digestType width)) :=
    fun i => siblings[i.val]'(by rw [long]; exact i.isLt)
  have asList : List.ofFn (itemAt vector) = siblings := by
    apply List.ext_getElem <;> simp [itemAt, vector, long]
  have asBytes : encode I.carrier (.sequence (s.depth.eval ns []) (fun _ => digestType width))
      vector = .sequence (siblings.map (encode I.carrier _)).toArray := by
    simp only [encode, ← List.toArray_ofFn]
    congr 2
    apply List.ext_getElem <;> simp [vector, long]
  have run := checkBody scope shaped (installed holds) profile root index inside answer vector
  dsimp only at run
  rw [asBytes, asList] at run
  dsimp only [code]
  rw [interpret holds counted _ rfl]
  exact run

end QuodLibrary.HashTree

end
