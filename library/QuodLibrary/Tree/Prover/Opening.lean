module

public import QuodLibrary.Tree.Prover.Kept
public import QuodLibrary.Provider.Prover.Share
import Demonstrandum.Semantics.Positions
import Mathlib.Data.Nat.Bitwise

/-!
# The openings of the tree's prover

The law of `openAsked` (`treeOpen_law`): at a vector, a value kept of the type of what is kept
and the positions asked as the record keeps them (a position at each slot below their count,
none after), the program performs nothing and gives the openings said (`treeSaid`), at the
positions read by the tree's index. It holds at every value kept, one that no run of `keep`
gives included: the program reads the digests kept at the places of the siblings and checks
nothing against the root or the leaves.

It is proved on the run of the program's code by the rules of the run. The two readings of the
code are related (`openAskedCode_related`): the sibling of a level binds values of its own
before the digest that it passes on, so the statements of the levels are related by the rule of
code that binds a variable for each item of a list whose statements bind values of their own
(`Quod.Datum.Binders.Code.Related.each_with_locals`), once for the opening of a position, an
item and the siblings given level by level (`openingCode_related`). The loop over the slots
(`Quod.Datum.Binders.Code.run_loop_over`) runs a round at each slot. At a slot that holds a
position (`askedRound_some`), each level gives the digest kept at the place of the sibling
(`siblingCode_run`): the position among the leaves, split at the level and then at its last
bit, that bit reversed and the two paired again, is the position shifted down by the level with
its last bit turned (`turned_last`), a place of that level (`siblingPlace_below`). At a slot
that holds none (`askedRound_none`), each level gives its second digest (`secondCode_run`), the
sibling of the position zero.

The law asks the interpretation's vocabulary to hold the unit's declarations. It asks no bound
on the count of the positions, which the share's law of `openAsked` takes: positions past the
bound are in no slot, and the openings said read the same first positions.

SKELETON: real.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp QuodLibrary.Transport QuodLibrary.Provider

public section

/-! ## The run of `openAsked` -/

section OpenRun

open Quod.Datum.Binders

variable {v : Vocabulary} (I : Interpretation v) (environment : Environment I) (width : Nat)

/-- The family of a digest is its ground type wherever it is evaluated. -/
private theorem family_digest (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) :
    Ty.family naturals families indices (digest width) = fun _ => digestType width :=
  funext fun _ => digest_eval _ _ _ _

/-- **The place of the sibling at a level below the depth is a place of that level**, at a
position of the tree. -/
theorem siblingPlace_below (depth level position : Nat) (inside : position < 2 ^ depth)
    (below : level < depth) :
    (position >>> level) ^^^ 1 < levelCount depth level := by
  unfold levelCount
  have split : 2 ^ depth = 2 ^ (depth - level) * 2 ^ level := by
    rw [← Nat.pow_add]
    congr 1
    omega
  apply Nat.xor_lt_two_pow
  · rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos level)).mpr (split ▸ inside)
  · exact Nat.one_lt_two_pow (by omega)

/-- A place with its last bit turned: twice its half, and one less its last bit. -/
theorem turned_last (place : Nat) : place / 2 * 2 + (2 - 1 - place % 2) = place ^^^ 1 := by
  rcases Nat.even_or_odd place with even | odd
  · rw [Nat.xor_one_of_even even]
    have := Nat.even_iff.mp even
    omega
  · rw [Nat.xor_one_of_odd odd]
    have := Nat.odd_iff.mp odd
    omega

/-- The sibling of a level, followed by code, is the sibling and then that code. -/
theorem siblingCode_run_bind (depth level : Nat) (kept leaf : Val I.carrier)
    (rest : Val I.carrier → Code (Val I.carrier)) (naturals indices : List Nat) :
    (siblingCode width depth level kept leaf rest).run I environment naturals indices =
      (siblingCode width depth level kept leaf .ret).run I environment naturals indices >>=
        fun bound => (rest bound).run I environment naturals indices := by
  simp only [siblingCode, Code.run_compute, Code.run_ret, bind_assoc, bind_pure]

/-- **The sibling of a level below the depth**, at what is kept and a position of the tree: the
digest kept at the place of the sibling, the position shifted down by the level with its last
bit turned, read as the openings said read it. -/
theorem siblingCode_run (length : Nat) (kept : El I.carrier (keptGround width length))
    (position level : Nat) (inside : position < 2 ^ depthOf length)
    (below : level < depthOf length) (naturals indices : List Nat) :
    (siblingCode width (depthOf length) level (encode I.carrier _ kept) (.nat position)
        .ret).run I environment naturals indices =
      pure (encode I.carrier (digestType width) (digestValue I width
        (keptDigest I width (encode I.carrier _ kept) level ((position >>> level) ^^^ 1)))) := by
  obtain ⟨row, found⟩ := keptRow I width length kept level (Nat.le_of_lt below)
  have place := siblingPlace_below (depthOf length) level position inside below
  have digest := keptDigest_row I width length kept level row found ⟨_, place⟩
  have item := apply_sequenceItem_typed I (digestType width) _ row ⟨_, place⟩
  have whole : 2 ^ depthOf length = levelCount (depthOf length) level * 2 ^ level := by
    unfold levelCount
    rw [← Nat.pow_add]
    congr 1
    omega
  have halves : levelCount (depthOf length) level =
      levelCount (depthOf length) (level + 1) * 2 := by
    unfold levelCount
    rw [← Nat.pow_succ]
    congr 1
    omega
  have shifted : position / 2 ^ level < levelCount (depthOf length) (level + 1) * 2 :=
    halves ▸ (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos level)).mpr (whole ▸ inside)
  have above : I.apply Core.boundedSplit.key
      ⟨[levelCount (depthOf length) level, 2 ^ level], []⟩ [.nat position] =
      .ok (.tuple [.nat (position / 2 ^ level), .nat (position % 2 ^ level)]) :=
    I.apply_boundedSplit _ _ ⟨position, whole ▸ inside⟩
  have parts : I.apply Core.boundedSplit.key
      ⟨[levelCount (depthOf length) (level + 1), 2], []⟩ [.nat (position / 2 ^ level)] =
      .ok (.tuple [.nat (position / 2 ^ level / 2), .nat (position / 2 ^ level % 2)]) :=
    I.apply_boundedSplit _ _ ⟨position / 2 ^ level, shifted⟩
  have turned : I.apply Core.boundedReverse.key ⟨[2], []⟩ [.nat (position / 2 ^ level % 2)] =
      .ok (.nat (2 - 1 - position / 2 ^ level % 2)) :=
    I.apply_boundedReverse 2 ⟨position / 2 ^ level % 2, Nat.mod_lt _ (by decide)⟩
  have beside : I.apply Core.boundedPair.key
      ⟨[levelCount (depthOf length) (level + 1), 2], []⟩
      [.nat (position / 2 ^ level / 2), .nat (2 - 1 - position / 2 ^ level % 2)] =
      .ok (.nat ((position >>> level) ^^^ 1)) := by
    rw [Nat.shiftRight_eq_div_pow, ← turned_last]
    exact I.apply_boundedPair _ _ ⟨position / 2 ^ level / 2, by omega⟩
      ⟨2 - 1 - position / 2 ^ level % 2, by omega⟩
  unfold siblingCode
  simp only [Code.run_compute, Code.run_ret, Expression.value, projectAt,
    show encode I.carrier (keptGround width length) kept =
      .tuple (encodeAll I.carrier _ (itemsOf kept)) from rfl, found, inScope, orEnd, pure_bind,
    List.mapM_nil, List.mapM_cons, List.map_nil, List.map_cons, sized_literal, except_bind_ok,
    except_pure_ok, exceptBind_ok, above, parts, turned, beside, List.getElem?_cons_zero,
    List.getElem?_cons_succ, family_digest, item]
  change _ = pure (encode I.carrier (digestType width) (digestValue I width
    (keptDigest I width (encode I.carrier _ kept) level
      (⟨(position >>> level) ^^^ 1, place⟩ : Fin (levelCount (depthOf length) level)).val)))
  rw [digest, digestValue_digestOfValue]

/-- The second digest of a level, followed by code, is that digest and then that code. -/
theorem secondCode_run_bind (depth level : Nat) (kept : Val I.carrier)
    (rest : Val I.carrier → Code (Val I.carrier)) (naturals indices : List Nat) :
    (secondCode width depth level kept rest).run I environment naturals indices =
      (secondCode width depth level kept .ret).run I environment naturals indices >>=
        fun bound => (rest bound).run I environment naturals indices := by
  simp only [secondCode, Code.run_compute, Code.run_ret, bind_assoc, bind_pure]

/-- **The second digest of a level below the depth**, at what is kept: the digest kept at the
place of the sibling of the position zero. -/
theorem secondCode_run (length : Nat) (kept : El I.carrier (keptGround width length))
    (level : Nat) (below : level < depthOf length) (naturals indices : List Nat) :
    (secondCode width (depthOf length) level (encode I.carrier _ kept) .ret).run I environment
        naturals indices =
      pure (encode I.carrier (digestType width) (digestValue I width
        (keptDigest I width (encode I.carrier _ kept) level ((0 >>> level) ^^^ 1)))) := by
  obtain ⟨row, found⟩ := keptRow I width length kept level (Nat.le_of_lt below)
  have two : 2 ≤ levelCount (depthOf length) level :=
    Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ depthOf length - level by omega)
  have digest := keptDigest_row I width length kept level row found ⟨1, by omega⟩
  have get := apply_sequenceGet I (digestType width)
    (⟨1, by omega⟩ : Fin (levelCount (depthOf length) level)) row
  rw [show levelCount (depthOf length) level - 1 -
      (⟨1, by omega⟩ : Fin (levelCount (depthOf length) level)).val =
      levelCount (depthOf length) level - 2 from by simp only; omega] at get
  simp only at get
  unfold secondCode
  simp only [Code.run_compute, Code.run_ret, Expression.value, projectAt,
    show encode I.carrier (keptGround width length) kept =
      .tuple (encodeAll I.carrier _ (itemsOf kept)) from rfl, found, inScope, orEnd, pure_bind,
    List.mapM_nil, List.mapM_cons, List.map_nil, List.map_cons, sized_literal, except_bind_ok,
    except_pure_ok, exceptBind_ok, family_digest, get]
  rw [show (0 >>> level) ^^^ 1 = 1 by simp]
  change _ = pure (encode I.carrier (digestType width) (digestValue I width
    (keptDigest I width (encode I.carrier _ kept) level
      (⟨1, by omega⟩ : Fin (levelCount (depthOf length) level)).val)))
  rw [digest, digestValue_digestOfValue]

/-- The family of an item, the code's one family, is the item's ground type. -/
private theorem family_leaf (naturals indices : List Nat) (itemG : GroundTy)
    (families : environment.families.getD 0 (fun _ => .tuple []) [] = itemG) :
    Ty.family naturals environment.families indices leafType = fun _ => itemG := by
  funext arguments
  simp only [Ty.family, leafType, Ty.eval, List.map_nil, families]

/-- A list of a range, mapped, as an array of its positions. -/
private theorem range_map_toArray {α : Type} (count : Nat) (change : Nat → α) :
    ((List.range count).map change).toArray =
      Array.ofFn fun place : Fin count => change place.val := by
  rw [← List.toArray_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-- **The opening of a position, an item and the siblings given level by level**, where the
sibling of each level below the depth gives a digest and performs nothing: the three, the
digests in the order of the levels. -/
theorem openingCode_run (length : Nat) (place item : Val I.carrier)
    (sibling : Nat → (Val I.carrier → Code (Val I.carrier)) → Code (Val I.carrier))
    (digests : Nat → Val I.carrier) (naturals indices : List Nat)
    (formed : ∀ level rest, (sibling level rest).run I environment naturals indices =
      (sibling level .ret).run I environment naturals indices >>= fun bound =>
        (rest bound).run I environment naturals indices)
    (given : ∀ level, level < depthOf length →
      (sibling level .ret).run I environment naturals indices = pure (digests level)) :
    (openingCode width length place item sibling).run I environment naturals indices =
      pure (.tuple [place, item,
        .sequence (Array.ofFn fun level : Fin (depthOf length) => digests level.val)]) := by
  unfold openingCode
  rw [Code.run_each environment naturals sibling
    (fun level => (sibling level .ret).run I environment naturals indices) indices formed,
    mapM_pure_of_mem _ digests (List.range (depthOf length))
      (fun level member => given level (List.mem_range.mp member)), pure_bind]
  simp only [Code.run_compute, Code.run_ret, Expression.value, orEnd, pure_bind,
    range_map_toArray]

/-- A length is at most the leaves of the tree of its depth. -/
theorem length_le_leaves (length : Nat) : length ≤ 2 ^ depthOf length := by
  rw [depthOf_eq_clog]
  exact Nat.le_pow_clog Nat.one_lt_two _

/-- **A round of the loop over the slots at a slot that holds no position**: the carried value
and the opening said at the position zero. -/
theorem askedRound_none (length : Nat) (positive : 0 < length) (itemG : GroundTy)
    (families : environment.families.getD 0 (fun _ => .tuple []) [] = itemG)
    (vector : El I.carrier (.sequence length fun _ => itemG))
    (kept : El I.carrier (keptGround width length)) (carried : Val I.carrier)
    (naturals indices : List Nat) :
    (askedRound width length (encode I.carrier _ vector) (encode I.carrier _ kept) carried
        (.inject 0 (.tuple []))).run I environment naturals indices =
      pure (.tuple [carried, encode I.carrier _
        (openingAtPosition I width length positive itemG vector kept 0)]) := by
  have get := apply_sequenceGet I itemG (⟨0, positive⟩ : Fin length) vector
  rw [show length - 1 - (⟨0, positive⟩ : Fin length).val = length - 1 by simp] at get
  simp only at get
  unfold askedRound
  simp only [Code.run_cases_first, Code.run_compute, Code.run_ret, Expression.value,
    strict_literal, except_map_ok, orEnd, pure_bind, List.mapM_cons, List.mapM_nil,
    sized_literal, except_bind_ok, except_pure_ok, exceptBind_ok, List.map_cons, List.map_nil,
    family_leaf I environment naturals indices itemG families, get]
  rw [openingCode_run I environment width length _ _ _
    (fun level => encode I.carrier (digestType width) (digestValue I width
      (keptDigest I width (encode I.carrier _ kept) level ((0 >>> level) ^^^ 1))))
    naturals indices
    (fun level rest => secondCode_run_bind I environment width _ level _ rest naturals indices)
    (fun level below => secondCode_run I environment width length kept level below naturals
      indices), pure_bind]
  have same : vector ⟨min 0 (length - 1), by omega⟩ = vector ⟨0, positive⟩ :=
    congrArg vector (Fin.ext (Nat.zero_min _))
  simp only [openingAtPosition, same]
  rfl

/-- **A round of the loop over the slots at a slot that holds a position below the length**:
the carried value and the opening said at that position. -/
theorem askedRound_some (length : Nat) (positive : 0 < length) (itemG : GroundTy)
    (families : environment.families.getD 0 (fun _ => .tuple []) [] = itemG)
    (vector : El I.carrier (.sequence length fun _ => itemG))
    (kept : El I.carrier (keptGround width length)) (carried : Val I.carrier)
    (place : Fin length) (naturals indices : List Nat) :
    (askedRound width length (encode I.carrier _ vector) (encode I.carrier _ kept) carried
        (.inject 1 (.nat place.val))).run I environment naturals indices =
      pure (.tuple [carried, encode I.carrier _
        (openingAtPosition I width length positive itemG vector kept place.val)]) := by
  have inside : place.val < 2 ^ depthOf length :=
    lt_of_lt_of_le place.isLt (length_le_leaves length)
  have item := apply_sequenceItem_typed I itemG length vector place
  have leaf := I.apply_boundedLeft length (padCount length) place
  unfold askedRound
  simp only [Code.run_cases_second, Code.run_compute, Code.run_ret, Expression.value,
    orEnd, pure_bind, List.mapM_cons, List.mapM_nil,
    sized_literal, except_bind_ok, except_pure_ok, exceptBind_ok, List.map_cons, List.map_nil,
    family_leaf I environment naturals indices itemG families,
    Interpretation.apply_boundedNatural, item, leaf]
  rw [openingCode_run I environment width length _ _ _
    (fun level => encode I.carrier (digestType width) (digestValue I width
      (keptDigest I width (encode I.carrier _ kept) level ((place.val >>> level) ^^^ 1))))
    naturals indices
    (fun level rest => siblingCode_run_bind I environment width _ level _ _ rest naturals
      indices)
    (fun level below => siblingCode_run I environment width length kept place.val level inside
      below naturals indices), pure_bind]
  have same : vector ⟨min place.val (length - 1), by omega⟩ = vector place :=
    congrArg vector (Fin.ext (Nat.min_eq_left (by omega)))
  simp only [openingAtPosition, same]
  rfl

/-- Rounds whose step performs nothing and gives a value of the round alone: the values of the
rounds, in order. -/
private theorem roundsOver_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (value : Nat → β) : ∀ (items : List α) (start : Nat),
      roundsOver (m := m) (fun round _ (_ : Unit) => pure ((), value round)) start items () =
        pure ((), (List.range' start items.length).map value)
  | [], _ => rfl
  | _ :: rest, start => by
    simp only [roundsOver, pure_bind, roundsOver_pure value rest (start + 1), map_pure,
      List.length_cons, List.range'_succ, List.map_cons]

end OpenRun

/-! ## The two readings of `openAsked` -/

section OpenRelated

open Quod.Datum.Binders

/-- The two readings of the sibling at a level, where what is kept and the position among the
leaves are named in the scope, and what follows is related at every scope that extends it. -/
theorem siblingCode_related {α : Type} (width depth level : Nat) (values : List α)
    (keptLevel leafLevel : Nat) (keptValue leafValue : α)
    (keptNamed : keptLevel < values.length ∧ Names values keptLevel keptValue)
    (leafNamed : leafLevel < values.length ∧ Names values leafLevel leafValue)
    (restLeft : Nat → Code Nat) (restRight : α → Code α)
    (rests : ∀ (deeper : List α) bound, Code.Related (bound :: (deeper ++ values))
      (restLeft (deeper ++ values).length) (restRight bound)) :
    Code.Related values (siblingCode width depth level keptLevel leafLevel restLeft)
      (siblingCode width depth level keptValue leafValue restRight) := by
  unfold siblingCode
  refine .compute (.project keptNamed.2) fun row => ?_
  refine .compute (.function (.cons (leafNamed.2.extend leafNamed.1 [row]) .nil)) fun parts => ?_
  refine .compute (.project (Names.latest _ _)) fun place => ?_
  refine .compute (.function (.cons (Names.latest _ _) .nil)) fun halves => ?_
  refine .compute (.project (Names.latest _ _)) fun above => ?_
  refine .compute (.project ((Names.latest halves _).extend (by simp) [above])) fun side => ?_
  refine .compute (.function (.cons (Names.latest _ _) .nil)) fun other => ?_
  refine .compute (.function (.cons ((Names.latest above _).extend (by simp) [other, side])
    (.cons (Names.latest _ _) .nil))) fun beside => ?_
  refine .compute (.function (.cons ((Names.latest row values).extend (by simp)
    [beside, other, side, above, halves, place, parts]) (.cons (Names.latest _ _) .nil)))
    fun bound => rests [beside, other, side, above, halves, place, parts, row] bound

/-- The two readings of the second digest of a level, where what is kept is named in the scope,
and what follows is related at every scope that extends it. -/
theorem secondCode_related {α : Type} (width depth level : Nat) (values : List α)
    (keptLevel : Nat) (keptValue : α)
    (keptNamed : keptLevel < values.length ∧ Names values keptLevel keptValue)
    (restLeft : Nat → Code Nat) (restRight : α → Code α)
    (rests : ∀ (deeper : List α) bound, Code.Related (bound :: (deeper ++ values))
      (restLeft (deeper ++ values).length) (restRight bound)) :
    Code.Related values (secondCode width depth level keptLevel restLeft)
      (secondCode width depth level keptValue restRight) := by
  unfold secondCode
  refine .compute (.project keptNamed.2) fun row => ?_
  exact .compute (.function (.cons (Names.latest _ _) .nil)) fun bound => rests [row] bound

/-- The two readings of the opening of a position, an item and the siblings given level by
level, where the position and the item are named in the scope and the two readings of the
sibling of a level relate what follows them at every scope that extends the scope. -/
theorem openingCode_related {α : Type} (width length : Nat) (values : List α)
    (placeLevel itemLevel : Nat) (placeValue itemValue : α)
    (placeNamed : placeLevel < values.length ∧ Names values placeLevel placeValue)
    (itemNamed : itemLevel < values.length ∧ Names values itemLevel itemValue)
    (left : Nat → (Nat → Code Nat) → Code Nat) (right : Nat → (α → Code α) → Code α)
    (formed : ∀ (level : Nat) (extra : List α) (restLeft : Nat → Code Nat)
      (restRight : α → Code α),
      (∀ (deeper : List α) bound, Code.Related (bound :: (deeper ++ (extra ++ values)))
        (restLeft (deeper ++ (extra ++ values)).length) (restRight bound)) →
      Code.Related (extra ++ values) (left level restLeft) (right level restRight)) :
    Code.Related values (openingCode width length placeLevel itemLevel left)
      (openingCode width length placeValue itemValue right) := by
  unfold openingCode
  refine Code.Related.each_with_locals (paired := Eq) (extra := [])
    (fun _ _ same extra restLeft restRight rests => ?_) (paired_self _) _ _
    (fun more levels bounds pairs => ?_)
  · subst same
    exact formed _ extra _ _ rests
  · refine .compute (.sequence (NamesAll.of_paired [] pairs)) fun path => ?_
    have placeHere : Names ((path :: more) ++ ([] ++ values)) placeLevel placeValue :=
      Names.extend placeNamed.2 placeNamed.1 _
    have itemHere : Names ((path :: more) ++ ([] ++ values)) itemLevel itemValue :=
      Names.extend itemNamed.2 itemNamed.1 _
    exact .compute (.tuple (.cons placeHere (.cons itemHere (.cons (Names.latest _ _) .nil))))
      fun _ => .ret (Names.latest _ _)

/-- **The two readings of the openings' code are related**: the interpreter at the body of
`openAsked` is the run of its code. -/
theorem openAskedCode_related {α : Type} (width length openings : Nat) (vector kept asked : α) :
    Code.Related [asked, kept, vector] (openAskedCode width length openings (V := Nat) 0 1 2)
      (openAskedCode width length openings vector kept asked) := by
  unfold openAskedCode
  refine .compute (.tuple .nil) fun nothing => ?_
  refine .loop (Names.latest _ _) (.cons rfl .nil) (fun carried => .item fun slot => .code ?_)
    (fun said => .compute (.project (Names.latest _ _)) fun _ => .ret (Names.latest _ _))
  unfold askedRound
  refine .cases rfl (.cons (fun none => ?_) (.cons (fun position => ?_) .nil)) (fun opening => ?_)
  · refine .compute .natural fun place => ?_
    refine .compute (.function (.cons (by rfl) .nil)) fun item => ?_
    refine openingCode_related width length _ _ _ _ _ ⟨by simp, by rfl⟩ ⟨by simp, by rfl⟩ _ _
      (fun level extra restLeft restRight rests => ?_)
    have keptNamed : Names (extra ++ [item, place, none, carried, slot, nothing, asked, kept,
        vector]) 1 kept := Names.extend (by rfl) (by simp) extra
    exact secondCode_related width _ _ _ _ _
      ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, keptNamed⟩
      _ _ rests
  · refine .compute (.function (.cons (Names.latest _ _) .nil)) fun place => ?_
    refine .compute (.function (.cons (by rfl) (.cons (by rfl) .nil))) fun item => ?_
    refine .compute (.function (.cons (by rfl) .nil)) fun leaf => ?_
    refine openingCode_related width length _ _ _ _ _ ⟨by simp, by rfl⟩ ⟨by simp, by rfl⟩ _ _
      (fun level extra restLeft restRight rests => ?_)
    have keptNamed : Names (extra ++ [leaf, item, place, position, carried, slot, nothing,
        asked, kept, vector]) 1 kept := Names.extend (by rfl) (by simp) extra
    have leafNamed : Names (extra ++ [leaf, item, place, position, carried, slot, nothing,
        asked, kept, vector]) 9 leaf := Names.extend (by rfl) (by simp) extra
    exact siblingCode_related width _ _ _ _ _ _ _
      ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, keptNamed⟩
      ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, leafNamed⟩
      _ _ rests
  · exact .compute (.tuple (.cons (by rfl) (.cons (Names.latest _ _) .nil))) fun _ =>
      .ret (Names.latest _ _)

end OpenRelated

/-! ## The law of `openAsked` -/

section Open

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}
  (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) (Asked width) (Digest width))

open Quod.Datum.Binders in
/-- **The law of `openAsked`**: at a vector, a value kept and the positions as the record keeps
them, `openAsked` gives the openings said at the positions read by the tree's index, and
performs nothing, where the interpretation's vocabulary holds the unit's declarations. It asks
no bound on the count of the
positions: positions past the bound are in no slot, and the openings said read the same first
positions. -/
theorem treeOpen_law (profile : Nat) (kind : KindDecl) (item : Ty) (length openings : Nat)
    (shaped : vectorKind? kind = some (item, length)) (declared : v.kind? kind.key = some kind)
    (holds : v.holds (vocabulary width) = true)
    (vector : El a.library.interpretation.carrier (.sequence length fun _ => item.eval [] [] []))
    (kept : El a.library.interpretation.carrier (keptGround width length))
    (positions : List (QueryPosition a.library.interpretation ⟨kind.key, [], []⟩)) :
    meaning a.library.interpretation
        (treeProverPrograms profile width item length openings).openAsked
        [] [encode a.library.interpretation.carrier _ vector,
          encode a.library.interpretation.carrier (keptGround width length) kept,
          encode a.library.interpretation.carrier _
            (QuodLibrary.Provider.recordedSlots a.library.interpretation ⟨kind.key, [], []⟩
              openings (positions.map (·.val)))] =
      pure (encode a.library.interpretation.carrier _
        (treeSaid a.library.interpretation width length openings (vectorKind_length_pos shaped)
          (item.eval [] [] []) vector kept
          (positions.map ((chunkChecking a.library.interpretation profile width).index
            ⟨kind.key, [], []⟩)))) := by
  show meaning a.library.interpretation (openAskedAt width item length openings) [] _ = _
  unfold openAskedAt
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil]
  unfold eval
  have cond : (v.holds (openAskedDef width length openings).vocabulary &&
      ([] : List Nat).length == (openAskedDef width length openings).signature.naturals &&
      [encode a.library.interpretation.carrier (.sequence length fun _ => item.eval [] [] [])
          vector,
        encode a.library.interpretation.carrier (keptGround width length) kept,
        encode a.library.interpretation.carrier _
          (QuodLibrary.Provider.recordedSlots a.library.interpretation ⟨kind.key, [], []⟩ openings
            (positions.map (·.val)))].length ==
        (openAskedDef width length openings).signature.parameters.length) = true := by
    simp [openAskedDef, holds]
  simp only [cond, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  rw [show (openAskedDef width length openings).body =
      (openAskedCode width length openings (V := Nat) 0 1 2).body
        [encode a.library.interpretation.carrier _
          (QuodLibrary.Provider.recordedSlots a.library.interpretation ⟨kind.key, [], []⟩ openings
            (positions.map (·.val))),
        encode a.library.interpretation.carrier (keptGround width length) kept,
        encode a.library.interpretation.carrier (.sequence length fun _ => item.eval [] [] [])
          vector].length from rfl,
    Quod.Datum.Binders.Code.adequate_body _ _ []
      (openAskedCode_related width length openings _ _ _) []]
  have positive := vectorKind_length_pos shaped
  have types := (vectorShape shaped).types declared
  unfold openAskedCode
  simp only [Code.run_compute, Expression.value, orEnd, pure_bind]
  rw [Code.run_loop_over _ [] (σ := Unit)
    (fun _ => (Val.tuple [] : Val a.library.interpretation.carrier))
    (encode a.library.interpretation.carrier (.tuple [.nat, item.eval [] [] [],
      .sequence (depthOf length) fun _ => digestType width]))
    _ _ _ _ _ _ [] openings (by simp only [sized_literal])
    (QuodLibrary.Provider.recordedSlots a.library.interpretation ⟨kind.key, [], []⟩ openings
      (positions.map (·.val)))
    (fun round _ _ => pure ((), openingAtPosition a.library.interpretation width length positive
      (item.eval [] [] []) vector kept (slotPosition (positions.map
        ((chunkChecking a.library.interpretation profile width).index ⟨kind.key, [], []⟩))
        round)))
    ?each ()]
  · rw [roundsOver_pure, pure_bind]
    simp only [Code.run_compute, Code.run_ret, Expression.value, projectAt, orEnd, inScope,
      List.getElem?_cons_succ, List.getElem?_cons_zero, bind_pure]
    rw [List.length_ofFn, List.map_map, ← List.range_eq_range', range_map_toArray]
    rfl
  · intro index carried
    rw [pure_bind]
    simp only [Round.run]
    by_cases asked : index.val < positions.length
    · obtain ⟨place, natural⟩ := encode_bounded _ length (vectorLabel_index shaped declared)
        (positions[index.val]'asked).val
      have slot : encode a.library.interpretation.carrier
          (.variant [.tuple [], (⟨kind.key, [], []⟩ : OracleLabel).index v])
          (itemAt (QuodLibrary.Provider.recordedSlots a.library.interpretation ⟨kind.key, [], []⟩
            openings (positions.map (·.val))) index) = .inject 1 (.nat place.val) := by
        have entry : (positions.map (·.val))[index.val]? =
            some (positions[index.val]'asked).val := by
          simp only [List.getElem?_map, List.getElem?_eq_getElem asked, Option.map_some]
        unfold itemAt QuodLibrary.Provider.recordedSlots
        rw [entry]
        exact congrArg (Val.inject 1) natural
      have at_slot : slotPosition (positions.map
          ((chunkChecking a.library.interpretation profile width).index ⟨kind.key, [], []⟩))
          index.val = place.val := by
        simp only [slotPosition, List.getElem?_map, List.getElem?_eq_getElem asked,
          Option.map_some, Option.getD_some]
        exact vectorIndex_of_nat _ natural (by rw [types.2]; exact place.isLt)
      rw [slot, askedRound_some _ _ width length positive (item.eval [] [] []) rfl vector kept _
        place [] _, at_slot]
    · have slot : encode a.library.interpretation.carrier
          (.variant [.tuple [], (⟨kind.key, [], []⟩ : OracleLabel).index v])
          (itemAt (QuodLibrary.Provider.recordedSlots a.library.interpretation ⟨kind.key, [], []⟩
            openings (positions.map (·.val))) index) = .inject 0 (.tuple []) := by
        have entry : (positions.map (·.val))[index.val]? = none := by
          simp only [List.getElem?_map, Option.map_eq_none_iff, List.getElem?_eq_none_iff]
          omega
        unfold itemAt QuodLibrary.Provider.recordedSlots
        rw [entry]
        rfl
      have at_slot : slotPosition (positions.map
          ((chunkChecking a.library.interpretation profile width).index ⟨kind.key, [], []⟩))
          index.val = 0 := by
        simp [slotPosition, asked]
      rw [slot, askedRound_none _ _ width length positive (item.eval [] [] []) rfl vector kept _
        [] _, at_slot]

end Open

end

end QuodLibrary.Tree
