module

public import QuodLibrary.Tree.Prover.Kept
public import QuodLibrary.Provider.Prover.Share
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
code are related (`openAskedCode_related`): a sibling binds four values before the digest that
it passes on, so the statements of the levels are related by the rule of code that binds a
variable for each item of a list whose statements bind values of their own
(`Quod.Datum.Binders.Code.Related.each_with_locals`). The loop over the slots
(`Quod.Datum.Binders.Code.run_loop_over`) runs a round at each slot (`askedRound_run`): the
position opened there (`openedAt_some`, `openedAt_none`), and at each level the digest kept at
the place of the sibling (`siblingCode_run`), which the unit's function of the place of a sibling
gives and which is a place of that level where the position is a position of the tree
(`siblingPlace_below`).

The law asks the interpretation's vocabulary to hold the unit's declarations with the place of a
sibling, and that function's meaning. It asks no bound on the count of the positions, which the
share's law of `openAsked` takes: positions past the bound are in no slot, and the openings said
read the same first positions.

SKELETON: real.
-/

namespace QuodLibrary.Tree

open Quod.Datum Demonstrandum OracleSpec OracleComp QuodLibrary.Transport QuodLibrary.Provider

public section

/-! ## The run of `openAsked` -/

section OpenRun

open Quod.Datum.Binders

variable {v : Vocabulary} (I : Interpretation v) (environment : Environment I) (width : Nat)

/-- The run of a branch on any value of a variant. -/
private theorem run_cases_any (type : Ty) (subject : Val I.carrier)
    (arms : List (Val I.carrier → Code (Val I.carrier)))
    (rest : Val I.carrier → Code (Val I.carrier)) (naturals indices : List Nat) :
    (Code.cases type subject arms rest).run I environment naturals indices =
      (match subject with
        | .inject position payload =>
          Code.runCase I environment naturals arms position payload indices
        | _ => Demonstrandum.exit .fault) >>= fun bound =>
        (rest bound).run I environment naturals indices := by
  cases subject <;> rfl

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

/-- The sibling of a level, followed by code, is the sibling and then that code. -/
theorem siblingCode_run_bind (depth level : Nat) (kept place : Val I.carrier)
    (rest : Val I.carrier → Code (Val I.carrier)) (naturals indices : List Nat) :
    (siblingCode width depth level kept place rest).run I environment naturals indices =
      (siblingCode width depth level kept place .ret).run I environment naturals indices >>=
        fun bound => (rest bound).run I environment naturals indices := by
  simp only [siblingCode, digestAt, Code.run_compute, Code.run_ret, run_cases_any,
    bind_assoc, pure_bind]

/-- **The sibling of a level below the depth**, at what is kept and a position of the tree: the
digest kept at the place of the sibling, read as the openings said read it. -/
theorem siblingCode_run (sibling : ∀ position level : Nat,
      I.apply siblingPlace.key ⟨[], []⟩ [.nat position, .nat level] =
        .ok (.nat ((position >>> level) ^^^ 1)))
    (length : Nat) (kept : El I.carrier (keptGround width length)) (position level : Nat)
    (inside : position < 2 ^ depthOf length) (below : level < depthOf length)
    (naturals indices : List Nat) :
    (siblingCode width (depthOf length) level (encode I.carrier _ kept) (.nat position)
        .ret).run I environment naturals indices =
      pure (encode I.carrier (digestType width) (digestValue I width
        (keptDigest I width (encode I.carrier _ kept) level ((position >>> level) ^^^ 1)))) := by
  obtain ⟨row, found⟩ := keptRow I width length kept level (Nat.le_of_lt below)
  have place := siblingPlace_below (depthOf length) level position inside below
  have digest := keptDigest_row I width length kept level row found ⟨_, place⟩
  have item := apply_sequenceItem_typed I (digestType width) _ row ⟨_, place⟩
  unfold siblingCode digestAt
  simp only [Code.run_compute, Code.run_ret, Expression.value, projectAt,
    show encode I.carrier (keptGround width length) kept =
      .tuple (encodeAll I.carrier _ (itemsOf kept)) from rfl, found, inScope, orEnd, pure_bind,
    strict_literal, except_map_ok, QuodLibrary.Tree.noStatics, List.mapM_nil, List.mapM_cons,
    List.map_nil, List.map_cons, sized_literal, except_bind_ok, except_pure_ok, exceptBind_ok,
    sibling, Interpretation.apply_boundedOf, place, ↓reduceIte, Code.run_cases_second,
    family_digest, item]
  change _ = pure (encode I.carrier (digestType width) (digestValue I width
    (keptDigest I width (encode I.carrier _ kept) level
      (⟨(position >>> level) ^^^ 1, place⟩ : Fin (levelCount (depthOf length) level)).val)))
  rw [digest, digestValue_digestOfValue]

/-- The family of an item, the code's one family, is the item's ground type. -/
private theorem family_leaf (naturals indices : List Nat) (itemG : GroundTy)
    (families : environment.families.getD 0 (fun _ => .tuple []) [] = itemG) :
    Ty.family naturals environment.families indices leafType = fun _ => itemG := by
  funext arguments
  simp only [Ty.family, leafType, Ty.eval, List.map_nil, families]

/-- The position opened at a slot, followed by code, is the position and then that code. -/
theorem openedAt_run_bind (length : Nat) (vector slot : Val I.carrier)
    (rest : Val I.carrier → Code (Val I.carrier)) (naturals indices : List Nat) :
    (openedAt length vector slot rest).run I environment naturals indices =
      (openedAt length vector slot .ret).run I environment naturals indices >>=
        fun bound => (rest bound).run I environment naturals indices := by
  simp only [openedAt, run_cases_any, Code.run_ret, bind_pure]

/-- **At a slot that holds no position**, the position zero and the first item. -/
theorem openedAt_none (length : Nat) (positive : 0 < length) (itemG : GroundTy)
    (families : environment.families.getD 0 (fun _ => .tuple []) [] = itemG)
    (vector : El I.carrier (.sequence length fun _ => itemG)) (naturals indices : List Nat) :
    (openedAt length (encode I.carrier _ vector) (.inject 0 (.tuple [])) .ret).run I
        environment naturals indices =
      pure (.tuple [.nat 0, encode I.carrier itemG (vector ⟨0, positive⟩)]) := by
  have get := apply_sequenceGet I itemG (⟨0, positive⟩ : Fin length) vector
  rw [show length - 1 - (⟨0, positive⟩ : Fin length).val = length - 1 by simp] at get
  unfold openedAt
  simp only [Code.run_cases_first, Code.run_compute, Code.run_ret, Expression.value,
    strict_literal, except_map_ok, orEnd, pure_bind, List.mapM_cons, List.mapM_nil,
    sized_literal, except_bind_ok, except_pure_ok, exceptBind_ok, List.map_cons, List.map_nil,
    family_leaf I environment naturals indices itemG families]
  simp only at get
  simp only [get, pure_bind]
  rfl

/-- **At a slot that holds a position below the length**, the position and the item there. -/
theorem openedAt_some (length : Nat) (itemG : GroundTy)
    (families : environment.families.getD 0 (fun _ => .tuple []) [] = itemG)
    (vector : El I.carrier (.sequence length fun _ => itemG)) (place : Fin length)
    (naturals indices : List Nat) :
    (openedAt length (encode I.carrier _ vector) (.inject 1 (.nat place.val)) .ret).run I
        environment naturals indices =
      pure (.tuple [.nat place.val, encode I.carrier itemG (vector place)]) := by
  have item := apply_sequenceItem_typed I itemG length vector place
  unfold openedAt
  simp only [Code.run_cases_second, Code.run_compute, Code.run_ret, Expression.value,
    orEnd, pure_bind, List.mapM_cons, List.mapM_nil,
    sized_literal, except_bind_ok, except_pure_ok, exceptBind_ok, List.map_cons, List.map_nil,
    family_leaf I environment naturals indices itemG families,
    Interpretation.apply_boundedNatural, item]
  rfl

/-- A length is at most the leaves of the tree of its depth. -/
theorem length_le_leaves (length : Nat) : length ≤ 2 ^ depthOf length := by
  rw [depthOf_eq_clog]
  exact Nat.le_pow_clog Nat.one_lt_two _

/-- A list of a range, mapped, as an array of its positions. -/
private theorem range_map_toArray {α : Type} (count : Nat) (change : Nat → α) :
    ((List.range count).map change).toArray =
      Array.ofFn fun place : Fin count => change place.val := by
  rw [← List.toArray_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

/-- **The opening said at a position**: the position, the item there (the last past the length)
and the digests kept at the places of the siblings of its path, from the leaf up. -/
def openingAtPosition (length : Nat) (positive : 0 < length) (itemG : GroundTy)
    (vector : El I.carrier (.sequence length fun _ => itemG))
    (kept : El I.carrier (keptGround width length)) (position : Nat) :
    El I.carrier (.tuple [.nat, itemG, .sequence (depthOf length) fun _ => digestType width]) :=
  (position, vector ⟨min position (length - 1), by omega⟩,
    fun level => digestValue I width (keptDigest I width (encode I.carrier _ kept) level.val
      ((position >>> level.val) ^^^ 1)), ())

/-- **A round of the loop over the slots**, at a slot whose position opened is below the length:
the carried value and the opening said at that position. -/
theorem askedRound_run (sibling : ∀ position level : Nat,
      I.apply siblingPlace.key ⟨[], []⟩ [.nat position, .nat level] =
        .ok (.nat ((position >>> level) ^^^ 1)))
    (length : Nat) (positive : 0 < length) (itemG : GroundTy)
    (vector : El I.carrier (.sequence length fun _ => itemG))
    (kept : El I.carrier (keptGround width length)) (carried slot : Val I.carrier)
    (position : Nat) (below : position < length) (naturals indices : List Nat)
    (opened : (openedAt length (encode I.carrier _ vector) slot .ret).run I environment naturals
        indices =
      pure (.tuple [.nat position, encode I.carrier itemG (vector ⟨position, below⟩)])) :
    (askedRound width length (encode I.carrier _ vector) (encode I.carrier _ kept) carried
        slot).run I environment naturals indices =
      pure (.tuple [carried, encode I.carrier _
        (openingAtPosition I width length positive itemG vector kept position)]) := by
  have inside : position < 2 ^ depthOf length := lt_of_lt_of_le below (length_le_leaves length)
  unfold askedRound
  rw [openedAt_run_bind, opened, pure_bind]
  simp only [Code.run_compute, Expression.value, projectAt, inScope, orEnd,
    List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind]
  rw [Code.run_each environment naturals
    (fun level rest => siblingCode width (depthOf length) level (encode I.carrier _ kept)
      (.nat position) rest)
    (fun level => (siblingCode width (depthOf length) level (encode I.carrier _ kept)
      (.nat position) .ret).run I environment naturals indices) indices
    (fun level rest => siblingCode_run_bind I environment width _ level _ _ rest naturals
      indices)]
  rw [mapM_pure_of_mem _ (fun level => encode I.carrier (digestType width) (digestValue I width
      (keptDigest I width (encode I.carrier _ kept) level ((position >>> level) ^^^ 1))))
    (List.range (depthOf length)) (fun level member => siblingCode_run I environment width
      sibling length kept position level inside (List.mem_range.mp member) naturals indices),
    pure_bind]
  simp only [Code.run_compute, Code.run_ret, Expression.value, orEnd, pure_bind,
    range_map_toArray]
  have same : vector ⟨min position (length - 1), by omega⟩ = vector ⟨position, below⟩ :=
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

/-- The two readings of the sibling at a level, where what is kept and the position are named
in the scope, and what follows is related at every scope that extends it. -/
theorem siblingCode_related {α : Type} (width depth level : Nat) (values : List α)
    (keptLevel placeLevel : Nat) (keptValue placeValue : α)
    (keptNamed : keptLevel < values.length ∧ Names values keptLevel keptValue)
    (placeNamed : placeLevel < values.length ∧ Names values placeLevel placeValue)
    (restLeft : Nat → Code Nat) (restRight : α → Code α)
    (rests : ∀ (deeper : List α) bound, Code.Related (bound :: (deeper ++ values))
      (restLeft (deeper ++ values).length) (restRight bound)) :
    Code.Related values (siblingCode width depth level keptLevel placeLevel restLeft)
      (siblingCode width depth level keptValue placeValue restRight) := by
  unfold siblingCode digestAt
  refine .compute (.project keptNamed.2) fun row => ?_
  refine .compute .natural fun height => ?_
  refine .compute (.function (.cons (placeNamed.2.extend placeNamed.1 [height, row])
    (.cons (Names.latest _ _) .nil))) fun beside => ?_
  refine .compute (.function (.cons (Names.latest _ _) .nil)) fun found => ?_
  refine .cases (Names.latest _ _)
    (.cons (fun _ => rejected_related _ _) (.cons (fun position => ?_) .nil))
    (fun bound => rests [found, beside, height, row] bound)
  refine .compute (.function (.cons ?_ (.cons (Names.latest _ _) .nil))) fun _ =>
    .ret (Names.latest _ _)
  exact (Names.latest row values).extend (by simp) [position, found, beside, height]

/-- **The two readings of the openings' code are related**: the interpreter at the body of
`openAsked` is the run of its code. -/
theorem openAskedCode_related {α : Type} (width length openings : Nat) (vector kept asked : α) :
    Code.Related [asked, kept, vector] (openAskedCode width length openings (V := Nat) 0 1 2)
      (openAskedCode width length openings vector kept asked) := by
  unfold openAskedCode
  refine .compute (.tuple .nil) fun nothing => ?_
  refine .loop (Names.latest _ _) (.cons rfl .nil) (fun carried => .item fun slot => .code ?_)
    (fun said => .compute (.project (Names.latest _ _)) fun _ => .ret (Names.latest _ _))
  unfold askedRound openedAt
  refine .cases rfl (.cons (fun _ => ?_) (.cons (fun _ => ?_) .nil)) (fun opened => ?_)
  · repeat (first | intro _ | exact rfl | constructor)
  · repeat (first | intro _ | exact rfl | constructor)
  · refine .compute (.project rfl) fun place => .compute (.project rfl) fun item => ?_
    refine Code.Related.each_with_locals (paired := Eq) (extra := [])
      (fun _ _ same extra restLeft restRight rests => ?_) (paired_self _) _ _
      (fun more levels bounds pairs => ?_)
    · subst same
      have keptNamed : Names (extra ++ ([] ++ [item, place, opened, carried, slot, nothing,
          asked, kept, vector])) 1 kept := Names.extend (by rfl) (by simp) extra
      have placeNamed : Names (extra ++ ([] ++ [item, place, opened, carried, slot, nothing,
          asked, kept, vector])) 7 place := Names.extend (by rfl) (by simp) extra
      exact siblingCode_related width _ _ _ _ _ _ _
        ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, keptNamed⟩
        ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega, placeNamed⟩
        _ _ rests
    · refine .compute (.sequence (NamesAll.of_paired [] pairs)) fun path => ?_
      have placeNamed : Names ((path :: more) ++ ([] ++ [item, place, opened, carried, slot,
          nothing, asked, kept, vector])) 7 place := Names.extend (by rfl) (by simp) _
      have itemNamed : Names ((path :: more) ++ ([] ++ [item, place, opened, carried, slot,
          nothing, asked, kept, vector])) 8 item := Names.extend (by rfl) (by simp) _
      refine .compute (.tuple (.cons placeNamed (.cons itemNamed
        (.cons (Names.latest _ _) .nil)))) fun opening => ?_
      have carriedNamed : Names ((opening :: path :: more) ++ ([] ++ [item, place, opened,
          carried, slot, nothing, asked, kept, vector])) 5 carried :=
        Names.extend (by rfl) (by simp) _
      exact .compute (.tuple (.cons carriedNamed (.cons (Names.latest _ _) .nil))) fun _ =>
        .ret (Names.latest _ _)

end OpenRelated

/-! ## The law of `openAsked` -/

section Open

variable {v : Vocabulary} {width lineWidth lineCapacity : Nat}
  (a : ProviderTable v ByteArray (Seed lineWidth lineCapacity) (Asked width) (Digest width))

open Quod.Datum.Binders in
/-- **The law of `openAsked`**: at a vector, a value kept and the positions as the record keeps
them, `openAsked` gives the openings said at the positions read by the tree's index, and
performs nothing, where the interpretation's vocabulary holds the unit's declarations with the
place of a sibling and that function has its meaning. It asks no bound on the count of the
positions: positions past the bound are in no slot, and the openings said read the same first
positions. -/
theorem treeOpen_law (profile : Nat) (kind : KindDecl) (item : Ty) (length openings : Nat)
    (shaped : vectorKind? kind = some (item, length)) (declared : v.kind? kind.key = some kind)
    (holds : v.holds (unitVocabulary width) = true)
    (sibling : ∀ position level : Nat,
      a.library.interpretation.apply siblingPlace.key ⟨[], []⟩ [.nat position, .nat level] =
        .ok (.nat ((position >>> level) ^^^ 1)))
    (vector : El a.library.interpretation.carrier (.sequence length fun _ => item.eval [] [] []))
    (kept : El a.library.interpretation.carrier (keptGround width length))
    (positions : List (QueryPosition a.library.interpretation ⟨kind.key, [], []⟩)) :
    meaning a.library.interpretation
        (treeProverPrograms profile width item length openings).openAsked
        [] [encode a.library.interpretation.carrier _ vector,
          encode a.library.interpretation.carrier (keptGround width length) kept,
          encode a.library.interpretation.carrier _
            (QuodLibrary.Provider.askedSlots a.library.interpretation ⟨kind.key, [], []⟩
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
          (QuodLibrary.Provider.askedSlots a.library.interpretation ⟨kind.key, [], []⟩ openings
            (positions.map (·.val)))].length ==
        (openAskedDef width length openings).signature.parameters.length) = true := by
    simp [openAskedDef, holds]
  simp only [cond, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append]
  rw [show (openAskedDef width length openings).body =
      (openAskedCode width length openings (V := Nat) 0 1 2).body
        [encode a.library.interpretation.carrier _
          (QuodLibrary.Provider.askedSlots a.library.interpretation ⟨kind.key, [], []⟩ openings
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
    (QuodLibrary.Provider.askedSlots a.library.interpretation ⟨kind.key, [], []⟩ openings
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
          (itemAt (QuodLibrary.Provider.askedSlots a.library.interpretation ⟨kind.key, [], []⟩
            openings (positions.map (·.val))) index) = .inject 1 (.nat place.val) := by
        have entry : (positions.map (·.val))[index.val]? =
            some (positions[index.val]'asked).val := by
          simp only [List.getElem?_map, List.getElem?_eq_getElem asked, Option.map_some]
        unfold itemAt QuodLibrary.Provider.askedSlots
        rw [entry]
        exact congrArg (Val.inject 1) natural
      have at_slot : slotPosition (positions.map
          ((chunkChecking a.library.interpretation profile width).index ⟨kind.key, [], []⟩))
          index.val = place.val := by
        simp only [slotPosition, List.getElem?_map, List.getElem?_eq_getElem asked,
          Option.map_some, Option.getD_some]
        exact vectorIndex_of_nat _ natural (by rw [types.2]; exact place.isLt)
      rw [slot, askedRound_run _ _ width sibling length positive (item.eval [] [] [])
        vector kept _ _ place.val place.isLt [] _
        (openedAt_some _ _ length (item.eval [] [] []) rfl vector place [] _), at_slot]
    · have slot : encode a.library.interpretation.carrier
          (.variant [.tuple [], (⟨kind.key, [], []⟩ : OracleLabel).index v])
          (itemAt (QuodLibrary.Provider.askedSlots a.library.interpretation ⟨kind.key, [], []⟩
            openings (positions.map (·.val))) index) = .inject 0 (.tuple []) := by
        have entry : (positions.map (·.val))[index.val]? = none := by
          simp only [List.getElem?_map, Option.map_eq_none_iff, List.getElem?_eq_none_iff]
          omega
        unfold itemAt QuodLibrary.Provider.askedSlots
        rw [entry]
        rfl
      have at_slot : slotPosition (positions.map
          ((chunkChecking a.library.interpretation profile width).index ⟨kind.key, [], []⟩))
          index.val = 0 := by
        simp [slotPosition, asked]
      rw [slot, askedRound_run _ _ width sibling length positive (item.eval [] [] [])
        vector kept _ _ 0 positive [] _
        (openedAt_none _ _ length positive (item.eval [] [] []) rfl vector [] _), at_slot]

end Open

end

end QuodLibrary.Tree
