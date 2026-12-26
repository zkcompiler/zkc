module

public import QuodSchemes.OpenedEntry.Protocol
public import QuodLibrary.Commitment.Tagged
import Quod.Bytes.Frame
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Value

/-!
# An entry opened: the meaning of the relation

The relation's code reads the entries of the witness one by one at positions known statically
(`Core.sequenceGet`, `apply_get`) and tests each for zero by the core's equality of data
(`Protocol.zero_law`). Its meaning is the claim and whether every entry is zero
(`relation_meaning`). So a true claim is in the relation with a witness exactly where every entry
of the witness is zero (`relates_iff`): with the vector of zeros and no other (`relates_zeros`,
`valid_true`); a false claim with none (`not_relates_false`).
-/

namespace QuodSchemes.OpenedEntry.Relation

open Demonstrandum Quod.Datum QuodSchemes.OpenedEntry.Protocol

@[expose] public section

variable {I : Interpretation vocabulary}

/-- The scheme's witness: the vector. -/
abbrev witnessType : GroundTy := vector.eval [] [] []

/-- The entry of a witness at a position. -/
def entryOf (witness : El I.carrier witnessType) (place : Fin length) : Nat := witness place

/-- **The core's item at a position known statically**, applied through an interpretation to a
witness: the entry there. -/
theorem apply_get (witness : El I.carrier witnessType) (place : Fin length) :
    I.apply Core.sequenceGet.key ⟨[place.val, length - 1 - place.val], [fun _ => .nat]⟩
      [encode I.carrier witnessType witness] = .ok (.nat (entryOf witness place)) := by
  rcases place with ⟨_ | _ | _ | _ | _, below⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd below (by simp [length])

/-- Whether every entry of a witness is zero. -/
def allZero (witness : El I.carrier witnessType) : Bool :=
  decide (entryOf witness ⟨0, by decide⟩ = 0) && decide (entryOf witness ⟨1, by decide⟩ = 0) &&
    decide (entryOf witness ⟨2, by decide⟩ = 0) && decide (entryOf witness ⟨3, by decide⟩ = 0)

/-- **The meaning of the relation**: the claim, and whether every entry of the witness is
zero. -/
theorem relation_meaning (claim : Bool) (witness : El I.carrier witnessType) :
    meaning I Zero.linked [] [.bool claim, encode I.carrier witnessType witness] =
      pure (.bool (claim && allZero witness)) := by
  unfold Zero.linked
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  have holds : vocabulary.holds Zero.code.vocabulary = true := by decide +kernel
  rw [ite_eq_left_iff.mpr (fun no => absurd (by rw [holds]; rfl) no)]
  have zeroValue : (Val.nat <$> strict [] [] (NatExpr.literal 0) :
      Except Ending (Val I.carrier)) = .ok (.nat 0) := rfl
  have sizedAt : ∀ position rest : Nat, List.mapM (sized [] [])
      [Size.literal position, Size.literal rest] =
        (.ok [position, rest] : Except Ending (List Nat)) := fun position rest => by
    simp only [List.mapM_cons, List.mapM_nil, sized_literal]
    rfl
  have sizedNone : List.mapM (sized [] []) ([] : List Size) =
      (.ok [] : Except Ending (List Nat)) := rfl
  have getAt : ∀ (position rest : Nat) (whole : position + rest + 1 = length),
      I.apply Core.sequenceGet.key ⟨[position, rest],
        List.map (Ty.family [] [] []) [Ty.nat]⟩ [encode I.carrier witnessType witness] =
        .ok (.nat (entryOf witness ⟨position, by omega⟩)) := by
    intro position rest whole
    obtain rfl : rest = 3 - position := by simp only [length] at whole; omega
    rcases position with _ | _ | _ | _ | _ <;> first | rfl | (simp only [length] at whole; omega)
  simp only [Zero.code, show key% "sequence.get" = Core.sequenceGet.key from rfl,
    show key% "data.eq" = Core.dataEq.key from rfl,
    evalBody_mk, evalStatements_cons, evalStatement_compute, evalExpression,
    zeroValue, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, valuesAt,
    List.getElem?_cons_succ, List.getElem?_cons_zero, inScope,
    Quod.Datum.Bytes.ok_bind, orEnd, pure_bind, sizedAt, sizedNone, getAt 0 3 rfl, zero_law I]
  by_cases z0 : entryOf witness ⟨0, by decide⟩ = 0 <;>
  by_cases z1 : entryOf witness ⟨1, by decide⟩ = 0 <;>
  by_cases z2 : entryOf witness ⟨2, by decide⟩ = 0 <;>
  by_cases z3 : entryOf witness ⟨3, by decide⟩ = 0 <;>
  cases claim <;>
  · repeat (first
      | rw [evalStatement_branch_boolean _ _ _ _ _ _ _ _ _ rfl]
      | simp only [z0, z1, z2, z3, eq_self, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, evalArm_succ, evalArm_zero, evalBody_mk, evalStatements_cons,
          evalStatements_nil, evalStatement_compute, evalExpression, valuesAt,
          List.getElem?_cons_succ, List.getElem?_cons_zero, inScope,
          Quod.Datum.Bytes.ok_bind, orEnd, pure_bind, sizedAt, sizedNone, zero_law I,
          getAt 1 2 rfl, getAt 2 1 rfl, getAt 3 0 rfl])
    simp [allZero, z0, z1, z2, z3]

theorem allZero_iff (witness : El I.carrier witnessType) :
    allZero witness = true ↔ ∀ place : Fin length, entryOf witness place = 0 := by
  constructor
  · intro found place
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq] at found
    obtain ⟨⟨⟨z0, z1⟩, z2⟩, z3⟩ := found
    rcases place with ⟨_ | _ | _ | _ | _, below⟩
    · exact z0
    · exact z1
    · exact z2
    · exact z3
    · exact absurd below (by simp [length])
  · intro zero
    simp only [allZero, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨zero _, zero _⟩, zero _⟩, zero _⟩

/-- **A claim is in the relation with a witness exactly where it is true and every entry of the
witness is zero.** -/
theorem relates_iff (claim : Bool) (witness : El I.carrier witnessType) :
    inRelation I Zero.linked [] .bool witnessType claim witness ↔
      claim = true ∧ ∀ place : Fin length, entryOf witness place = 0 := by
  unfold inRelation relates
  rw [show encode I.carrier .bool claim = .bool claim from rfl, relation_meaning,
    ← allZero_iff]
  constructor
  · intro same
    simp only [OracleComp.pure_inj, Val.bool.injEq] at same
    exact Bool.and_eq_true_iff.mp same
  · intro both
    rw [Bool.and_eq_true_iff.mpr both]

/-- The vector of zeros. -/
def zeroVector : El I.carrier witnessType := fun _ => (0 : Nat)

/-- A true claim is in the relation with the vector of zeros. -/
theorem relates_zeros :
    inRelation I Zero.linked [] .bool witnessType true (zeroVector (I := I)) :=
  (relates_iff true _).mpr ⟨rfl, fun _ => rfl⟩

/-- A claim is in the relation with no witness that has an entry other than zero. -/
theorem not_relates_of_entry (claim : Bool) (witness : El I.carrier witnessType)
    (place : Fin length) (other : entryOf witness place ≠ 0) :
    ¬ inRelation I Zero.linked [] .bool witnessType claim witness :=
  fun related => other (((relates_iff claim witness).mp related).2 place)

/-- A false claim is in the relation with no witness. -/
theorem not_relates_false (witness : El I.carrier witnessType) :
    ¬ inRelation I Zero.linked [] .bool witnessType false witness :=
  fun related => absurd ((relates_iff false witness).mp related).1 (by decide)

/-- A true claim is valid, at any tag: the vector of zeros is a witness. -/
theorem valid_true (tag : List UInt8) :
    QuodLibrary.Commitment.taggedValid I Zero.linked [] .bool witnessType
      ((tag, true) : List UInt8 × El I.carrier .bool) :=
  ⟨zeroVector, relates_zeros⟩

/-- A false claim is not valid, at any tag. -/
theorem not_valid_false (tag : List UInt8) :
    ¬ QuodLibrary.Commitment.taggedValid I Zero.linked [] .bool witnessType
      ((tag, false) : List UInt8 × El I.carrier .bool) :=
  fun ⟨witness, related⟩ => not_relates_false witness related

end

end QuodSchemes.OpenedEntry.Relation
