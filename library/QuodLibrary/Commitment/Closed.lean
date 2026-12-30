module

public import QuodLibrary.Commitment.Law

/-!
# Closed programs and lists as values

The three programs of a kind of commitment are closed: they call no program and stand under no
package (`Resolved.closed`). **The meaning of a closed program is its body evaluated in the empty
environment** (`interpret`), at values for its parameters. A list of values, taken as a sequence of
its length, is written as the sequence of its values written (`encode_list`).
-/

@[expose] public section

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum

variable {v : Vocabulary} {I : Interpretation v} {ns : List Nat}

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
theorem encode_list {type : GroundTy} (xs : List (El I.carrier type)) :
    encode I.carrier (.sequence xs.length (fun _ => type)) (fun i => xs[i]) =
      .sequence (xs.map (encode I.carrier type)).toArray := by
  have listed : (List.ofFn fun i : Fin xs.length => encode I.carrier type xs[i]) =
      xs.map (encode I.carrier type) := by
    apply List.ext_getElem <;> simp
  simp only [encode, ← List.toArray_ofFn, listed]

end QuodLibrary.Commitment

end
