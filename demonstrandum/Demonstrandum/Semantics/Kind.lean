module

public import Demonstrandum.Semantics.Spec.Kind
public import Demonstrandum.Semantics.Signature

/-!
# Laws of the read of a kind

The read of a kind of oracle message is the function that the kind's key names: what code
computes by that key, on a payload and a position as they are written, is the read written.
-/

namespace Demonstrandum

open Quod.Datum

variable {vocabulary : Vocabulary}

public section

/-- From a function that reads as the kind says, the read is that function's. -/
theorem readFrom_some {carrier : Carriers} (kind : KindDecl) (statics : Statics)
    (declaration : FunctionDecl) (meaning : FunctionMeaning carrier declaration)
    (reads : declaration.readsAs kind = true)
    (held : ∃ (other : FunctionDecl) (typed : FunctionMeaning carrier other),
      (some ⟨declaration, meaning⟩ :
        Option ((declaration : FunctionDecl) × FunctionMeaning carrier declaration)) =
          some ⟨other, typed⟩ ∧ other.readsAs kind = true) :
    readFrom kind statics (some ⟨declaration, meaning⟩) held =
      readOf kind declaration meaning reads statics := by
  show (if shape : declaration.readsAs kind = true then
      readOf kind declaration meaning shape statics else _) = _
  rw [dite_eq_left_of_eq_true (eq_true reads)]

/-- What code computes by the key of a kind's read, on a payload and a position as they are
written, is the read written: one function, and no law between two holders. -/
theorem Interpretation.apply_read (I : Interpretation vocabulary) (kind : KindDecl)
    (reads : vocabulary.reads kind = true) (statics : Statics)
    (payload : El I.carrier (statics.ground kind.payload))
    (index : El I.carrier (statics.ground kind.index)) :
    I.apply kind.read statics [encode I.carrier _ payload, encode I.carrier _ index] =
      .ok (encode I.carrier _ (I.readKind kind reads statics payload index)) := by
  obtain ⟨declaration, meaning, typed, held⟩ := I.typed_of_reads reads
  have computed : I.readKind kind reads statics =
      readOf kind declaration meaning held statics := by
    unfold Interpretation.readKind
    generalize I.typed_of_reads reads = found
    revert found
    rw [typed]
    intro found
    exact readFrom_some kind statics declaration meaning held found
  rw [computed]
  obtain ⟨name, signature, parameters, result, guarded, only⟩ := declaration
  have shape : parameters = [kind.payload, kind.index] ∧ result = kind.answer ∧
      guarded = false := by
    simpa [FunctionDecl.readsAs, and_assoc] using held
  obtain ⟨same, answers, total⟩ := shape
  subst same answers total
  exact I.apply_encodeAll kind.read _ meaning typed statics (payload, index, ())

end

end Demonstrandum
