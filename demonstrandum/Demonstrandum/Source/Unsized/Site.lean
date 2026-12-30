module

public import Demonstrandum.Semantics.Unsized.Means
public import Demonstrandum.Source.Follows.Root
import Demonstrandum.Semantics.Checked.Strict

/-!
# What a step of a description says where it runs

A step of a linked description writes sizes and calls the code in a slot, where it runs: at the
naturals and the public naturals there, and at the values in scope. A size in scope is the natural
that an author writes (`sized_tidy`). A call of code that is a function as typed code
(`Function.fills`) gives the function of what the code reads of the values at the positions of the
call (`Function.called_eq`), and a told check passes just where the function is true
(`Function.passes_iff`). What the code reads is a typed argument without its lengths, or a value
that the argument is written of (`Shape.Written`).
-/

namespace Demonstrandum.Unsized

open Quod.Datum Demonstrandum.Source

@[expose] public section

/-- The code in a slot of a linked description that has no naturals of an instance, where the code
is at no leading natural. -/
def fillerOf : ResolvedDescription → Nat → Option Resolved
  | .mk _ 0 _ _ slots _ _, slot =>
    match slots[slot]? with
    | some (filler, []) => some filler
    | _ => none
  | _, _ => none

/-- The signature of the code in a slot, and that of the empty tuple where there is none. -/
def signatureAt (root : ResolvedDescription) (slot : Nat) : Signature :=
  match fillerOf root slot with
  | some filler => filler.signature
  | none => ⟨0, [], .tuple [], ⟨[], []⟩⟩

/-- **Whether a function as typed code is the code in a slot of a linked description**, which the
check passes at a vocabulary. -/
def Function.fills {table : List Primitive} (function : Function table) (vocabulary : Vocabulary)
    (root : ResolvedDescription) (slot : Nat) : Bool :=
  match fillerOf root slot with
  | some filler => function.is filler && filler.checked vocabulary false
  | none => false

end

public section

/-! ## Sizes -/

/-- **A size that is in scope** has the value that an author writes. -/
theorem sized_tidy {naturals indices : List Nat} {size : Size}
    (within : size.wellScoped naturals.length indices.length = true) :
    sized naturals indices size = .ok (size.tidy naturals indices) := by
  rw [sized_of_wellScoped naturals indices size within, Size.tidy_eq]

/-- Sizes that are in scope have the values that an author writes. -/
theorem sizes_tidy {naturals indices : List Nat} {sizes : List Size}
    (within : sizes.all (·.wellScoped naturals.length indices.length) = true) :
    sizes.mapM (sized naturals indices) = .ok (sizes.map (·.tidy naturals indices)) := by
  rw [mapM_sized_of_wellScoped naturals indices sizes within]
  exact congrArg _ (List.map_congr_left fun size _ => (Size.tidy_eq naturals indices size).symm)

/-! ## Calls -/

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {table : List Primitive}
  {functions : Primitive.Values I.carrier table} {missing : (key : Key) → I.carrier key}

/-- **A call of a slot where a description runs** is what the code in the slot means, at the sizes
and the values that the call reads there. -/
theorem callMeaning_slot {root : ResolvedDescription} {slot : Nat} {filler : Resolved}
    (fills : fillerOf root slot = some filler) {own naturals indices : List Nat}
    {held found : List (Val I.carrier)} {static : List Size} {positions sizes : List Nat}
    (sized : static.mapM (sized naturals indices) = .ok sizes)
    (values : valuesAt held positions = some found) :
    callMeaning (benchOf I root own).environment naturals indices held slot static positions =
      meaning I filler sizes found := by
  unfold fillerOf at fills
  split at fills
  · split at fills
    · rename_i code same
      cases fills
      unfold callMeaning benchOf
      rw [meanings_at _ _ _ _ same, sized, values]
      rfl
    · cases fills
  · cases fills

/-- **A call of code that is a function as typed code** gives the function of what the code reads of
the values at the positions that the call reads. -/
theorem Function.called_eq {part : Vocabulary} (holds : vocabulary.holds part = true)
    (agree : Interprets I table functions) {function : Function table} {root : ResolvedDescription}
    {slot : Nat} (fills : function.fills part root slot = true)
    {own naturals indices sizes : List Nat} {held : List (Val I.carrier)} {static : List Size}
    {positions : List Nat} (sized : static.mapM (sized naturals indices) = .ok sizes)
    (counted : sizes.length = (signatureAt root slot).naturals)
    (arguments : ElAll I.carrier (Ty.tidyAll sizes [] [] (signatureAt root slot).parameters))
    (values : valuesAt held positions = some (encodeAll I.carrier _ arguments))
    {known : Shape.Values I.carrier function.parameters}
    (written : Shape.Written missing function.parameters
      (Ty.tidyAll sizes [] [] (signatureAt root slot).parameters) arguments known) :
    callMeaning (benchOf I root own).environment naturals indices held slot static positions =
      pure (function.result.write ((signatureAt root slot).result.tidy sizes [] [])
        (function.value functions I.equal sizes known)) := by
  unfold Function.fills at fills
  split at fills
  · rename_i filler same
    obtain ⟨is, checked⟩ := Bool.and_eq_true_iff.mp fills
    have signature : signatureAt root slot = filler.signature := by
      unfold signatureAt
      rw [same]
    rw [callMeaning_slot same sized values]
    revert arguments
    rw [signature] at counted ⊢
    intro arguments _ written
    exact Function.meaning_eq holds agree is checked sizes counted arguments written
  · cases fills

/-- **A told check of a function as typed code** passes just where the function is true of what the
code reads, whatever answers queries. -/
theorem Function.passes_iff {part : Vocabulary} (holds : vocabulary.holds part = true)
    (agree : Interprets I table functions) {function : Function table} {root : ResolvedDescription}
    {slot : Nat} (fills : function.fills part root slot = true) (answered : Known I)
    {own naturals indices sizes : List Nat} {held : List (Val I.carrier)} {static : List Size}
    {positions : List Nat} (sized : static.mapM (sized naturals indices) = .ok sizes)
    (counted : sizes.length = (signatureAt root slot).naturals)
    (arguments : ElAll I.carrier (Ty.tidyAll sizes [] [] (signatureAt root slot).parameters))
    (values : valuesAt held positions = some (encodeAll I.carrier _ arguments))
    {known : Shape.Values I.carrier function.parameters}
    (written : Shape.Written missing function.parameters
      (Ty.tidyAll sizes [] [] (signatureAt root slot).parameters) arguments known) {truth : Bool}
    (valued : function.result.write ((signatureAt root slot).result.tidy sizes [] [])
      (function.value functions I.equal sizes known) = .bool truth) :
    judgedBy I answered (callMeaning (benchOf I root own).environment naturals indices held slot
        static positions >>= checked) = pure () ↔ truth = true := by
  rw [Function.called_eq holds agree fills sized counted arguments values written, pure_bind,
    valued]
  cases truth
  · exact ⟨fun same => (nomatch Option.some.inj
      (congrArg OptionT.run ((judgedBy_exit _).symm.trans same))), fun same => (nomatch same)⟩
  · exact ⟨fun _ => rfl, fun _ => judgedBy_pure ()⟩

end

end Demonstrandum.Unsized
