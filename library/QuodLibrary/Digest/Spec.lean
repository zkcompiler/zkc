module

public import QuodLibrary.Digest.Datum
public import Demonstrandum.Semantics.Spec.Function

/-!
# The values of a digest, and its bytes

A digest is a natural below 256 at each byte (`QuodLibrary.Digest`), and these are the values of the
type that a hash replies (`digest_values`), at any static values.

**The format of a digest that is said is its bytes, in order** (`write`): one byte for each, the
first first. A read takes `width` bytes from the front, and gives nothing where there are fewer
(`read`). Every string of `width` bytes is one digest.
-/

namespace QuodLibrary

open Quod.Datum Demonstrandum

@[expose] public section

/-- A digest: a natural below 256 at each byte. -/
abbrev Digest (width : Nat) : Type := Fin width → Fin 256

namespace Digest

/-- The bytes of a digest, in order. -/
def write {width : Nat} (value : Digest width) : List UInt8 :=
  List.ofFn fun place => UInt8.ofFin (value place)

/-- The digest at the front of bytes, with the bytes after it: none where there are fewer bytes than
a digest has. -/
def read (width : Nat) (bytes : List UInt8) : Option (Digest width × List UInt8) :=
  if whole : (bytes.take width).length = width then
    some (fun place => ((bytes.take width)[place.val]'(whole.symm ▸ place.isLt)).toFin,
      bytes.drop width)
  else none

/-- What a unit gives at the arguments of a use, where it takes one argument, the bytes of a digest,
and gives nothing for digests of no bytes, is of a number of bytes that the use gives. -/
theorem of_width {α : Type _} {arguments : List Nat} {made : Nat → α} {given : α}
    (gives : (match arguments with
      | [width] => if width = 0 then none else some (made width)
      | _ => none) = some given) :
    ∃ width, arguments = [width] ∧ width ≠ 0 ∧ given = made width := by
  split at gives
  · split at gives <;> cases gives
    exact ⟨_, rfl, ‹_›, rfl⟩
  · cases gives

/-! ## The values of the type that a hash replies -/

/-- A literal size evaluates to its value at any naturals and indices. -/
private theorem literal_eval (value : Nat) (naturals indices : List Nat) :
    (Size.literal value).eval naturals indices = value := by
  rcases value with _ | value <;>
    simp [Size.literal, Term.insert, Term.coefficient, Size.eval, Term.evalAll, Term.eval,
      Atom.evalAll, Size.zero]

/-- Functions on the positions below one length, at items all of one type, are the functions on the
positions below an equal length to that type. -/
private theorem fin_pi {length other : Nat} {item : Fin length → Type} {same : Type}
    (equal : length = other) (each : ∀ position, item position = same) :
    ((position : Fin length) → item position) = (Fin other → same) := by
  subst equal
  exact congrArg (fun item : Fin length → Type => (position : Fin length) → item position)
    (funext each)

/-- The values of the type that a hash replies, at any static values, are digests. -/
theorem digest_values (carrier : Carriers) (width : Nat) (naturals : List Nat)
    (families : List (List Nat → GroundTy)) :
    Digest width = El carrier ((digest width).eval naturals families []) :=
  (fin_pi (literal_eval width naturals []) fun _ =>
    congrArg Fin (literal_eval 256 naturals _)).symm

/-- The ground type that a hash replies. -/
abbrev digestType (width : Nat) : GroundTy := (digest width).eval [] [] []

end Digest

end

end QuodLibrary
