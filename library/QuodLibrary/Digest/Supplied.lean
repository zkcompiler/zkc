module

public import QuodLibrary.Digest.Law
public import QuodLibrary.Digest.Spec.Supplied
public import Demonstrandum.Bridge.World.Units
import Demonstrandum.Semantics.Value
import Quod.Datum.KeyBytes

/-!
# The two functions of a digest in a library that holds the unit of a hash

**A valid library that holds the unit of a hash applies the two functions as the code of a
commitment takes them** (`packs_of_valid`): the unit owns them under the key of its use, at the
meanings that `functionsAt` gives.
-/

namespace QuodLibrary.Digest

open Quod.Datum Demonstrandum

public section

variable {carrier : Carriers} {names : Names} {width : Nat}
  (held : Digest width = carrier names.type)

/-- What a function that takes no static argument and is total gives of values written. -/
private theorem call_total {declaration : FunctionDecl}
    (body : (inputs : DeclaredStatics declaration.statics) →
      Arguments carrier inputs.values declaration.parameters →
        Result carrier inputs.values declaration.result)
    (fits : (⟨[], []⟩ : Statics).fits declaration.statics = true)
    (arguments : Arguments carrier ((⟨[], []⟩ : Statics).declared declaration.statics fits).values
      declaration.parameters) :
    (FunctionMeaning.total body).call ⟨[], []⟩ (encodeAll carrier _ arguments) =
      .ok (encode carrier _ (body _ arguments)) := by
  unfold FunctionMeaning.call
  rw [dite_eq_left fits]
  dsimp only
  rw [decodeAll_encodeAll]
  rfl

private theorem call_pack (value : El carrier (digestType width)) :
    (packingAt held).call ⟨[], []⟩ [encode carrier (digestType width) value] =
      .ok (.primitive names.type (cast ((digest_values carrier width [] []).symm.trans held)
        value)) :=
  (call_total (declaration := names.packing width) _ rfl (value, ())).trans
    (congrArg (fun said => Except.ok (ε := Ending) (Val.primitive names.type said))
      (cast_cast _ _ value))

private theorem call_unpack (said : carrier names.type) :
    (unpackingAt held).call ⟨[], []⟩ [.primitive names.type said] =
      .ok (encode carrier (digestType width)
        (cast (held.symm.trans (digest_values carrier width [] [])) said)) :=
  (call_total (declaration := names.unpacking width) _ rfl (said, ())).trans
    (congrArg (fun value => Except.ok (ε := Ending) (encode carrier (digestType width) value))
      (cast_cast _ _ said))

/-- **A valid library that holds the unit of a hash applies the two functions so.** The unit owns
them under the key of its use, at their meanings, and no other function. -/
theorem packs_of_valid {v : Vocabulary} (library : Library v)
    (valid : Ownership.valid v library.declarations = true) {unit : UnitSpec library.carrier}
    (supplied : unit ∈ library.units) {use type pack unpack : Key} {width : Nat}
    (apart : pack ≠ unpack)
    (held : Digest width = library.carrier (Names.within use type pack unpack).type)
    (owns : ∀ key, FunctionMeanings.find unit.declarations.owned.functions unit.functions key =
      FunctionMeanings.find ((Names.within use type pack unpack).functions width)
        (functionsAt held) key) :
    Packs library.interpretation (.within use type pack unpack) width := by
  have plain (key : Key) : Key.within use key ∉ typedCore.map (·.key) := fun core => by
    have none : ∀ other ∈ typedCore.map (·.key), (47 : UInt8) ∉ other.bytes.data.toList := by
      decide +kernel
    exact Key.within_ne use key (none _ core) rfl
  have other : Key.within use pack ≠ Key.within use unpack := fun same =>
    apart (Key.within_injective use same)
  refine ⟨(digest_values library.carrier width [] []).symm.trans held, fun value => ?_,
    fun said => ?_⟩
  · refine (library.apply_of_valid valid supplied (key := Key.within use pack)
      (found := ⟨_, packingAt held⟩) ((owns _).trans ?_) (plain pack) _ _).trans
      (call_pack held value)
    exact ite_eq_left rfl
  · refine (library.apply_of_valid valid supplied (key := Key.within use unpack)
      (found := ⟨_, unpackingAt held⟩) ((owns _).trans ?_) (plain unpack) _ _).trans
      (call_unpack held said)
    exact (ite_eq_right other).trans (ite_eq_left rfl)

end

end QuodLibrary.Digest
