module

public import QuodLibrary.Flat.Spec
public import Demonstrandum.Statement.Catalogue

/-!
# The flat hash in the catalogue

The meaning of the flat hash's unit at a use of its record (`QuodLibrary.Flat.record`). There the
unit supplies the type of a digest that is said with its two functions (`QuodLibrary.Digest`), and
the hash of a whole payload as one random function, installed under the key of the use, its queries
counted under that key (`Quod.Datum.Key.counted`). To each kind with no type parameter it is the
commitment that the flat hash is (`QuodLibrary.Flat.commitmentUnit`), whose check asks this hash and
nothing else (`asks_of_commits`).
-/

namespace QuodLibrary.Flat

open Quod.Datum Demonstrandum
open QuodLibrary.Digest (functionsAt)

@[expose] public section

/-- What the flat hash supplies at the key of a use, for digests of a number of bytes. -/
def placed (width : Nat) (key : Key) : PlacedUnit where
  declarations := declarations key width
  types := [Digest.supplied (names key) width]
  functions _ held := functionsAt (held _ List.mem_cons_self)
  services {v} I :=
    if found : v.operationInScope? (payloadHash key width).key = some (payloadHash key width) then
      some [oracle I found key (key.counted hashClass)]
    else none
  commits format := commitmentUnit.code? key format [width]

/-- **The meaning of the unit** at a use: none for digests of no bytes, which are all the same. -/
def meaning (use : UnitUse) (_ : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [width] => if width = 0 then none else some (placed width use.key)
  | _ => none

/-- What the flat hash supplies at a use is of the bytes of a digest that the use gives. -/
theorem placed_of_meaning {capacity : Nat} {use : UnitUse} {supplied : PlacedUnit}
    (means : meaning use capacity = some supplied) :
    ∃ width, use.arguments = [width] ∧ width ≠ 0 ∧ supplied = placed width use.key := by
  unfold meaning at means
  split at means
  · next width given =>
    split at means <;> cases means
    exact ⟨width, given, ‹_›, rfl⟩
  · cases means

/-- The check of the flat hash asks its hash. -/
theorem asks_of_commits {width format : Nat} {key : Key} {types : List TypeDecl}
    {functions : List FunctionDecl} {kind : KindDecl} {code : CommitmentCode}
    (gives : (placed width key).commits format types functions kind = some code) :
    ∀ asked ∈ code.check.signature.interface.keys, asked ∈ (placed width key).operations := by
  have declared : (placed width key).operations = [(payloadHash key width).key] := rfl
  rw [declared]
  simp only [placed, commitmentUnit] at gives
  split at gives <;> cases gives
  intro asked among
  simpa [Flat.code, Resolved.closed, Resolved.signature, Signature.atInstance, Interface.at]
    using among

section Hash

variable {v : Vocabulary} (I : Interpretation v) {use : Key} {width : Nat}

/-- What the unit gives as its services is the random function of its hash. -/
theorem services_of_placed {services : List (Ideal.Recipe I)}
    (served : (placed width use).services I = some services) :
    ∃ found : v.operationInScope? (payloadHash use width).key = some (payloadHash use width),
      services = [oracle I found use (use.counted hashClass)] := by
  simp only [placed] at served
  split at served <;> cases served
  exact ⟨‹_›, rfl⟩

/-- **No two operations of the hash ask its function at one input**, which is the bytes of the
payload. -/
theorem port_apart
    (found : v.operationInScope? (payloadHash use width).key = some (payloadHash use width))
    (first second : {operation : Operation I //
      within [(payloadHash use width).key] operation = true})
    (same : ((port I found).project first).val = ((port I found).project second).val) :
    first = second := by
  obtain ⟨_, inside⟩ := first
  obtain ⟨_, inside'⟩ := second
  obtain ⟨_, ⟨_, ⟨⟩⟩, rfl⟩ := exists_arguments rfl found _ inside
  obtain ⟨_, ⟨_, ⟨⟩⟩, rfl⟩ := exists_arguments rfl found _ inside'
  cases ByteArray.ext (Array.toList_inj.mp same)
  rfl

end Hash

/-- What the unit supplies is what is asked beside its record. -/
theorem lawful_placed {width capacity : Nat} {use : UnitUse} (given : use.arguments = [width])
    (positive : width ≠ 0) : (placed width use.key).Lawful record use capacity where
  declared := by
    simp only [record, given]
    exact ite_eq_right positive
  counted I _ served := by
    obtain ⟨_, rfl⟩ := services_of_placed I served
    rfl
  provided I _ served _ declared := by
    obtain ⟨_, rfl⟩ := services_of_placed I served
    exact declared
  apart I _ served _ inside := by
    obtain ⟨found, rfl⟩ := services_of_placed I served
    obtain rfl := List.mem_singleton.mp inside
    exact port_apart I found
  checks _ _ _ _ _ gives := asks_of_commits gives

/-- The unit with its meaning. -/
def unit : CatalogueUnit where
  record := record
  meaning := meaning
  lawful use capacity placed means := by
    obtain ⟨width, given, positive, rfl⟩ := placed_of_meaning means
    exact lawful_placed given positive

end

end QuodLibrary.Flat
