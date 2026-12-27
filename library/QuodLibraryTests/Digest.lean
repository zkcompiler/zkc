module

public import QuodLibrary.HashTree.Asked
public import Demonstrandum.Statement.Supplied

/-!
# A digest that is said: its bytes, and what the code of a commitment takes of its unit

**The bytes** (`QuodLibrary.Digest.write`, `QuodLibrary.Digest.read`). A digest of two bytes is
written in two, though one of them is above 127. A shorter string is no digest, and of a longer one
what follows the digest is left.

**What the laws of the commitments take of a library** (`QuodLibrary.Digest.Packs`) is of the type
and of the two functions. The library of the tree's unit gives it (`packs`). A library that has
every declaration of the unit does not where one of the three is another: the type has one value
(`one_value`), the function that packs turns the bytes round (`packs_turned`), or the function that
gives them again does (`unpacks_turned`). At the last two a digest that is said is heard as another
one, and the premise says that it is heard as itself (`heard_of_packs`).
-/

@[expose] public section

namespace QuodLibraryTests.Digest

open Quod.Datum Demonstrandum QuodLibrary
open QuodLibrary.Digest (D Names Packs digestType digest_values packingAt supplied unpackingAt)

/-! ## The bytes of a digest -/

/-- A digest of two bytes. -/
def two : Digest 2 := ![1, 200]

example : Digest.write two = [1, 200] := by decide +kernel
example : [[1, 200], [1, 200, 7], [1], []].map (Digest.read 2) =
    [some (two, []), some (two, [7]), none, none] := by decide +kernel

/-! ## The premise of the laws -/

/-- The names of what the tree's unit declares of its digests, at a use. -/
abbrev names : Names := HashTree.names key% "tree"

/-- What the unit declares at digests of two bytes. -/
def vocabulary : Vocabulary := UnitData.vocabulary [] [HashTree.declarations key% "tree" 2]

theorem checked : vocabulary.check = .ok () := by decide +kernel

/-- A library with every declaration of the unit, where the types are the ones that are given and
the two functions mean what is given. -/
def library (types : List SuppliedType)
    (pack : FunctionMeaning (SuppliedType.carriers types) (names.packing 2))
    (unpack : FunctionMeaning (SuppliedType.carriers types) (names.unpacking 2)) :
    Library vocabulary where
  checked := checked
  carrier := SuppliedType.carriers types
  inhabited := SuppliedType.inhabited_carriers types
  units := [{ declarations := HashTree.declarations key% "tree" 2
              functions := (pack, unpack, ()) }]
  equal := SuppliedType.equals types
  formats := SuppliedType.formats types
  readers := ReadersAligned.of_check checked
  supplied := rfl

/-- The digests at the key of their type. -/
abbrev digests : List SuppliedType := [supplied names 2]

/-- The values of that type are the digests. -/
theorem held : Digest 2 = SuppliedType.carriers digests names.type := rfl

/-- **The library of the unit gives what the laws take.** -/
theorem packs : Packs (library digests (packingAt held) (unpackingAt held)).interpretation names 2 :=
  HashTree.packs_of_valid _ (by decide +kernel) held List.mem_cons_self

/-! ## Another meaning of one of the three -/

/-- A digest of two bytes with its bytes turned round. -/
def turned (value : Digest 2) : Digest 2 := fun place => value place.rev

/-- A digest as the hash replies it, over any types. -/
abbrev replied {carrier : Carriers} (value : Digest 2) : El carrier (digestType 2) :=
  cast (digest_values carrier 2 [] []) value

/-- The first byte of a digest that a program has. -/
def first {carrier : Carriers} : Except Ending (Val carrier) → Option Nat
  | .ok (.sequence bytes) => bytes[0]?.bind fun | .nat byte => some byte | _ => none
  | _ => none

/-- What a digest that is packed is heard as: the first byte of what the two functions give of it,
one after the other. -/
def heard (I : Interpretation vocabulary) (value : Digest 2) : Option Nat :=
  first (I.apply names.pack ⟨[], []⟩ [encode I.carrier (digestType 2) (replied value)] >>=
    fun said => I.apply names.unpack ⟨[], []⟩ [said])

/-- Where the premise holds it is heard as itself. -/
theorem heard_of_packs {I : Interpretation vocabulary} (packs : Packs I names 2)
    (value : Digest 2) :
    heard I value = first (.ok (encode I.carrier (digestType 2) (replied value))) := by
  rw [heard, packs.packed]
  exact congrArg first (packs.unpacked (replied value))

/-- The library whose function that packs turns the bytes round. -/
def packsTurned : Library vocabulary :=
  library digests (.total fun statics (bytes, ()) => cast held (turned
    (cast (digest_values _ 2 statics.values.naturals statics.values.families).symm bytes)))
    (unpackingAt held)

/-- The library whose function that gives the bytes again turns them round. -/
def unpacksTurned : Library vocabulary :=
  library digests (packingAt held) (.total fun statics (said, ()) =>
    cast (digest_values _ 2 statics.values.naturals statics.values.families)
      (turned (cast held.symm said)))

/-- The library whose type of a digest that is said has one value. -/
def oneValue : Library vocabulary :=
  library [] (.total fun _ _ => ()) (.total fun statics _ =>
    cast (digest_values _ 2 statics.values.naturals statics.values.families) two)

/-- Packed with its bytes turned round, a digest is heard as another. -/
theorem packs_turned : ¬ Packs packsTurned.interpretation names 2 := fun packs =>
  absurd (heard_of_packs packs two) (by decide +kernel)

/-- So it is where the function that gives the bytes again turns them round. -/
theorem unpacks_turned : ¬ Packs unpacksTurned.interpretation names 2 := fun packs =>
  absurd (heard_of_packs packs two) (by decide +kernel)

/-- A type of one value does not hold the digests. -/
theorem one_value : ¬ Packs oneValue.interpretation names 2 := fun packs =>
  absurd ((cast_inj _).mp (packs.say_injective (a₁ := replied two) (a₂ := replied (turned two)) rfl))
    (by decide +kernel)

end QuodLibraryTests.Digest
