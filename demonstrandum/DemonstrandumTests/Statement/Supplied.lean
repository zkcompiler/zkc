module

import Demonstrandum.Statement.Catalogue

/-!
# Primitive types that units supply

Two types are supplied: a Boolean, which is ranked and so a coin type, and a natural below three,
which is not. Each is one byte. Together they are carriers with each type at its key and the type of
one value elsewhere, formats that read each back and refuse another byte, and one draw.

Two units that supply the two give a library. They do not where both supply a type under one key, or
where one has a function over a type that no unit supplies.
-/

namespace DemonstrandumTests.Statement.Supplied

open Demonstrandum Quod.Datum

/-! ## The two types -/

/-- A Boolean under a key, in one byte. -/
def bit (key : Key) : SuppliedType where
  key := key
  carrier := Bool
  inhabited := ⟨false⟩
  equal := inferInstance
  write _ value := ⟨#[if value then 1 else 0]⟩
  read _ bytes := match bytes.data.toList with
    | 0 :: rest => some (false, ⟨rest.toArray⟩)
    | 1 :: rest => some (true, ⟨rest.toArray⟩)
    | _ => none
  readsBack _ value rest := by cases value <;> simp [ByteArray.data_append]
  canonical _ bytes value rest reads := by
    split at reads
    · rename_i front
      cases reads
      exact ByteArray.ext (Array.toList_inj.mp (by simpa [ByteArray.data_append] using front))
    · rename_i front
      cases reads
      exact ByteArray.ext (Array.toList_inj.mp (by simpa [ByteArray.data_append] using front))
    · cases reads
  ranked := some .bool

/-- A natural below three under a key, in one byte, with no rank. -/
def side (key : Key) : SuppliedType where
  key := key
  carrier := Fin 3
  inhabited := ⟨0⟩
  equal := inferInstance
  write _ value := ⟨#[value.val.toUInt8]⟩
  read _ bytes := match bytes.data.toList with
    | 0 :: rest => some (0, ⟨rest.toArray⟩)
    | 1 :: rest => some (1, ⟨rest.toArray⟩)
    | 2 :: rest => some (2, ⟨rest.toArray⟩)
    | _ => none
  readsBack _ value rest := by
    match value with
    | 0 | 1 | 2 => simp [ByteArray.data_append]
  canonical _ bytes value rest reads := by
    split at reads <;> rename_i front
    · cases reads
      exact ByteArray.ext (Array.toList_inj.mp (by simpa [ByteArray.data_append] using front))
    · cases reads
      exact ByteArray.ext (Array.toList_inj.mp (by simpa [ByteArray.data_append] using front))
    · cases reads
      exact ByteArray.ext (Array.toList_inj.mp (by simpa [ByteArray.data_append] using front))
    · cases reads
  ranked := none

/-- The two types, at two keys. -/
def types : List SuppliedType := [bit key% "bit", side key% "side"]

/-! ## Together -/

example : SuppliedType.carriers types key% "bit" = Bool := rfl
example : SuppliedType.carriers types key% "side" = Fin 3 := rfl
example : SuppliedType.carriers types key% "other" = Unit := rfl
example : types.map (·.declaration) = [⟨key% "bit", true⟩, ⟨key% "side", false⟩] := rfl

-- Each type stands at its key in either order, since the keys are two.
example : ∀ type ∈ types.reverse,
    type.carrier = SuppliedType.carriers types.reverse type.key :=
  SuppliedType.carriers_key _ (by decide +kernel)

/-- The types of which one key has two. -/
def clash : List SuppliedType := [bit key% "bit", side key% "bit"]

-- **One key names one type**: of two types under a key the first stands there, and the second does
-- not, so the law asks that no key is there twice.
example : ¬ ∀ type ∈ clash, type.carrier = SuppliedType.carriers clash type.key := by
  intro held
  have same : Fin 3 = Bool := held (side key% "bit") (List.mem_cons_of_mem _ List.mem_cons_self)
  have card := congrArg Nat.card same
  simp at card

/-- What a read at a key gives of bytes, with the number of the bytes that are left. -/
def left (key : Key) (bytes : List UInt8) : Option Nat :=
  ((SuppliedType.formats types).read 0 key ⟨bytes.toArray⟩).map fun found => found.2.size

example : left key% "bit" [1, 7] = some 1 ∧ left key% "bit" [2, 7] = none ∧
    left key% "side" [2, 7] = some 1 ∧ left key% "side" [3, 7] = none := by decide +kernel
-- At a key with no type there is one value, of no bytes.
example : left key% "other" [2, 7] = some 2 := by decide +kernel
example (profile : Nat) : (SuppliedType.formats types).readsBack profile ∧
    (SuppliedType.formats types).canonical profile :=
  ⟨SuppliedType.formats_readsBack types profile, SuppliedType.formats_canonical types profile⟩

-- The ranked type alone has a rank, and the value drawn is the one at a uniform rank.
example : (SuppliedType.ranks types key% "bit").isSome = true ∧
    (SuppliedType.ranks types key% "side").isSome = false ∧
    (SuppliedType.ranks types key% "other").isSome = false := by decide +kernel
example : SuppliedType.draw types key% "bit" rfl =
    Ranked.bool.sampleable ⟨false⟩ := rfl

/-! ## Units that supply them -/

/-- A unit that declares a type under a key and a function on it, which gives back its value. -/
def unit (name : Key) (type : SuppliedType) : PlacedUnit where
  declarations :=
    let own : Vocabulary := ⟨[type.declaration],
      [⟨name, ⟨0, []⟩, [.primitive type.key], .primitive type.key, false, false⟩], [], []⟩
    ⟨⟨name, 1⟩, own, own⟩
  types := [type]
  functions _ _ := (.total fun _ (value, ()) => value, ())
  services _ := some []

/-- A unit with a function over a type under a key, which it does not declare and which its fragment
says is there. -/
def reader (name key : Key) : PlacedUnit where
  declarations := ⟨⟨name, 1⟩, ⟨[⟨key, false⟩],
      [⟨name, ⟨0, []⟩, [.primitive key], .bool, false, false⟩], [], []⟩,
    ⟨[], [⟨name, ⟨0, []⟩, [.primitive key], .bool, false, false⟩], [], []⟩⟩
  functions _ _ := (.total fun _ _ => true, ())
  services _ := some []

/-- Whether units give a library together, beside some kinds. -/
def stand (placed : List PlacedUnit) (kinds : List KindDecl := []) : Bool :=
  (PlacedUnit.together? kinds placed).isSome

def bits : PlacedUnit := unit key% "bits" (bit key% "bit")
def sides : PlacedUnit := unit key% "sides" (side key% "side")

example : stand [bits, sides] = true ∧ stand [sides, bits] = true := by decide +kernel
-- Two units that supply a type under one key, though what they declare is alike.
example : stand [bits, unit key% "sides" (bit key% "bit")] = false := by decide +kernel
-- A function over the type of another unit: with that unit, and with none that declares the type.
example : stand [reader key% "read" key% "side", sides] = true := by decide +kernel
example : stand [reader key% "read" key% "side", bits] = false := by decide +kernel

/-- A kind of messages over the type of a unit: two values, read at a position. -/
def row : KindDecl :=
  ⟨key% "row", ⟨0, []⟩, .sequence (.primitive key% "side") (.literal 2), .bounded (.literal 2),
    .primitive key% "side", Core.sequenceItem.key, ⟨[.literal 2], [.primitive key% "side"]⟩⟩

-- A kind stands beside the unit of its type, and not without it. Where it says another answer than
-- its reader gives, it stands beside none.
example : stand [bits, sides] [row] = true ∧ stand [bits] [row] = false ∧
    stand [bits, sides] [{ row with answer := .bool }] = false := by decide +kernel

theorem together : PlacedUnit.Together [] [bits, sides] := .of_found (by decide +kernel)

-- The function of a unit is applied, through the two units together, to a value of its type.
example (value : Fin 3) : (PlacedUnit.library together).interpretation.apply key% "sides" ⟨[], []⟩
    [.primitive key% "side" value] = .ok (.primitive key% "side" value) := rfl

end DemonstrandumTests.Statement.Supplied
