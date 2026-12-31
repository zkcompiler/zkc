module

meta import Demonstrandum.Semantics.Spec.Format
meta import Demonstrandum.Statement.Supplied
meta import QuodLibrary.Catalogue

/-!
# How far a read of a unit looks

A read of a primitive type is to look at no more bytes than the value has
(`Demonstrandum.SuppliedType.read`), which its laws do not say. So the catalogue's units are timed
here: of each of their types a sequence of 16,384 values is read, with 1 MiB of other bytes after
it. All of them take less than half a second together. Where one read asks how many bytes are left,
its sequence alone takes more than 20 seconds. More than 10 seconds is an error.
-/

namespace QuodLibraryTests.Catalogue.Reads

open Demonstrandum Quod.Datum QuodLibrary

meta section

/-- A unit, with numbers that it takes and the bytes of a value of each type that it supplies
there. -/
abbrev Given := UnitName × List Nat × List (List UInt8)

/-- The units of the catalogue. -/
def units : List Given :=
  let digest : List UInt8 := List.replicate 32 200
  [(Transport.record.name, [32], []), (Arithmetic.record.name, [251, 1], [[250]]),
    (PrimeGroup.record.name, [23, 11, 1, 1], [[10], [2]]), (HashTree.record.name, [32], [digest]),
    (Flat.record.name, [32], [digest]), (Clear.record.name, [], [])]

#guard units.map (·.1) = catalogue.records.map (·.name)

-- A name is that of one unit.
#guard (catalogue.records.map (·.name)).Nodup

/-- What stands after the values. -/
def after : List UInt8 := List.replicate (2 ^ 20) 0

/-- How many bytes are left where the values of each type of a unit are read. None where one is not
read, and where the unit supplies another number of types. -/
def left : Given → Option (List Nat)
  | (name, arguments, values) => match catalogue.place 1 ⟨key% "unit", name, arguments, []⟩ with
    | some placed =>
      if placed.types.length = values.length then
        (placed.types.zip values).mapM fun (type, value) =>
          (readValue (SuppliedType.formats [type]) 0
            (.sequence (2 ^ 14) fun _ => .primitive type.key)
            ((List.replicate (2 ^ 14) value).flatten ++ after)).map fun (_, rest) => rest.length
      else none
    | none => none

/-- Read the values of each type of some units, in 10 seconds. -/
def readAll (units : List Given) : IO Unit := do
  let start ← IO.monoMsNow
  unless units.map left = units.map fun (_, _, values) => some (values.map fun _ => after.length) do
    throw (.userError "values are not read, or not as many bytes are left as stand after them")
  let took := (← IO.monoMsNow) - start
  if 10000 < took then
    throw (.userError s!"the reads took {took} ms: one looks at more bytes than its value has")

#guard_msgs in
#eval readAll units

end

end QuodLibraryTests.Catalogue.Reads
