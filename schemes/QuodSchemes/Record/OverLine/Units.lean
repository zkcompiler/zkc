module

public import Mathlib.Algebra.Field.ZMod
public import QuodLibrary.Arithmetic.Unsized
public import QuodLibrary.Catalogue.Line
public import QuodLibrary.Catalogue.UnitAt
public import QuodLibrary.PrimeGroup.Unsized
public import QuodLibrary.Provers
public import QuodSchemes.Record.OverLine.Error

/-!
# What the line and one unit mean together

A record whose deployment uses the transport of the line and one unit beside it, at numbers
(`QuodLibrary.UnitAt`), and nothing else, means an interpretation where the types of the unit are
what the unit places there. That is said here once, for every slot, capacity and unit (`units`,
`meant`), so a scheme writes nothing of it. The unit counts no class of queries.

A published statement takes each primitive type for the one of `UnitAt.carrier`, and the values that
code runs on are of the types that are placed. The two are the same types, and a relation between
values of the first is one between values of the second (`relationAt`).

Of each of the two units that typed code is over is here that it is declared there, and that its
functions are the operations of its algebra: the arithmetic of a field, and a group over its
scalars. A third unit has such a part of its own.
-/

namespace QuodSchemes.OverLine

open Quod.Datum Demonstrandum QuodLibrary OracleSpec OracleComp
open scoped NNRat

@[expose] public section

variable (width capacity : Nat) (line : Key) (unit : UnitAt) (takes : unit.Takes)

/-- The transport of the line at a slot, and the unit. -/
noncomputable abbrev units : List PlacedUnit :=
  [Transport.placed width capacity line, unit.placed takes]

/-- **What two uses place**, one of the transport and one of the unit. -/
theorem placed_units {uses : List UnitUse} {transport use : UnitUse}
    (all : uses = [transport, use]) (carries : transport.unit = Transport.record.name)
    (slot : transport.arguments = [width]) (wide : width ≠ 0) (named : use.unit = unit.name)
    (given : use.arguments = unit.arguments) :
    uses.mapM (catalogue.place capacity) =
      some (units width capacity transport.key unit takes) := by
  rw [all]
  exact List.mapM_eq_some_iff_forall₂.mpr (.cons (place_line carries slot wide)
    (.cons (unit.places takes named given) .nil))

variable {width capacity line unit takes}
  (together : PlacedUnit.Together [] (units width capacity line unit takes))

/-- What the units mean, placed together. -/
noncomputable abbrev meant :
    Interpretation (PlacedUnit.vocabulary [] (units width capacity line unit takes)) :=
  (PlacedUnit.library together).interpretation

/-- The types there are those of the unit. -/
theorem carrier_meant : unit.carrier = (meant together).carrier := by
  rw [← unit.carried takes]
  change _ = SuppliedType.carriers ((unit.placed takes).types ++ [])
  rw [List.append_nil]

/-- **A relation of a statement over the unit, between values of the types that are placed.** -/
def relationAt {claim witness : GroundTy} (relation : Relates unit.carrier claim witness) :
    Relates (meant together).carrier claim witness := fun stated known =>
  relation (cast (congrArg (El · claim) (carrier_meant together).symm) stated)
    (cast (congrArg (El · witness) (carrier_meant together).symm) known)

/-- A number of values that coins are drawn from over the number of all, as a rational. -/
theorem share (count : Nat) :
    (count : ENNReal) / (Nat.card ((meant together).carrier unit.coin) : ENNReal) =
      chance (count / unit.values) := by
  rw [← carrier_meant together, unit.counted, chance_ratio count unit.positive]

/-- The vocabulary there has no kind of oracle message, so nothing is asked. -/
def noAnswers : QueryImpl (Asks (meant together)) Id := ⟨fun _ => ()⟩

/-! ## The arithmetic of the residues of a modulus -/

section Arithmetic

open QuodLibrary.Arithmetic hiding meaning

variable {modulus bytes : Nat} [NeZero modulus] {takes : (Arithmetic.unitAt modulus bytes).Takes}

instance : Declared (PlacedUnit.vocabulary []
    (units width capacity line (Arithmetic.unitAt modulus bytes) takes)) where
  holds := rfl

variable (together : PlacedUnit.Together []
  (units width capacity line (Arithmetic.unitAt modulus bytes) takes))

noncomputable instance [Fact modulus.Prime] : Field (Element (meant together)) :=
  inferInstanceAs (Field (ZMod modulus))

instance : Finite (Element (meant together)) := inferInstanceAs (Finite (ZMod modulus))

instance [Fact modulus.Prime] : OfRing (meant together) :=
  .of_laws (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl

end Arithmetic

/-! ## A group of residues over the residues of its order -/

section PrimeGroup

open QuodLibrary.PrimeGroup hiding meaning

variable {modulus order bytes scalarBytes : Nat} [NeZero modulus] [NeZero order]
  {takes : (PrimeGroup.unitAt modulus order bytes scalarBytes).Takes}

instance : Declared (PlacedUnit.vocabulary []
    (units width capacity line (PrimeGroup.unitAt modulus order bytes scalarBytes) takes)) where
  holds := rfl

variable (together : PlacedUnit.Together []
  (units width capacity line (PrimeGroup.unitAt modulus order bytes scalarBytes) takes))

noncomputable instance [Fact order.Prime] : Field (Scalar (meant together)) :=
  inferInstanceAs (Field (ZMod order))

instance : Finite (Scalar (meant together)) := inferInstanceAs (Finite (ZMod order))

instance : AddCommGroup (GroupElement (meant together)) :=
  inferInstanceAs (AddCommGroup (PrimeGroup.Element modulus order))

variable [Fact order.Prime]

noncomputable instance : Module (Scalar (meant together)) (GroupElement (meant together)) :=
  inferInstanceAs (Module (ZMod order) (PrimeGroup.Element modulus order))

instance : OfModule (meant together) :=
  .of_laws (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

end PrimeGroup

end

end QuodSchemes.OverLine
