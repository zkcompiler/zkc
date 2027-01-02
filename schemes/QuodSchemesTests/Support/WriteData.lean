module

public meta import Quod.Cli.Write
public meta import QuodLibrary.Arithmetic.Datum
public meta import QuodLibrary.PrimeGroup.Datum
public meta import QuodSchemesTests.Support.Units

/-!
# The command that writes the data of the schemes' texts

`just data` runs `main`. It reads each text below the folder of the schemes and below that of their
tests, beside the units and the records of the schemes' texts (`textUnits`, `textRecords`), and
writes the module of its data beside the text. The command imports none of these modules, so it is
built where one of them is damaged or missing. `writes` says of a module whether the command writes
it.

Beside the texts of two lists (`ruled`, `ruledTests`) it writes the modules of their rules too, over
the one of `algebras` that the text uses. These are the units for which a module of the library says
what code over them means (`QuodLibrary.Arithmetic.Unsized`, `QuodLibrary.PrimeGroup.Unsized`), each
with the names that stand there. Which functions code may call is read from the unit itself.
-/

namespace QuodSchemesTests.Support.WriteData

open Quod.Cli.Rules

/-! ## The units that the rules of a text may be over -/

/-- The primes that the library names. -/
public meta def namedPrimes : List (Nat × String) :=
  [(2 ^ 255 - 19, "Primes.p25519"), (2 ^ 31 - 1, "Primes.mersenne"),
    (2 ^ 256 - 189, "Primes.below256")]

/-- The arithmetic of residues: a ring `F`, over which an author proves as a field. -/
@[instance_reducible]
public meta def arithmeticAlgebra : Algebra where
  unit := QuodLibrary.Arithmetic.declarations
  record := QuodLibrary.Arithmetic.record
  space := `QuodLibrary.Arithmetic
  types := [{
    key := key% "field", letter := "F", name := "Element"
    atNumbers := fun number => apply "ZMod" [number key% "modulus"] }]
  classes := [{ name := "Ring", given := "Field", letters := ["F"] }]
  operations := "ring"
  lawful := "OfRing"
  ofNatural := some key% "field.of"
  numbers := [(key% "modulus", .prime)]
  counted := key% "modulus"
  carried number := [apply "ZMod" [number key% "modulus"]]
  instances := [`Mathlib.Algebra.Field.ZMod]
  primesModule := `QuodLibrary.Arithmetic.Primes
  primes := namedPrimes
  words := {
    unit := "the arithmetic"
    lawful := "that of a ring"
    any := "any ring"
    given := "any field `F`"
    atNumbers := "the residues of a prime" }

/-- A group of residues with its scalars: a ring `F` and a module `G` over it. An author proves over
the scalars as a field. -/
@[instance_reducible]
public meta def primeGroupAlgebra : Algebra where
  unit := QuodLibrary.PrimeGroup.declarations
  record := QuodLibrary.PrimeGroup.record
  space := `QuodLibrary.PrimeGroup
  types := [{
      key := key% "field", letter := "F", name := "Scalar"
      atNumbers := fun number => apply "ZMod" [number key% "order"] }, {
      key := key% "group", letter := "G", name := "GroupElement"
      atNumbers := fun number =>
        apply "PrimeGroup.Element" [number key% "modulus", number key% "order"] }]
  classes := [{ name := "Ring", given := "Field", letters := ["F"] },
    { name := "AddCommGroup", letters := ["G"] }, { name := "Module", letters := ["F", "G"] }]
  operations := "operations"
  lawful := "OfModule"
  numbers := [(key% "modulus", .positive), (key% "order", .prime)]
  counted := key% "order"
  carried number := [number key% "modulus", number key% "order"]
  instances := [`Mathlib.Algebra.Field.ZMod, `QuodLibrary.PrimeGroup.Module]
  primesModule := `QuodLibrary.Arithmetic.Primes
  primes := namedPrimes
  words := {
    unit := "the group"
    lawful := "a module over its scalars"
    any := "any module"
    given := "any field `F` and any vector space `G` over it"
    atNumbers := "the residues modulo a number whose power by a prime order is one" }

public meta def algebras : List Algebra := [arithmeticAlgebra, primeGroupAlgebra]

/-! ## The texts -/

/-- The texts of schemes beside which the modules of their rules are written too, by the namespaces
of their data. -/
public meta def ruled : List Lean.Name :=
  [`QuodSchemes.SumCheck]

/-- The same of the texts of the tests. -/
public meta def ruledTests : List Lean.Name :=
  [`QuodSchemesTests.Support.Forms, `QuodSchemesTests.Support.Inverses,
    `QuodSchemesTests.Support.RandomMultiple, `QuodSchemesTests.Support.TwoRows]

/-- **Whether the command writes this module**: the data of a text of a scheme or of a test, or what
is printed beside a text of the two lists. -/
public meta def writes (module : Lean.Name) : Bool :=
  let sheets := algebras.flatMap fun (_ : Algebra) =>
    (codeSheets ++ ruleSheets ++ recordSheets).map (·.name)
  [`QuodSchemes, `QuodSchemesTests].contains module.getRoot &&
    (module.getString! == "Datum" ||
      (ruled ++ ruledTests).any fun space => sheets.any (module == space ++ ·))

/-- Write the module of data beside each text of a scheme and of a test, and beside those of the two
lists the modules of their rules. The arguments are the folder of the schemes and that of their
tests. -/
public meta def main (arguments : List String) : IO UInt32 := do
  let [schemes, tests] := arguments
    | throw (IO.userError "two arguments are needed: the folders of the schemes and of their tests")
  Quod.Cli.writeAll textUnits textRecords `QuodSchemes schemes ruled algebras
  Quod.Cli.writeAll textUnits textRecords `QuodSchemesTests tests ruledTests algebras
  return 0

end QuodSchemesTests.Support.WriteData
