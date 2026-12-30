module

public import QuodLibrary.Provers
public import QuodSchemes.Record
public import QuodSchemes.SumCheck.Datum

/-!
# The generated programs of sum-check, of the tree of products and of a circuit

The programs whose digests `QuodSchemesTests.SumCheck.Digest` pins. The text has four schemes, and
each has a verifier and a prover: those of the instance that the library makes of the scheme's
record. The cases of the native side have them. This module pins nothing, so `just cases` writes
them where a program is another than the one whose digest is pinned.
-/

namespace QuodSchemesTests.SumCheck.Programs

open Quod.Datum Demonstrandum
open QuodLibrary (catalogue provers)
open QuodSchemes.SumCheck (sum_check.vocabulary)

@[expose] public section

/-- The deployment that the library makes of the choices of a scheme, at blocks of one coin. -/
def over (choices : DeploymentChoices) : Deployment := catalogue.deployment provers choices 1

/-- The verifier and the prover of the instance of a record at static naturals. -/
def programs (text : Scheme) (naturals : List Nat) : Option (Resolved × Resolved) :=
  (text.made naturals catalogue provers).map fun (whole, prover) => (whole.verifier, prover)

namespace Table

/-- Sum-check of a table with two columns and four rows. -/
def scheme : CheckedScheme := QuodSchemes.SumCheck.Table.scheme.checkedAt [2, 2]

def deployment : Deployment := over QuodSchemes.SumCheck.Table.choices

/-- The generated verifier and prover. -/
def verifier : Resolved := (scheme.verifier sum_check.vocabulary deployment).get (by decide +kernel)
def prover : Resolved := (scheme.prover sum_check.vocabulary deployment).get (by decide +kernel)

example : programs QuodSchemes.SumCheck.Table.scheme [2, 2] = some (verifier, prover) := by
  decide +kernel

/-- They are the same at a table of three columns and 32 rows, -/
example : programs QuodSchemes.SumCheck.Table.scheme [3, 5] = some (verifier, prover) := by
  decide +kernel

/-- and others at one with a row alone, where there is no variable. -/
example : programs QuodSchemes.SumCheck.Table.scheme [2, 0] ≠ some (verifier, prover) := by
  decide +kernel

end Table

namespace Tree

/-- The tree of products of four values. -/
def scheme : CheckedScheme := QuodSchemes.SumCheck.Tree.scheme.checkedAt [2]

def deployment : Deployment := over QuodSchemes.SumCheck.Tree.choices

/-- The generated verifier and prover. -/
def verifier : Resolved := (scheme.verifier sum_check.vocabulary deployment).get (by decide +kernel)
def prover : Resolved := (scheme.prover sum_check.vocabulary deployment).get (by decide +kernel)

example : programs QuodSchemes.SumCheck.Tree.scheme [2] = some (verifier, prover) := by
  decide +kernel

/-- They are the same at a tree of 16 values, -/
example : programs QuodSchemes.SumCheck.Tree.scheme [4] = some (verifier, prover) := by
  decide +kernel

/-- and others at one value, which has no layer below the output. -/
example : programs QuodSchemes.SumCheck.Tree.scheme [0] ≠ some (verifier, prover) := by
  decide +kernel

end Tree

namespace Circuit

/-- The outputs of a circuit with a layer of two gates. -/
def scheme : CheckedScheme := QuodSchemes.SumCheck.Circuit.scheme.checkedAt [1, 1]

def deployment : Deployment := over QuodSchemes.SumCheck.Circuit.choices

/-- The generated verifier and prover. -/
def verifier : Resolved := (scheme.verifier sum_check.vocabulary deployment).get (by decide +kernel)
def prover : Resolved := (scheme.prover sum_check.vocabulary deployment).get (by decide +kernel)

example : programs QuodSchemes.SumCheck.Circuit.scheme [1, 1] = some (verifier, prover) := by
  decide +kernel

/-- They are the same with three layers, -/
example : programs QuodSchemes.SumCheck.Circuit.scheme [1, 3] = some (verifier, prover) := by
  decide +kernel

/-- and others with four gates in a layer: the coins of the first point are one block, and
the line is asked for as many bytes. -/
example : programs QuodSchemes.SumCheck.Circuit.scheme [2, 1] ≠ some (verifier, prover) := by
  decide +kernel

end Circuit

namespace CircuitAt

/-- The value of these outputs at a point. -/
def scheme : CheckedScheme := QuodSchemes.SumCheck.CircuitAt.scheme.checkedAt [1, 1]

def deployment : Deployment := over QuodSchemes.SumCheck.CircuitAt.choices

/-- The generated verifier and prover. -/
def verifier : Resolved := (scheme.verifier sum_check.vocabulary deployment).get (by decide +kernel)
def prover : Resolved := (scheme.prover sum_check.vocabulary deployment).get (by decide +kernel)

example : programs QuodSchemes.SumCheck.CircuitAt.scheme [1, 1] = some (verifier, prover) := by
  decide +kernel

/-- They are the same with three layers of four gates, -/
example : programs QuodSchemes.SumCheck.CircuitAt.scheme [2, 3] = some (verifier, prover) := by
  decide +kernel

/-- and others with no layer. -/
example : programs QuodSchemes.SumCheck.CircuitAt.scheme [1, 0] ≠ some (verifier, prover) := by
  decide +kernel

end CircuitAt

end

end QuodSchemesTests.SumCheck.Programs
