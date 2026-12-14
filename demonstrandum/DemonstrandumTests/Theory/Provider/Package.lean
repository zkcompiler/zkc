module

public import Demonstrandum.Theory.Provider.Package
public import DemonstrandumTests.Theory.Provider.Compile
public import DemonstrandumTests.Theory.Binding

/-!
The provider of the package of the tests of commitments, deployed with no hole of its own.

Its transfer (`Provider.packageTransfer`) is the route of the package carried, and its theorem
(`Provider.packageTheorem`) carries its game at one opening to the game of the package, which
the package's bound discharges (`DemonstrandumTests.Theory.Binding.binds`). With the author's
evidence as a bound of the ideal game, the deployed route of the non-interactive game has no
target: a bound of the argument, from the bound of the package and the evidence alone.

The value opened of a play of the provider's game is the one value heard where one opening of
one value is claimed, and nothing otherwise; the game of the package sees nothing else of it.
-/

namespace DemonstrandumTests.Theory.Provider.Package

open Demonstrandum OracleSpec OracleComp
open DemonstrandumTests.Theory.Commitment DemonstrandumTests.Theory.Provider.Compile

@[expose] public section

/-- The context of the provider's game at the interaction of the tests: the claim and the
values heard before the opening. -/
abbrev Context : Type := Nat × List (Heard (List Nat) Nat Byte)

/-- No path of the interaction compiled at the provider hears more than two values. -/
theorem packageHeardTwo (claim : Nat) :
    ((packageProvider.compile (fun _ => 1) names).hearing claim).heardAtMost 2 := by
  have same : (packageProvider.compile (fun _ => 1) names).hearing =
      (package.compile names).hearing :=
    Provider.ofPackage_hearing package read _ _ _ _ names
  rw [same]
  exact heardTwo claim

/-- The transfer of the provider at the interaction of the tests: the route of the package,
carried. -/
noncomputable def transfer {Bytes : Type} [DecidableEq Bytes]
    (line : Line Nat (Heard (List Nat) Nat Byte) Bytes) (drawing : Drawing Unit fun _ => Bool)
    (valid : Nat → Prop) :
    Route (packageProvider.nonInteractive (fun _ => 1) names line drawing drawn ∅
        Binding.classes valid)
      [packageProvider.ideal names drawing valid,
        packageProvider.game Context (fun _ => 1) 2 1 drawing drawn ∅ Binding.classes] :=
  Provider.packageTransfer package read _ _ _ names (fun _ => 1) 2 packageHeardTwo line drawing
    drawn ∅ Binding.classes valid

/-- The theorem of the provider: its game at one opening, carried to the game of the
package. -/
noncomputable def providerTheorem (drawing : Drawing Unit fun _ => Bool) :
    ProviderTheorem packageProvider Context (fun _ => 1) 2 1 drawing drawn ∅ Binding.classes :=
  Provider.packageTheorem package read _ _ _ Context (fun _ => 1) 2 drawing drawn ∅
    Binding.classes

-- The problem of the theorem is the game of the package.
example (drawing : Drawing Unit fun _ => Bool) :
    (providerTheorem drawing).problems = [package.extraction 2 read drawn ∅ Binding.classes] :=
  rfl

/-- The game of the provider at one opening is bounded by the loss of the package. -/
noncomputable def gameBound (drawing : Drawing Unit fun _ => Bool) :
    Route (packageProvider.game Context (fun _ => 1) 2 1 drawing drawn ∅ Binding.classes) [] :=
  (providerTheorem drawing).route.discharge Binding.binds

/-- **The deployed bound at the provider of the package.** From the author's evidence as a
bound of the ideal game, the deployed route of the non-interactive game over any line and
drawing has no target: the transfer and the theorem are terms, and the game of the package is
discharged by its bound. -/
noncomputable def deployedBound {Bytes : Type} [DecidableEq Bytes]
    (line : Line Nat (Heard (List Nat) Nat Byte) Bytes) (drawing : Drawing Unit fun _ => Bool)
    (valid : Nat → Prop) (evidence : Route (packageProvider.ideal names drawing valid) []) :
    Route (packageProvider.nonInteractive (fun _ => 1) names line drawing drawn ∅
      Binding.classes valid) [] :=
  (packageProvider.deployed (fun _ => 1) names line drawing drawn ∅ Binding.classes valid
      Context 2 1 (transfer line drawing valid) evidence (providerTheorem drawing) :
    Route _ [package.extraction 2 read drawn ∅ Binding.classes]).discharge Binding.binds

/-! ## What the provider's game reads of a play -/

-- One opening of one value: the value is offered.
example : onceOpened 1 [[7, 9]] = some [7, 9] := rfl

-- No opening, two openings, or one opening of two values: nothing is offered.
example : onceOpened 0 ([] : List (List Nat)) = none := rfl
example : onceOpened 2 [[7, 9], [7, 9]] = none := rfl
example : onceOpened 1 [[7, 9], [1]] = none := rfl

-- The built player gives the claim and the values before the opening as the context, the
-- commitment heard, and the opening as the one value opened.
example : packageOutput 2 ((9, [.oracle 2 (3 : Fin 256), .plain [7, 9]], ()) :
      Nat × List (Heard (List Nat) Nat Byte) × Unit) =
    (((9, [.oracle 2 3]), [⟨2, 3⟩], 1), [[7, 9]], ()) := rfl

-- Where the last of the first values is a commitment, there is no opening.
example : packageOutput 1 ((9, [.oracle 2 (3 : Fin 256), .plain [7, 9]], ()) :
      Nat × List (Heard (List Nat) Nat Byte) × Unit) =
    (((9, []), [], 0), [], ()) := rfl

end

end DemonstrandumTests.Theory.Provider.Package
