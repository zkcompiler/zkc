module

public import Demonstrandum.Theory.Provider.Package
public import DemonstrandumTests.Theory.Provider.Compile
public import DemonstrandumTests.Theory.Binding

/-!
The game of the provider of the package of the tests of commitments.

Its theorem (`Provider.packageTheorem`) carries its game at one opening to the game of the package,
which the package's bound discharges (`DemonstrandumTests.Theory.Binding.binds`).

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

/-! ## What the provider's game reads of a play -/

-- One opening of one value: the value is offered.
example : onceOpened 1 [[7, 9]] = some [7, 9] := rfl

-- No opening, two openings, or one opening of two values: nothing is offered.
example : onceOpened 0 ([] : List (List Nat)) = none := rfl
example : onceOpened 2 [[7, 9], [7, 9]] = none := rfl
example : onceOpened 1 [[7, 9], [1]] = none := rfl

end

end DemonstrandumTests.Theory.Provider.Package
