module

public import Demonstrandum.Theory.Commitment.Route
public import Demonstrandum.Theory.StateRestoration.Bound
public import DemonstrandumTests.Theory.SameNumber
public import DemonstrandumTests.Theory.Binding
public import DemonstrandumTests.Theory.EqualRatio

/-!
A protocol with an oracle message, closed in the theory from the lemma of the protocol to a
bound of its non-interactive game, with no assumption left.

The oracle message of the protocol of `DemonstrandumTests.Theory.SameNumber` is a
commitment of the package of `DemonstrandumTests.Theory.Commitment` (the hash of the items,
opened by the items), under a hash that is drawn as it is asked. The chain: the
round-by-round record at payloads (`sound`) bounds state restoration of the ideal
interaction; the bound of the game of the package (`binds`) is the package's own; the
commitment route and the route of a line carry the two to the non-interactive game
(`bounded`).

What this is not: a statement about code. The interaction is written in the theory, at
names; the joint from a scheme's code with a package to it waits on the deployment of a
scheme.
-/

namespace DemonstrandumTests.Theory.SameNumberSound

open Demonstrandum Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Theory.Commitment (package read drawn Byte)
open DemonstrandumTests.Theory.Binding
open DemonstrandumTests.Theory.SameNumber

@[expose] public section

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-- A line that writes a claim and heard values as they are. -/
def written : Line (F × F) (Heard (List Nat) Nat Byte)
    ((F × F) × List (Heard (List Nat) Nat Byte)) where
  write := id
  read := some
  read_write := fun _ => rfl
  write_read := fun _ _ read => (Option.some.inj read).symm

/-- The route of the non-interactive game with no target left: the ideal game is discharged
by the record of the protocol, and the game of the package by its bound. -/
noncomputable def route :
    Route (package.nonInteractive (names F) (written F) (EqualRatio.oneCoin F) 2 drawn ∅ classes
      (same F) (fun _ (_ : Unit) => True) ((keeps F).comap Heard.unsalted).extract) [] :=
  ((package.directRoute (names F) (written F) (EqualRatio.oneCoin F) 2 (heardTwo F) read drawn ∅
    classes (same F) _ _).discharge
      (((sound F).salted Byte).stateRestoration (EqualRatio.oneCoin F) 1 (oneBlock F) _
        fun _ _ => le_rfl)).discharge binds

/-- **The non-interactive game is bounded**: a player that asks a number of cells, asks the
hash and gives a commitment and its opening wins with at most one over the size of the field
for each cell and one more, and the loss of the package at the commitments of those cells. -/
theorem bounded :
    (package.nonInteractive (names F) (written F) (EqualRatio.oneCoin F) 2 drawn ∅ classes
      (same F) (fun _ (_ : Unit) => True) ((keeps F).comap Heard.unsalted).extract).bounded
      fun budget => ((budget cells + 1 : Nat) : ENNReal) / Fintype.card F +
        loss (CommitmentPackage.extractionCounts 2 budget) :=
  fun budget player held => ((route F).bounded budget player held).trans (le_of_eq (by
    simp [route, Route.discharge, Route.substitute, Route.ofBounded, CommitmentPackage.directRoute,
      CommitmentPackage.route, Line.route, Constructions.after, Constructions.append,
          Construction.andThen,
      EqualRatio.oneCoin, div_eq_mul_inv]))

-- A player that asks nothing: one over the size of the field for the one coin, and one over
-- the size of the range of the hash for the one draw of the check.
example :
    ((0 + 1 : Nat) : ENNReal) / Fintype.card F + loss (CommitmentPackage.extractionCounts 2 fun _
        => 0) =
      1 / Fintype.card F + 1 / 256 := by
  simp [loss, CommitmentPackage.extractionCounts]

end

end DemonstrandumTests.Theory.SameNumberSound
