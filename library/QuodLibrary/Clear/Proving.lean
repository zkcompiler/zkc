module

public import QuodLibrary.Clear.Prover.Datum
public import QuodLibrary.Clear.Unit
public import Demonstrandum.Statement.Catalogue.Prover

/-!
# The prover's part of the payload in the clear

What a prover runs of the payload as its own commitment (`QuodLibrary.Clear.committing?`), beside
the meaning of its unit. It asks nothing (`asks_of_run`). A prover runs it at a kind where a
verifier has its code there, and at no other (`commits_iff`).
-/

namespace QuodLibrary.Clear

open Quod.Datum Demonstrandum

@[expose] public section

/-- What a prover runs of the payload in the clear, at every use. -/
def run : PlacedProver where
  commits _ := committing?

/-- What a prover runs of the unit at a use, which gives no argument. -/
def provingAt (use : UnitUse) (_ : Nat) : Option PlacedProver :=
  (Arguments.nothing? use.arguments).map fun _ => run

end

public section

/-- A prover runs the same of the unit at each use that it takes. -/
theorem run_of_provingAt {capacity : Nat} {use : UnitUse} {made : PlacedProver}
    (runs : provingAt use capacity = some made) : use.arguments = [] ∧ made = run :=
  Arguments.of_nothing runs

/-- What a prover runs of the payload in the clear asks nothing. -/
theorem asks_of_run {format : Nat} {types : List TypeDecl} {functions : List FunctionDecl}
    {kind : KindDecl} {code : CommittingCode}
    (gives : run.commits format types functions kind = some code) :
    code.commit.signature.interface.keys ++ code.present.signature.interface.keys = [] := by
  simp only [run, committing?] at gives
  split at gives <;> cases gives
  rfl

/-- **A prover runs the payload in the clear at a kind where a verifier has its code there**, at
every use, and nowhere else. -/
theorem commits_iff (use : UnitUse) (capacity format : Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) (kind : KindDecl) :
    ((provingAt use capacity).bind (·.commits format types functions kind)).isSome =
      ((meaning use capacity).bind (·.commits format types functions kind)).isSome := by
  unfold provingAt meaning
  cases Arguments.nothing? use.arguments with
  | none => rfl
  | some _ =>
    by_cases plain : kind.statics.types.isEmpty = true <;>
      simp [run, placed, committing?, code?, plain]

end

@[expose] public section

/-- The unit with what a prover runs of it. -/
def proving : ProvingUnit where
  record := record
  runs := provingAt
  lawful use capacity placed runs := by
    obtain ⟨-, rfl⟩ := run_of_provingAt runs
    exact {
      commits := by
        intro _ _ _ _ _ gives _ asked
        rw [asks_of_run gives] at asked
        cases asked }

end

end QuodLibrary.Clear
