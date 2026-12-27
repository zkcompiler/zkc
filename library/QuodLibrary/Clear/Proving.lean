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

/-- What a prover runs of the payload in the clear at the key of a use. -/
def run (key : Key) : PlacedProver where
  commits format := committing? key format []

/-- What a prover runs of the unit at a use, which gives no argument. -/
def provingAt (use : UnitUse) (_ : Nat) : Option PlacedProver :=
  match use.arguments with
  | [] => some (run use.key)
  | _ => none

end

public section

/-- A prover runs the same of the unit at each use that it takes, but for the key. -/
theorem run_of_provingAt {capacity : Nat} {use : UnitUse} {made : PlacedProver}
    (runs : provingAt use capacity = some made) : use.arguments = [] ∧ made = run use.key := by
  unfold provingAt at runs
  split at runs <;> cases runs
  exact ⟨‹_›, rfl⟩

/-- What a prover runs of the payload in the clear asks nothing. -/
theorem asks_of_run {format : Nat} {key : Key} {types : List TypeDecl}
    {functions : List FunctionDecl} {kind : KindDecl} {code : CommittingCode}
    (gives : (run key).commits format types functions kind = some code) :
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
  obtain ⟨_, _, arguments, _⟩ := use
  match arguments with
  | _ :: _ => rfl
  | [] =>
    by_cases plain : kind.statics.types.isEmpty = true <;>
      simp [provingAt, meaning, run, placed, committing?, code?, plain]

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
