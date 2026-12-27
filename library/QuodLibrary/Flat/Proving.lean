module

public import QuodLibrary.Flat.Prover.Datum
public import QuodLibrary.Flat.Unit
public import Demonstrandum.Statement.Catalogue.Prover

/-!
# The prover's part of the flat hash

What a prover runs of the flat hash as a commitment to a kind (`QuodLibrary.Flat.committing?`),
beside the meaning of its unit. The commit asks the hash of a payload, which the unit declares, and
the present asks nothing (`asks_of_run`). A prover runs the flat hash at a kind where a verifier has
its code there, and at no other (`commits_iff`).
-/

namespace QuodLibrary.Flat

open Quod.Datum Demonstrandum

@[expose] public section

/-- What a prover runs of the flat hash at the key of a use, for digests of a number of bytes. -/
def run (width : Nat) (key : Key) : PlacedProver where
  commits format := committing? key format [width]

/-- What a prover runs of the unit at a use: none for digests of no bytes, which it does not
take. -/
def provingAt (use : UnitUse) (_ : Nat) : Option PlacedProver :=
  match use.arguments with
  | [width] => if width = 0 then none else some (run width use.key)
  | _ => none

end

public section

/-- What a prover runs of the unit at a use is of the bytes of a digest that the use gives. -/
theorem run_of_provingAt {capacity : Nat} {use : UnitUse} {made : PlacedProver}
    (runs : provingAt use capacity = some made) :
    ∃ width, use.arguments = [width] ∧ width ≠ 0 ∧ made = run width use.key := by
  unfold provingAt at runs
  split at runs
  · next width given =>
    split at runs <;> cases runs
    exact ⟨width, given, ‹_›, rfl⟩
  · cases runs

/-- **What a prover runs of the flat hash asks its hash**, and nothing else. -/
theorem asks_of_run {width format : Nat} {key : Key} {types : List TypeDecl}
    {functions : List FunctionDecl} {kind : KindDecl} {code : CommittingCode}
    (gives : (run width key).commits format types functions kind = some code) :
    ∀ asked ∈ code.commit.signature.interface.keys ++ code.present.signature.interface.keys,
      asked = (payloadHash key width).key := by
  simp only [run, committing?] at gives
  split at gives <;> cases gives
  intro asked among
  simpa [Flat.committing, Resolved.closed, Resolved.signature, Signature.atInstance, Interface.at,
    Flat.asks] using among

/-- What a prover runs of the flat hash is what is asked beside the record of its unit. -/
theorem lawful_run {width capacity : Nat} {use : UnitUse} (given : use.arguments = [width])
    (positive : width ≠ 0) : (run width use.key).Lawful record use capacity where
  commits _ _ _ _ _ gives key asked := by
    refine ⟨declarations use.key width, ?_, asks_of_run gives key asked ▸ List.mem_cons_self⟩
    simp only [record, given]
    exact ite_eq_right positive

/-- **A prover runs the flat hash at a kind where a verifier has its code there**, at every use, and
nowhere else. -/
theorem commits_iff (use : UnitUse) (capacity format : Nat) (types : List TypeDecl)
    (functions : List FunctionDecl) (kind : KindDecl) :
    ((provingAt use capacity).bind (·.commits format types functions kind)).isSome =
      ((meaning use capacity).bind (·.commits format types functions kind)).isSome := by
  obtain ⟨_, _, arguments, _⟩ := use
  match arguments with
  | [] | _ :: _ :: _ => rfl
  | [width] =>
    by_cases empty : width = 0
    · simp [provingAt, meaning, empty]
    · by_cases plain : kind.statics.types.isEmpty = true <;>
        simp [provingAt, meaning, empty, run, placed, committing?, code?, plain]

end

@[expose] public section

/-- The unit with what a prover runs of it. -/
def proving : ProvingUnit where
  record := record
  runs := provingAt
  lawful use capacity placed runs := by
    obtain ⟨width, given, positive, rfl⟩ := run_of_provingAt runs
    exact lawful_run given positive

end

end QuodLibrary.Flat
