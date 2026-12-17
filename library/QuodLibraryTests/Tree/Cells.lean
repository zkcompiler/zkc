module

public import QuodLibraryTests.Tree.Prover

/-! The cells of the line that an honest run leaves, at the stage of the vector of three, under
the fixed functions of `QuodLibraryTests.Tree.Prover` (`runCached`), recorded with the cells
of the line that it asks.

A coin below three is the residue of the slot's byte, so no seed misses it. At one block, the
run at the offset 3 accepts; the prover asks the one cell of the line, and the verifier asks no
cell that the prover did not. From a cache that holds that cell already, the same run asks no
new cell: its seed is the earlier one. The runs at two blocks are in
`QuodLibraryTests.Tree.CellsBlocks`. These are what the law of the prover's code says of the
cells that an honest run leaves (`QuodLibrary.Tree.TreeProverLaw`): its new cells are at most
one a block, each asked by the prover. -/

namespace QuodLibraryTests.Tree.Cells

open Quod.Datum QuodLibrary.Tree Demonstrandum OracleSpec OracleComp
open QuodLibraryTests.Tree.Prover

@[expose] public section

/-- The honest run at given programs, an offset, a vector and what earlier runs left: whether
the verifier accepts, what the prover left and what both left. -/
def honestWith (prove verify : Option Resolved) (offset : Nat) (vector : List Nat)
    (start : Caches) : Option (Bool × Caches × Caches) :=
  match prove, verify with
  | some prover, some verifier =>
    let made := runCached library.interpretation offset (meaning library.interpretation prover []
      [.bytes ⟨#[]⟩, .tuple [], .sequence (vector.map Val.nat).toArray]) start
    match made.1 with
    | .ok (.bytes proof) =>
      let checked := runCached library.interpretation offset
        (meaning library.interpretation verifier [] [.bytes ⟨#[]⟩, .tuple [], .bytes proof])
        made.2
      some (match checked.1 with | .ok _ => true | _ => false, made.2, checked.2)
    | _ => some (false, made.2, made.2)
  | _, _ => none

/-- What a run shows: whether it accepts, and the cells of the line after the prover and after
both. -/
def outline (result : Option (Bool × Caches × Caches)) : Option (Bool × Nat × Nat) :=
  result.map fun (accepted, (proverCells, _), (cells, _)) =>
    (accepted, proverCells.length, cells.length)

/-! ## One block -/

example : outline (honestWith (proveAt 3 2) (verifyAt 3 2) 3 [5, 9, 4] ([], [])) =
    some (true, 1, 1) := by
  decide +kernel

/-- The cache of the line that the run leaves. -/
def leftAt : Caches :=
  match honestWith (proveAt 3 2) (verifyAt 3 2) 3 [5, 9, 4] ([], []) with
  | some (_, _, (cells, _)) => (cells, [])
  | none => ([], [])

example : outline (honestWith (proveAt 3 2) (verifyAt 3 2) 3 [5, 9, 4] leftAt) =
    some (true, 1, 1) := by
  decide +kernel

end

end QuodLibraryTests.Tree.Cells
