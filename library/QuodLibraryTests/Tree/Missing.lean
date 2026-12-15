module

public import QuodLibraryTests.Tree.Prover

/-! What an honest run that does not accept leaves, at the stage of the vector of three, under
the fixed functions of `QuodLibraryTests.Tree.Prover` (`runCached`), recorded with the cells
of the line that it asks and the queries of the tree's hash.

A coin below three from a slot of one byte is missing where the byte is three modulo four. At one
block, the run at the offset 0 accepts (`QuodLibraryTests.Tree.Prover`); at the offset 1 the seed
of its one cell of the line is missing, the prover stops at the coin, the verifier rejects, and
the cache of the line holds the cell with its missing seed, beside the commitment's queries of the
tree's hash alone. From a cache that holds that cell already, the same run asks no new cell: the
missing seed is the earlier one. The runs at two blocks are in
`QuodLibraryTests.Tree.MissingBlocks`. These are what the law of the prover's code says of the
cells that an honest run leaves (`QuodLibrary.Tree.TreeProverLaw`), read at a rejected outcome:
the cache holds a missing seed, and its new cells are at most one a block. -/

namespace QuodLibraryTests.Tree.Missing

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

/-- What a run shows: whether it accepts, the cells of the line after the prover and after both,
which of the seeds are missing for a coin below three, and the queries of the tree's hash. -/
def outline (result : Option (Bool × Caches × Caches)) :
    Option (Bool × Nat × Nat × List Bool × Nat) :=
  result.map fun (accepted, (proverCells, _), (cells, hashes)) =>
    (accepted, proverCells.length, cells.length, cells.map (fun cell => cell.2 % 4 == 3),
      hashes.length)

/-! ## One block -/

example : outline (honestWith (proveAt 3 2) (verifyAt 3 2) 1 [5, 9, 4] ([], [])) =
    some (false, 1, 1, [true], 7) := by
  decide +kernel

/-- The cache of the line that the rejected run leaves. -/
def leftAt : Caches :=
  match honestWith (proveAt 3 2) (verifyAt 3 2) 1 [5, 9, 4] ([], []) with
  | some (_, _, (cells, _)) => (cells, [])
  | none => ([], [])

example : outline (honestWith (proveAt 3 2) (verifyAt 3 2) 1 [5, 9, 4] leftAt) =
    some (false, 1, 1, [true], 7) := by
  decide +kernel

end

end QuodLibraryTests.Tree.Missing
