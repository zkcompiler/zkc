module

import QuodLibraryTests.Tree.Prover
import Demonstrandum.Bridge.Program.Reading
import Quod.Datum.Check.Total

/-! A decision that stops after its query is answered, at the tree provider.

The law of the provider's code compares acceptance, so it is stated at a decision that performs
operations and may stop after them, as at one that returns. The stage is the one of
`QuodLibraryTests.Tree.Prover` at a kind of three, with a decision that asks the vector at the
position drawn and then stops.

The verifier in hand is checked, and the check of totality refuses it. Its runs against the
fixed functions, on proofs written by hand since the prover gives none where the decision
stops: at a proof that opens the position drawn, the answers of the reader find the opening,
the decision gets its answer and stops, and the run ends with a stop before any hash of the
tree is asked, since the reader checks the openings after the decision. The same holds at a
proof that opens the position drawn at a leaf that is not the vector's: the stop comes before
the check that would reject it. At a proof that opens another position the answers find no
opening and the run rejects. None of the three is an acceptance.

The controls: with the decision that returns after the same query, the verifier accepts the
first proof after the hashes of both openings, and rejects the second after the hashes of its
first opening.

The theory's side reads a decision as deciding, and there a process that ends with a stop is
the failure after what it asked before (`stop_gives_nothing`, a fact of every such process; it
is not evaluated at this decision here). So the code accepts at none of these proofs, and it
ends differently from a side that rejects: it stops where it has not checked an opening. A
comparison of the runs that do not reject would not hold of it. -/

namespace QuodLibraryTests.Tree.StopsLate

open Quod.Datum QuodLibrary.Tree Demonstrandum OracleSpec OracleComp
open QuodLibraryTests.Tree.Prover

/-- A decision that asks the vector at the position drawn and then stops. -/
def stoppingDecision : Resolved :=
  .mk { vocabulary := jointAt 3
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, transcriptAt 3], Core.unit,
          ⟨[.ofKind (key% "vector") .query], []⟩⟩
        body := .mk [
          .compute vectorHandle (.project 0 0),
          .compute (.bounded (.literal 3)) (.project 1 1),
          .op .nat (.ofKind (key% "vector") .query) ⟨[], []⟩ [1, 0],
          .exit .stop,
          .compute Core.unit (.tuple [])] 0 } 0 [] [] [] []

/-- The verifier that the reader gives at the decision that stops. -/
def stopping : Option Resolved :=
  reader.verifier deployment [] (stageAt 3) (hearerAt 3) stoppingDecision

-- The reader gives a verifier, which is checked code, and the check of totality refuses it.
example : stopping.map (·.checked (jointAt 3)) = some true := by decide +kernel
example : stopping.map Resolved.stopFree = some false := by decide +kernel

-- The prover gives no proof where the decision stops: it runs the decision to find what to
-- open.
example : (reader.prover deployment [] (stageAt 3) (hearerAt 3) stoppingDecision
    (speakerAt 3)).map (fun prover => proofOf library.interpretation (some prover) 1 [5, 9, 4]) =
    some none := by
  decide +kernel

/-- How a run of a verifier on a proof ends, at an offset of the line's hash: no end where it
accepts, and the number of hashes of the tree that it asked. -/
def outcome (verifier : Option Resolved) (offset : Nat) (proof : List UInt8) :
    Option (Option Ending × Nat) :=
  verifier.map fun code =>
    let ran := runCached library.interpretation offset
      (meaning library.interpretation code [] [.bytes ⟨#[]⟩, .tuple [], .bytes ⟨proof.toArray⟩])
      ([], [])
    (match ran.1 with
      | .ok _ => none
      | .error which => some which, ran.2.2.length)

/-- A proof at the vector of 5, 9 and 4: the root, and twice the opening of the position 2 at
its leaf, 4. -/
def opened : List UInt8 := [2, 139, 1, 4, 2, 4, 5, 35, 4, 2, 4, 5, 35]

/-- The same with the leaf 9 at the position 2, which is not the vector's. -/
def misopened : List UInt8 := [2, 139, 1, 4, 2, 9, 5, 35, 4, 2, 9, 5, 35]

/-- A proof that opens the position 0. -/
def elsewhere : List UInt8 := [2, 139, 1, 4, 0, 5, 10, 27, 4, 0, 5, 10, 27]

-- At the offset 1 the coin of the verifier that stops is the position 2. The decision gets its
-- answer from the opening and stops, before any hash of the tree; so does the run at the leaf
-- that is not the vector's; and where no opening is at the position, the run rejects.
example : outcome stopping 1 opened = some (some .stop, 0) := by decide +kernel
example : outcome stopping 1 misopened = some (some .stop, 0) := by decide +kernel
example : outcome stopping 1 elsewhere = some (some .reject, 0) := by decide +kernel

-- The controls, at the decision that returns after the same query, whose coin at the offset 0
-- is the position 2: the verifier accepts the proof after the three hashes of each opening,
-- and rejects the leaf that is not the vector's after the hashes of the first.
example : outcome (verifyAt 3 1) 0 opened = some (none, 6) := by decide +kernel
example : outcome (verifyAt 3 1) 0 misopened = some (some .reject, 3) := by decide +kernel

/-- Read as deciding, a process that ends with a stop is the failure after what it asked
before: it gives nothing, whatever was answered. -/
theorem stop_gives_nothing {v : Vocabulary} {I : Interpretation v} {α β : Type}
    (first : Process I α) :
    decidingOf I (first >>= fun _ => (exit .stop : Process I β)) =
      decidingOf I first >>= fun _ => failure := by
  rw [decidingOf_bind]
  exact bind_congr fun _ => decidingOf_exit .stop

end QuodLibraryTests.Tree.StopsLate
