module

public import QuodLibraryTests.HashTree.Shares
public import QuodLibraryTests.Clear.At
public import QuodLibrary.Commitment.Reader
public import QuodLibrary.HashTree.Law
import DemonstrandumTests.Support.KernelRfl

/-! The laws of the packages, the stage's reader and the tree, applied in full at the test library's
tree and at its payload in the clear: every hypothesis is given at the stage of the two uses.

At each use, the package of checks simulates the checking handler and the package of commitments
the committing handler, at every operation of the use's kind but the send and the receive
(`checking_simulated`, `committing_simulated`), and the stage's reader reads the stage's hearing at
names off the wire (`wire_read`). At the tree, the check of a path at the fixed functions is the
theory's check (`check_path`), and the commit of three entries is the root and the rows of the
theory's tree (`commit_rows`). -/

@[expose] public section

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt vectorUse digestOf)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served clearPrograms)
open scoped Classical

/-! ## At the tree -/

namespace Tree

/-- **The package of checks at the tree simulates the checking handler**: at an operation that is
not of the kind's send, the checking handler's step at a table is the installed package's step at
the table written as a value. -/
theorem checking_simulated :
    ∀ (operation : Operation J) (table : Handles OracleLabel (ComOf J (groundsOf Run.uses))),
      (∀ kind action, operation.declaration.key = .ofKind kind action → kind ∈ [Tag] ∧
        action ≠ .send) →
      Prod.map id (fun next => (Val.tuple [], tableOf J next)) <$>
          (checking J (groundsOf Run.uses) test (.inl operation)).run table =
        (Classical.choose installed operation).run (.tuple [], tableOf J table) :=
  checkingPackage_simulates J (jointAt 3) Run.uses test serves declared setups shares
    (Classical.choose_spec installed) [Tag] all

/-- **The package of commitments at the tree simulates the committing handler**: at an operation
that is not of the kind's receive, the committing handler's step at a table is the installed
package's step at the table held as a value. -/
theorem committing_simulated :
    ∀ (operation : Operation J) (table : Handles OracleLabel (SavedOf J (groundsOf Run.uses))),
      (∀ kind action, operation.declaration.key = .ofKind kind action → kind ∈ [Tag] ∧
        action ≠ .receive) →
      Prod.map id (fun next => (Val.tuple [], heldTable J next)) <$>
          (committing J (groundsOf Run.uses) programs (.inl operation)).run table =
        (Classical.choose commits_installed operation).run (.tuple [], heldTable J table) :=
  committingPackage_simulates J (jointAt 3) Run.uses programs serves declared setups commitShares
    (Classical.choose_spec commits_installed) [Tag] all

/-- **The stage's reader reads the hearing at names of the tree's stage off the wire**: the
hearing through the reader is a positional reading of the compiled hearing, and it reaches a
transcript along a path of chunks exactly where the compiled hearing reaches it along heard values
whose wire form is the path. -/
theorem wire_read :
    let compiled := provider.compile (occurrenceFormat J 0 g exact)
      (namesOf J 0 (hearerAt 3) (decisionAt 3 2) [] claim)
    let wire := fun stated =>
      Hearing.through (stageReader J 0 g (kindAt stated)) [] (compiled.hearing stated)
    Nonempty (PositionalReading wire compiled.hearing) ∧
      ∀ stated (path : Path (List UInt8) (CoinTypeOf (jointAt 3)) (CoinOf J)) transcript,
        (wire stated).advance path = some (.done transcript) ↔
          ∃ heard, Path.mapHeard (wireOf J 0 g) heard = path ∧
            (compiled.hearing stated).advance heard = some (.done transcript) :=
  stage_reads J 0 g exact said canonical provider (hearerAt 3) (decisionAt 3 2) [] claim kindAt
    kinds

/-- **The tree's check at the fixed functions is the theory's check of the path**: at the root
`digestOf 135`, the position 2, the entry 4 and the siblings `digestOf 1` and `digestOf 35`, the
check's meaning is whether the theory's check of the opening with the siblings turned round
passes. -/
theorem check_path :
    simulateQ (fixedAll J fixed)
        (meaning J (HashTree.code vectorUse 0 1 [] Run.kind sizes).check []
          [.tuple [], encode J.carrier (HashTree.digestType 1) (digestOf 135), .nat 2,
            encode J.carrier (Run.kind.answer.eval [] [] []) (4 : Nat),
            .sequence ([digestOf 1, digestOf 35].map
              (encode J.carrier (HashTree.digestType 1))).toArray]) =
      some (.bool (simulateQ functions (checkOpening
        (OpeningFormat.self (List UInt8) (El J.carrier (HashTree.digestType 1)))
        (sizes.depth.eval [] []) (digestOf 135)
        ⟨2, writeValue J.formats 0 (Run.kind.answer.eval [] [] []) (4 : Nat),
          [digestOf 1, digestOf 35].reverse⟩).run).run.isSome) :=
  HashTree.treeCheck_law J vectorUse 0 1 [] Run.kind sizes [] (HashTree.digestType 1) shaped fixed
    functions (agrees functions) holding counted scope (digestOf 135) 2 (by decide +kernel)
    (4 : Nat) [digestOf 1, digestOf 35] rfl

/-- **The tree's commit at the fixed functions is the root and the rows of the theory's tree**: the
commit of the entries 5, 9 and 4 is the digest of the theory's tree of their leaves and its rows. -/
theorem commit_rows :
    let built := (simulateQ functions (buildTree (sizes.depth.eval [] [])
      (leavesOf J (item := Run.kind.answer.eval [] [] []) 0 ([5, 9, 4] : List Nat)
        (sizes.depth.eval [] [])))).run
    simulateQ (fixedAll J fixed)
        (meaning J (HashTree.code vectorUse 0 1 [] Run.kind sizes).commit []
          [.tuple [], .sequence (([5, 9, 4] : List Nat).map
            (encode J.carrier (Run.kind.answer.eval [] [] []))).toArray]) =
      some (.tuple [encode J.carrier (HashTree.digestType 1) built.digest,
        .sequence ((rowsOf built).map fun row =>
          .sequence (row.map (encode J.carrier (HashTree.digestType 1))).toArray).toArray]) :=
  HashTree.treeCommit_law J vectorUse 0 1 [] Run.kind sizes [] (HashTree.digestType 1) shaped fixed
    functions (agrees functions) holding counted scope ([5, 9, 4] : List Nat) rfl

end Tree

/-! ## At the payload in the clear -/

namespace Clear

/-- **The package of checks of the payload in the clear simulates the checking handler**: at an
operation that is not of the kind's send, the checking handler's step at a table is the installed
package's step at the table written as a value. -/
theorem checking_simulated :
    ∀ (operation : Operation J) (table : Handles OracleLabel (ComOf J (groundsOf Run.clear))),
      (∀ kind action, operation.declaration.key = .ofKind kind action → kind ∈ [Tag] ∧
        action ≠ .send) →
      Prod.map id (fun next => (Val.tuple [], tableOf J next)) <$>
          (checking J (groundsOf Run.clear) test (.inl operation)).run table =
        (Classical.choose installed operation).run (.tuple [], tableOf J table) :=
  checkingPackage_simulates J (jointAt 3) Run.clear test serves declared setups shares
    (Classical.choose_spec installed) [Tag] all

/-- **The package of commitments of the payload in the clear simulates the committing handler**: at
an operation that is not of the kind's receive, the committing handler's step at a table is the
installed package's step at the table held as a value. -/
theorem committing_simulated :
    ∀ (operation : Operation J) (table : Handles OracleLabel (SavedOf J (groundsOf Run.clear))),
      (∀ kind action, operation.declaration.key = .ofKind kind action → kind ∈ [Tag] ∧
        action ≠ .receive) →
      Prod.map id (fun next => (Val.tuple [], heldTable J next)) <$>
          (committing J (groundsOf Run.clear) clearPrograms (.inl operation)).run table =
        (Classical.choose commits_installed operation).run (.tuple [], heldTable J table) :=
  committingPackage_simulates J (jointAt 3) Run.clear clearPrograms serves declared setups
    commitShares (Classical.choose_spec commits_installed) [Tag] all

/-- **The stage's reader reads the hearing at names of the clear stage off the wire**: the hearing
through the reader is a positional reading of the compiled hearing, and it reaches a transcript
along a path of chunks exactly where the compiled hearing reaches it along heard values whose wire
form is the path. -/
theorem wire_read :
    let compiled := provider.compile (occurrenceFormat J 0 g exact)
      (namesOf J 0 (hearerAt 3) (decisionAt 3 2) [] claim)
    let wire := fun stated =>
      Hearing.through (stageReader J 0 g (kindAt stated)) [] (compiled.hearing stated)
    Nonempty (PositionalReading wire compiled.hearing) ∧
      ∀ stated (path : Path (List UInt8) (CoinTypeOf (jointAt 3)) (CoinOf J)) transcript,
        (wire stated).advance path = some (.done transcript) ↔
          ∃ heard, Path.mapHeard (wireOf J 0 g) heard = path ∧
            (compiled.hearing stated).advance heard = some (.done transcript) :=
  stage_reads J 0 g exact said canonical provider (hearerAt 3) (decisionAt 3 2) [] claim kindAt
    kinds

end Clear

end QuodLibraryTests.Commitment.Premises

end
