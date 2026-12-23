module

public import QuodLibraryTests.HashTree.Shares
public import QuodLibraryTests.Clear.At
public import QuodLibrary.Commitment.Reader
public import QuodLibrary.HashTree.Law
public import QuodLibraryTests.Transport.Opening.Stage
public import QuodLibraryTests.Flat.Case
public import Demonstrandum.Bridge.Opening.CommittingStage
public import Demonstrandum.Bridge.Opening.Entry
public import QuodLibraryTests.HashTree.Reads

/-! The laws of the packages, the stage's reader and the tree, applied in full at the test library's
tree and at its payload in the clear: every hypothesis is given at the stage of the two uses.

At each use, the package of checks simulates the checking handler and the package of commitments
the committing handler, at every operation of the use's kind but the send and the receive
(`checking_simulated`, `committing_simulated`), and the stage's reader reads the stage's hearing at
names off the wire (`wire_read`). At the tree, the check of a path at the fixed functions is the
theory's check (`check_path`), and it is false at a wrong sibling or a wrong answer
(`refuse_sibling`, `refuse_answer`); the commit of three entries is the root and the rows of the
theory's tree (`commit_rows`), and the presentation of a built tree at a position is its siblings
from the leaf up (`present_siblings`). At the payload's hash in the clear, the check of a root, a
position, an answer and a payload is whether the hash of the payload is the root and its entry at
the position is the answer (`FlatCase.check_payload`).

The laws of the checking and the committing handlers at a stage, and of the verifier's and the
sender's processes, are applied at both uses with every hypothesis given and checked for
elaboration (`checked_decision`, `checked_hearer`, `checked_stage`, `verifierDef_process`,
`committing_speaker`, `committing_decision`, `committing_stage`, `senderDef_process`). At the
tree's table, the line's hash of the bytes `[1, 2, 3]` from empty caches is the line's random
oracle at those bytes (`line_answered`), and the entry of the deployed verifier holds at the tree's
use with every hypothesis given (`entered`) and gives a route with no added loss (`entryRoute`);
`entry_le` is applied at both uses and checked for elaboration. -/

@[expose] public section

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse digestOf)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served clearPrograms)
open Demonstrandum.Opening.Saying
open QuodLibrary.Transport (lineDraw verifierDef_process senderDef_process)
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

/-- **The tree's check refuses a wrong sibling**: at the root `digestOf 135`, the position 2 and the
entry 4, with the first sibling `digestOf 2` for `digestOf 1`, the check's meaning at the fixed
functions is false. By `treeCheck_law` it is the theory's check of that opening, which fails at the
equality of digests that the values decide. -/
theorem refuse_sibling :
    simulateQ (fixedAll J fixed)
        (meaning J (HashTree.code vectorUse 0 1 [] Run.kind sizes).check []
          [.tuple [], encode J.carrier (HashTree.digestType 1) (digestOf 135), .nat 2,
            encode J.carrier (Run.kind.answer.eval [] [] []) (4 : Nat),
            .sequence ([digestOf 2, digestOf 35].map
              (encode J.carrier (HashTree.digestType 1))).toArray]) =
      some (.bool false) := by
  refine (HashTree.treeCheck_law J vectorUse 0 1 [] Run.kind sizes [] (HashTree.digestType 1)
    shaped fixed functions (agrees functions) holding counted scope (digestOf 135) 2
    (by decide +kernel) (4 : Nat) [digestOf 2, digestOf 35] rfl).trans ?_
  let _ : DecidableEq (El J.carrier (HashTree.digestType 1)) := El.decEq J.carrier J.equal _
  have fails : (simulateQ functions (checkOpening
      (OpeningFormat.self (List UInt8) (El J.carrier (HashTree.digestType 1)))
      (sizes.depth.eval [] []) (digestOf 135)
      ⟨2, writeValue J.formats 0 (Run.kind.answer.eval [] [] []) (4 : Nat),
        [digestOf 2, digestOf 35].reverse⟩).run).run.isSome = false := by decide +kernel
  rw [← fails]
  congr
  exact Subsingleton.elim _ _

/-- **The tree's check refuses a wrong answer**: at the root `digestOf 135`, the position 2 and the
siblings `digestOf 1` and `digestOf 35`, with the entry 5 for 4, the check's meaning at the fixed
functions is false. By `treeCheck_law` it is the theory's check of that opening, which fails at the
equality of digests that the values decide. -/
theorem refuse_answer :
    simulateQ (fixedAll J fixed)
        (meaning J (HashTree.code vectorUse 0 1 [] Run.kind sizes).check []
          [.tuple [], encode J.carrier (HashTree.digestType 1) (digestOf 135), .nat 2,
            encode J.carrier (Run.kind.answer.eval [] [] []) (5 : Nat),
            .sequence ([digestOf 1, digestOf 35].map
              (encode J.carrier (HashTree.digestType 1))).toArray]) =
      some (.bool false) := by
  refine (HashTree.treeCheck_law J vectorUse 0 1 [] Run.kind sizes [] (HashTree.digestType 1)
    shaped fixed functions (agrees functions) holding counted scope (digestOf 135) 2
    (by decide +kernel) (5 : Nat) [digestOf 1, digestOf 35] rfl).trans ?_
  let _ : DecidableEq (El J.carrier (HashTree.digestType 1)) := El.decEq J.carrier J.equal _
  have fails : (simulateQ functions (checkOpening
      (OpeningFormat.self (List UInt8) (El J.carrier (HashTree.digestType 1)))
      (sizes.depth.eval [] []) (digestOf 135)
      ⟨2, writeValue J.formats 0 (Run.kind.answer.eval [] [] []) (5 : Nat),
        [digestOf 1, digestOf 35].reverse⟩).run).run.isSome = false := by decide +kernel
  rw [← fails]
  congr
  exact Subsingleton.elim _ _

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

/-- A tree of depth two over one-byte digests: the root, the two nodes below it and the four
leaves. -/
def witnessTree : Full := built (digestOf 135) (digestOf 35) (digestOf 23)
  (digestOf 6) (digestOf 10) (digestOf 5) (digestOf 1)

/-- **The tree's presentation of a built tree is its siblings from the leaf up**: at the payload of
the stage's witness, the rows of `witnessTree` and the position 2, the presentation is the siblings
of the position in the theory's tree, turned round. -/
theorem present_siblings :
    meaning J (HashTree.code vectorUse 0 1 [] Run.kind sizes).present []
        [.tuple [], encode J.carrier witness known, .sequence ((rowsOf witnessTree).map fun row =>
          .sequence (row.map (encode J.carrier (HashTree.digestType 1))).toArray).toArray,
          .nat 2] =
      pure (.sequence ((witnessTree.siblings 2).reverse.map
        (encode J.carrier (HashTree.digestType 1))).toArray) :=
  HashTree.treePresent_law J vectorUse 0 1 [] Run.kind sizes [] (HashTree.digestType 1) shaped
    holding counted scope rfl (encode J.carrier witness known) witnessTree 2 (by decide +kernel)

end Tree

/-! ## At the payload's hash in the clear -/

namespace FlatCase

/-- **The flat check at the fixed functions is the decision of the payload's two facts**: at the
root `root`, the position `p`, the answer 4 and the payload `payload`, the check's meaning under the
fixed functions is the decision of `4 = 4`. -/
theorem check_payload :
    simulateQ (fixedAll model fixed)
        (meaning model spec.check []
          [.tuple [], encode model.carrier (HashTree.digestType 1) root,
            encode model.carrier _ p.val, encode model.carrier _ (answer 4),
            encode model.carrier _ payload]) =
      some (.bool (decide ((4 : Nat) = 4))) :=
  QuodLibrary.Flat.flatCheck_law model vectorUse 0 1 [] [] Run.kind declared fixed
    (HashTree.digestType 1) rfl answers hashes holds [] root p (answer 4) payload ((4 : Nat) = 4)
    (means 4)

end FlatCase

/-! ## The handlers' and the processes' laws at the tree, elaborated -/

namespace Tree

/-- The prover's saved tree at the served label, from the stage's witness at the world `worldAt`. -/
noncomputable def saved : prover.Saved served :=
  prover.save worldAt served ((), ⟨known, by decide +kernel⟩)

/-- The transcript of the stage: the handle of the kind and the position 2. -/
def transcript : Val J.carrier := .tuple [.handle Tag [] [] 0, .nat 2]

/-- The wire of the stage's start: the commitment heard, then the coin drawn at 2. -/
def beginStage : Wire := [.heard [135,1], .coin draw (show Fin 3 from 2)]

/-- The wire of the stage's end: the opening heard twice. -/
def endStage : Wire := [.heard [4,1,35], .heard [4,1,35]]

#guard_msgs (drop info) in
#check checked_decision J 0 g Premises.Tree.exact said test (withLine fixed) (valid worldAt)
  tested [Tag] (ask transcript) (decision_only _ _) [⟨served,saved.1⟩] endStage stated

#guard_msgs (drop info) in
#check checked_hearer J 0 g test (withLine fixed) canonical said [Tag] hear (hears _)
  [] [⟨served,saved.1⟩] beginStage transcript

#guard_msgs (drop info) in
#check checked_stage J provider worldAt 0 Premises.Tree.exact test (withLine fixed) (valid worldAt)
  tested (separate worldAt) canonical said (hearerAt 3) (decisionAt 3 2) [] claim () [Tag]
  (hears _) (decision_only _) wire stated

#guard_msgs (drop info) in
#check verifierDef_process J install (jointAt 3) holds Run.uses test serves declared
  setups shares Run.root 0 (hearerAt 3) (decisionAt 3 2) [] verifierFamilies claim typed
  hears decision_only (toVerify proofBytes) reader (carried ())

#guard_msgs (drop info) in
#check committing_speaker J prover keptAs 0 said programs fixed worldAt commits (choose 2)
  [Tag] [] local_ say view_only [] []

#guard_msgs (drop info) in
#check committing_decision J provider prover keptAs 0 Premises.Tree.exact said programs
  fixed worldAt reads commits (choose 2) [Tag] (ask transcript) (decision_only _ _)
  [⟨served,saved⟩] [] stated endStage

#guard_msgs (drop info) in
#check committing_stage J provider prover keptAs 0 Premises.Tree.exact said programs
  fixed worldAt reads commits (choose 2) (hearerAt 3) (decisionAt 3 2) [] claim () say [Tag]
  [] local_ view_only (decision_only _) stated recorded wire runs

#guard_msgs (drop info) in
#check senderDef_process J install (jointAt 3) holds Run.uses programs
  serves declared setups commitShares Run.root 0 (speakerAt 3) (decisionAt 3 2) [] []
  senderFamilies claim witness typedSender five [] local_ speaks triple decision_only toProve
  reader (carried ())

#guard_msgs (drop info) in
#check entry_le drawing services serviceApart serviceInstalled (Finite.verify Finite.tree)
  Finite.relation [] claim .bytes witness provider taggedWire written ok Premises.read
  Finite.related Finite.tree_reads

/-- **The line's hash at the tree's table is the line's random oracle**: at the table of the tree,
from empty caches, the run of the line's hash of the bytes `[1, 2, 3]` is the line's random oracle
at those bytes, with the cache of the tree's hash left empty. -/
theorem line_answered :
    (Execution.run services.model.services
        ((fun reply => cast (QuodLibrary.Transport.seed_values J.carrier 1 1 [] []).symm reply) <$>
          perform (QuodLibrary.Transport.hashAt J install.admitted [1, 2, 3]))).run
        (services.state ∅ ∅) =
      (fun answer => (Except.ok answer.1, services.state answer.2 ∅)) <$>
        ((ByteArray →ₒ QuodLibrary.Transport.Seed 1 1).randomOracle
          ⟨[1, 2, 3].toArray⟩).run ∅ :=
  QuodLibrary.Transport.ServiceTable.line_answer services serviceInstalled install.admitted
    [1, 2, 3] rfl rfl ∅ ∅

/-- **The entry at the tree**: at the table of the tree, the verifier `verify` at the tree's use,
the relation of the finite stage and the tree's provider over the tagged wire, a player of the game
of soundness within a budget gives one of the game over wire messages within the budget counted,
with an advantage no larger. -/
theorem entered :
    (∀ budget player,
      (services.model.sound (Finite.verify Finite.tree) Finite.relation [] claim .bytes
        witness).within budget player →
      (provider.overWire drawing services.prim.randomOracle ∅
        (HashService.classes services.hashes) ok taggedWire written).within
          (services.counts budget) (services.toPlayer Premises.read player)) ∧
    ∀ budget player,
      (services.model.sound (Finite.verify Finite.tree) Finite.relation [] claim .bytes
        witness).within budget player →
      (services.model.sound (Finite.verify Finite.tree) Finite.relation [] claim .bytes
        witness).advantage player ≤
      (provider.overWire drawing services.prim.randomOracle ∅
        (HashService.classes services.hashes) ok taggedWire written).advantage
          (services.toPlayer Premises.read player) :=
  entry_le drawing services serviceApart serviceInstalled (Finite.verify Finite.tree)
    Finite.relation [] claim .bytes witness provider taggedWire written ok Premises.read
    Finite.related Finite.tree_reads

/-- **The entry at the tree as a route**: at the table of the tree, from the game of soundness of
the verifier `verify` at the tree's use to the game over wire messages of the tree's provider, with
no added loss. -/
noncomputable def entryRoute :
    Route (services.model.sound (Finite.verify Finite.tree) Finite.relation [] claim .bytes witness)
      [provider.overWire drawing services.prim.randomOracle ∅ (HashService.classes services.hashes)
        ok taggedWire written] :=
  services.entry drawing serviceApart serviceInstalled (Finite.verify Finite.tree)
    Finite.relation [] claim .bytes witness provider taggedWire written ok Premises.read
    Finite.related Finite.tree_reads

end Tree

/-! ## The handlers' and the processes' laws at the payload in the clear, elaborated -/

namespace Clear

open Premises.Tree (holds)

/-- The prover's saved tree at the served label, from the stage's witness at the world `answers`. -/
noncomputable def saved : prover.Saved served :=
  prover.save answers served ((), ⟨known, by decide +kernel⟩)

/-- The transcript of the stage: the handle of the kind and the position 0. -/
def transcript : Val J.carrier := .tuple [.handle Tag [] [] 0, .nat 0]

/-- The wire of the stage's start: the commitment heard, then the coin drawn at 0. -/
def beginStage : Wire := [.heard [5,9,4], .coin draw (show Fin 3 from 0)]

/-- The wire of the stage's end: the opening heard twice. -/
def endStage : Wire := [.heard [5], .heard [5]]

#guard_msgs (drop info) in
#check checked_decision J 0 g Premises.Clear.exact said test (withLine fixed) valid
  tested [Tag] (ask transcript) (decision_only _ _) [⟨served,saved.1⟩] endStage stated

#guard_msgs (drop info) in
#check checked_hearer J 0 g test (withLine fixed) canonical said [Tag] hear (hears _)
  [] [⟨served,saved.1⟩] beginStage transcript

#guard_msgs (drop info) in
#check checked_stage J provider answers 0 Premises.Clear.exact test (withLine fixed) valid
  tested separate canonical said (hearerAt 3) (decisionAt 3 2) [] claim () [Tag]
  (hears _) (decision_only _) wire stated

#guard_msgs (drop info) in
#check verifierDef_process J install (jointAt 3) holds Run.clear test serves declared
  setups shares Run.root 0 (hearerAt 3) (decisionAt 3 2) [] verifierFamilies claim typed
  hears decision_only (toVerify proofBytes) reader (carried ())

#guard_msgs (drop info) in
#check committing_speaker J prover keptAs 0 said clearPrograms fixed answers commits (choose 0)
  [Tag] [] local_ say view_only [] []

#guard_msgs (drop info) in
#check committing_decision J provider prover keptAs 0 Premises.Clear.exact said clearPrograms
  fixed answers reads commits (choose 0) [Tag] (ask transcript) (decision_only _ _)
  [⟨served,saved⟩] [] stated endStage

#guard_msgs (drop info) in
#check committing_stage J provider prover keptAs 0 Premises.Clear.exact said clearPrograms
  fixed answers reads commits (choose 0) (hearerAt 3) (decisionAt 3 2) [] claim () say [Tag]
  [] local_ view_only (decision_only _) stated recorded wire runs

#guard_msgs (drop info) in
#check senderDef_process J install (jointAt 3) holds Run.clear clearPrograms
  serves declared setups commitShares Run.root 0 (speakerAt 3) (decisionAt 3 2) [] []
  senderFamilies claim witness typedSender five [] local_ speaks triple decision_only toProve
  reader (carried ())

#guard_msgs (drop info) in
#check entry_le drawing services serviceApart serviceInstalled (Finite.verify Finite.clear)
  Finite.relation [] claim .bytes witness provider taggedWire written ok Premises.read
  Finite.related Finite.clear_reads

end Clear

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
