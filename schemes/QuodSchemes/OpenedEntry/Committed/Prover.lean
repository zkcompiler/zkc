module

public import QuodSchemes.OpenedEntry.Committed.Committing
public import QuodSchemes.OpenedEntry.Committed.Speaker
public import QuodSchemes.OpenedEntry.Committed.Stage
public import QuodLibrary.Transport.Opening.Accepts
public import Demonstrandum.Bridge.Opening.Complete

/-!
# An entry opened: completeness over the wrappers of commitments

The scheme's goal of completeness follows from `QuodLibrary.Transport.accepts_of_inHand`, by which
the verifier in hand accepts what the sender in hand writes, at the table of the assembly's two
services (`QuodSchemes.OpenedEntry.Committed.table`), and from
`Demonstrandum.Opening.ServiceTable.complete_of_accepts`. The scheme's two programs there are those
in hand (`QuodSchemes.OpenedEntry.Committed.Generated.programs`). The premises are had at the
scheme:

- **The prover of the kind.** At every table the programs of the use are the theory's prover of the
  tree (`commits`), whose openings the rules of the commitment accept
  (`QuodSchemes.OpenedEntry.Committed.Tree.opens`). They declare no sample (`unsampled`).
- **The check of the kind.** At every table the test of an occurrence decides what the rules check
  (`QuodSchemes.OpenedEntry.Committed.Stage.decides`), as for soundness.
- **The speaking group.** At a related claim and witness its program at names ends the hearing at a
  transcript that the ideal decision accepts
  (`QuodSchemes.OpenedEntry.Committed.Speaker.speaker_ends`). The relation is used here and nowhere
  else. The program performs the kind's send and the coin and nothing else (`speaks`), so it is
  itself at every tape of samples (`speaker_resolved`), and it gives three values (`triple`).
- **The slots.** The hearing draws one block of two positions below four and a natural below the
  size, and a slot of one byte gives each of them (`permits`).
- **The sender in hand** is checked code, and it performs the hash of the line and the hashes of the
  tree and nothing else (`prover_checked`, `prover_interface`).

So from every two caches every outcome of the honest run is an acceptance (`accepts`), and the goal
holds with the error zero at the registry of the assembly's deployments (`completeHolds`), and with
it its statement at the scheme's assembly (`complete_holds`). `docs/holes.md` says what of
`QuodLibrary.Transport.accepts_of_inHand` is open.
-/

namespace QuodSchemes.OpenedEntry.Committed.Prover

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp
open QuodLibrary.Commitment
open QuodLibrary.Transport (lineRoot Seed accepts_of_inHand)
open QuodSchemes.OpenedEntry.Committed.Protocol QuodSchemes.OpenedEntry.Committed.Generated
open QuodSchemes.OpenedEntry.Committed.Relation
open QuodSchemes.OpenedEntry.Committed.Tree QuodSchemes.OpenedEntry.Committed.Stage
open QuodSchemes.OpenedEntry.Committed.Speaker

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer decisionCode speakerCode verifierCode proverCode

@[expose] public section

/-! ## The sender in hand -/

theorem prover_checked : proverCode.checked vocabulary false = true := by decide +kernel

/-- The sender in hand performs the hash of the line and the hashes of the tree and nothing else. -/
theorem prover_interface : proverCode.signature.interface.keys ⊆ table.served := by
  decide +kernel

/-- The types of the claim and of the witness are the first two that the sender in hand is made
at. -/
theorem taking : ([.bool, vector, transcript, unit, .tuple [unit]].map
    (Ty.family [] [] [])).take 2 = [fun _ => .bool, fun _ => witnessType] := rfl

/-- **The speaking group's program performs the kind's send and the coin and nothing else.** -/
theorem speaks (stated known : Val L.carrier) :
    Effects.Only ([Core.send.key, Core.getCoin.key] ++ uses.map (.ofKind ·.kind.key .send) ++ [])
      (meaning L speaker [0, 1] [stated, known]) :=
  (Effects.of_checked L false _ speaker_checked [0, 1] [stated, known]).mono (by decide +kernel)

/-- The speaking group's program asks no sample, so at every tape it is itself. -/
theorem speaker_resolved (stated known : Val L.carrier) (tape : Tape L) :
    resolved L tape (meaning L speaker [0, 1] [stated, known]) =
      meaning L speaker [0, 1] [stated, known] :=
  resolved_of_only (by decide +kernel) (speaks stated known) tape

/-- The speaking group's program gives a tuple of three values. -/
theorem triple (stated : El L.carrier .bool) (known : El L.carrier witnessType) :
    Safe L (fun _ => True) (fun value => ∃ items, value = Val.tuple items ∧ items.length = 3)
      (meaning L speaker [0, 1]
        [encode L.carrier .bool stated, encode L.carrier witnessType known]) := by
  rw [speaker_written]
  refine speaker_meaning (I := L) stated known ▸ ?_
  exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ =>
    ⟨_, rfl, rfl⟩⟩⟩⟩⟩

/-! ## The coins and the commitment -/

/-- **A slot of one byte gives each coin of the hearing**, and a block of the hearing draws
three. -/
theorem permits (stated : El L.carrier .bool) :
    ((namesOf L 0 Generated.hearer decision [] .bool).hearing stated).permits
      (fun type => slotSupports L 1 type = true) 3 := by
  rw [hearing_same]
  intro message
  dsimp only
  split
  · trivial
  · exact ⟨by decide +kernel, fun _ => ⟨by decide +kernel, fun _ => ⟨by decide +kernel,
      fun _ => trivial⟩⟩⟩

/-- The programs of the use declare no sample. -/
theorem unsampled : Core.sample.key ∉ proversAsk uses := by decide +kernel

/-- **At every table the programs of the use are the theory's prover of the tree.** -/
theorem commits (answers : Answers) :
    Commits L grounds (Tree.programs L) (Tree.prover L) (Tree.keptAs L) (table.fixedAt answers)
      (side answers) :=
  Tree.commits L (side answers) (agrees answers) (table.fixedAt_quiet services_apart answers)

/-! ## Acceptance -/

/-- **The scheme's verifier accepts what the scheme's prover writes**: at every tag and every
related claim and witness, and from every two caches, every outcome of the honest run is an
acceptance. -/
theorem accepts (given : ElAll table.model.interpretation.carrier [.bytes, .bool, witnessType])
    (related : relates table.model.interpretation scheme.relation scheme.naturals
      [encode table.model.interpretation.carrier .bool given.2.1,
        encode table.model.interpretation.carrier witnessType given.2.2.1])
    (lineCache : (ByteArray →ₒ Seed 1 3).QueryCache) (hashCache : table.prim.QueryCache) :
    ∀ ended ∈ support ((table.model.honest verifierCode proverCode scheme.naturals .bytes
        [encode table.model.interpretation.carrier .bytes given.1,
          encode table.model.interpretation.carrier .bool given.2.1]
        (encode table.model.interpretation.carrier witnessType given.2.2.1)).run
          (table.state lineCache hashCache)),
      ended.1 = true := by
  have checked := verifier_checked
  have covered := verifier_interface
  have proved := prover_checked
  have provided := List.subset_cons_of_subset Core.sample.key prover_interface
  unfold Generated.verifierCode at checked covered ⊢
  unfold Generated.proverCode at proved provided ⊢
  exact @accepts_of_inHand _ 1 3 table coins assembly_valid services_apart lineInstalled vocabulary
    vocabulary_holds uses (Tree.sent L) (Tree.prover L) (Tree.keptAs L) (Tree.opens L)
    (fun _ _ _ => rfl) 0 Stage.exact Stage.canonical said (Tree.test L) (Tree.programs L) serves
    declared unsampled setups (Tree.shares L setups) (Tree.commitShares L setups) (lineRoot purpose)
    Generated.hearer decision speaker setupsReader [] [0, 1] [.bool, transcript, unit]
    [.bool, vector, transcript, unit, .tuple [unit]] .bool witnessType typed taking rfl [] rfl
    hears asks speaks triple carried paid projected decides commits checked covered proved provided
    given (fun answers choose tape => ⟨.tuple [], (speaker_resolved _ _ tape).symm ▸
      speaker_ends 0 (table.fixedAt answers) (fun path type => choose (Path.mapHeard
        (Heard.mapHandle ((Tree.prover L).root (side answers))) path) type)
          given.2.1 given.2.2.1 related⟩)
    (permits given.2.1) lineCache hashCache

/-! ## The goal -/

/-- The error of completeness is zero at every budget. -/
theorem errorAt_complete (budget : Budget) :
    errorAt [] budget [] complete.error = some 0 := by
  simp [complete, errorAt, ratioTerms, NatExpr.eval?]

/-- **The goal of completeness of the opened entry** at the registry of the assembly's
deployments: the honest prover's proof of a related claim is always accepted. -/
theorem completeHolds : GoalStatement assembly.deployments model scheme ⟨1, by decide⟩ :=
  table.complete_of_accepts assembly_valid scheme ⟨1, by decide⟩ rfl rfl rfl (programs found)
    accepts fun budget => ⟨0, errorAt_complete budget⟩

/-- **The statement of the goal of completeness of the opened entry** at the scheme's
assembly. -/
theorem complete_holds : statement request ⟨1, by decide⟩ :=
  (statement_iff request _).mpr ⟨rfl, coveredComplete, completeHolds⟩

end

end QuodSchemes.OpenedEntry.Committed.Prover
