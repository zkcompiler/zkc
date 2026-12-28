module

public import QuodSchemes.OpenedEntry.Speaker
public import QuodSchemes.OpenedEntry.Stage
public import QuodLibrary.Transport.Opening.Accepts
public import Demonstrandum.Bridge.Opening.Complete
import QuodSchemes.OpenedEntry.Instance

/-!
# An entry opened: completeness over the line

The scheme's goal of completeness follows from `QuodLibrary.Transport.accepts_of_inHand`, by which
the verifier in hand accepts what the sender in hand writes, at the table of the assembly's two
services (`QuodSchemes.OpenedEntry.table`), and from
`Demonstrandum.Opening.ServiceTable.complete_of_accepts`. The scheme's two programs there are those
in hand (`QuodSchemes.OpenedEntry.programs`). The premises are had at the scheme:

- **The prover of the kind.** At every table the programs of the use are the theory's prover of the
  tree (`commits`), whose openings the rules of the commitment accept
  (`QuodSchemes.OpenedEntry.Tree.opens`). They declare no sample (`unsampled`).
- **The check of the kind.** At every table the test of an occurrence decides what the rules check
  (`QuodSchemes.OpenedEntry.Stage.decides`), as for soundness.
- **The speaking group.** At a related claim and witness its program at names ends the hearing at a
  transcript that the ideal decision accepts
  (`QuodSchemes.OpenedEntry.Speaker.speaker_ends`). The relation is used here and nowhere
  else. The program performs the kind's send and the coin and nothing else (`speaks`), and it is
  checked code of a type of three values (`triple`).
- **The slots.** The hearing draws one block of two positions below four and a natural below the
  size, and a slot of 32 bytes gives each of them (`permits`).
- **The sender in hand** is checked code, and it performs the hash of the line and the hashes of the
  tree and nothing else (`prover_checked`, `prover_interface`).

So from every two caches every outcome of the honest run is an acceptance (`accepts`), and the goal
holds with the error zero at the scheme's deployment (`completeHolds`), and with it its statement at
the scheme's assembly (`complete_holds`), by `QuodLibrary.Transport.accepts_of_inHand`.
-/

namespace QuodSchemes.OpenedEntry.Prover

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp
open QuodLibrary.Commitment
open QuodLibrary.Transport (lineRoot Seed accepts_of_inHand)
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Relation
open QuodSchemes.OpenedEntry.Tree QuodSchemes.OpenedEntry.Stage
open QuodSchemes.OpenedEntry.Speaker

/- The two programs in hand are opened where they are read; the elaborator does not compute them. -/
attribute [local irreducible] verifierCode proverCode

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
  (ResolvedDescription.roleProgram_only L stagePrograms.spoke [0, 1] [stated, known]).mono
    (by rw [speaker_signature]; decide +kernel)

/-- **The speaking group's program gives a tuple of three values**: it is checked code of such a
type. -/
theorem triple (stated : El L.carrier .bool) (known : El L.carrier witnessType) :
    Safe L (fun _ => True) (fun value => ∃ items, value = Val.tuple items ∧ items.length = 3)
      (meaning L speaker [0, 1]
        [encode L.carrier .bool stated, encode L.carrier witnessType known]) := by
  have typed : ReadsAll L (groundAll [0, 1] [] [] speaker.signature.parameters)
      [encode L.carrier .bool stated, encode L.carrier witnessType known] := by
    rw [speaker_signature]
    exact (congrArg Option.isSome (decodeAll_encodeAll L.carrier [.bool, witnessType]
      (stated, known, ()))).trans rfl
  refine safe_mono L (meaning_safe L false speaker (by decide +kernel) [0, 1] _
    (by rw [speaker_signature]; rfl) typed) (fun _ _ => trivial) fun value reads => ?_
  rw [speaker_signature] at reads
  obtain ⟨items, rfl, all⟩ := (reads_tuple L).mp reads
  exact ⟨items, rfl, ReadsAll.length_eq L all⟩

/-! ## The coins and the commitment -/

/-- **A slot of 32 bytes gives each coin of the hearing**, and a block of the hearing draws
three. -/
theorem permits (stated : El L.carrier .bool) :
    ((namesOf L 0 hearer decision [] .bool).hearing stated).permits
      (fun type => slotSupports L slot type = true) 3 := by
  rw [hearing_same]
  intro message
  dsimp only
  split
  · trivial
  · exact ⟨by decide +kernel, fun _ => ⟨by decide +kernel, fun _ => ⟨by decide +kernel,
      fun _ => trivial⟩⟩⟩

/-- The programs of the use declare no sample. -/
theorem unsampled : Core.sample.key ∉ proversAsk (committingUses runs uses) := by decide +kernel

/-- **At every table the programs of the use are the theory's prover of the tree.** -/
theorem commits (answers : Answers) :
    Commits L grounds (programsOf L setups runs) Tree.prover Tree.keptAs (table.fixedAt answers)
      (side answers) :=
  Tree.commits setups (side answers) (agrees answers) (table.fixedAt_quiet services_apart answers)

/-! ## Acceptance -/

/-- **The scheme's verifier accepts what the scheme's prover writes**: at every tag and every
related claim and witness, and from every two caches, every outcome of the honest run is an
acceptance. -/
theorem accepts (given : ElAll table.model.interpretation.carrier [.bytes, .bool, witnessType])
    (related : relates table.model.interpretation scheme.relation scheme.naturals
      [encode table.model.interpretation.carrier .bool given.2.1,
        encode table.model.interpretation.carrier witnessType given.2.2.1])
    (lineCache : (ByteArray →ₒ Seed slot 3).QueryCache) (hashCache : table.prim.QueryCache) :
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
  unfold verifierCode at checked covered ⊢
  unfold proverCode at proved provided ⊢
  exact @accepts_of_inHand _ slot 3 table coins assembly_valid services_apart lineInstalled
    vocabulary uses runs Tree.sent Tree.prover Tree.keptAs Tree.opens
    (fun _ _ _ => rfl) 0 Stage.exact Stage.canonical said serves fits
    unsampled setups (lineRoot purpose)
    hearer decision speaker setupsReader [] [0, 1] [.bool, transcript, unit]
    [.bool, vector, transcript, unit, .tuple [unit]] .bool witnessType typed taking rfl [] rfl
    hears asks speaks triple carried paid projected
    decides
    commits
    checked covered proved provided
    given (fun answers choose tape => ⟨.tuple [], @speaker_ends _ coins 0
      (fixedAll table.model.interpretation (table.fixedAt answers)) tape
      (fun path type => choose (Path.mapHeard
        (Heard.mapHandle (Tree.prover.root (side answers))) path) type)
          given.2.1 given.2.2.1 related⟩)
    (permits given.2.1) lineCache hashCache

/-! ## The goal -/

/-- The error of completeness is zero at every budget. -/
theorem errorAt_complete (budget : Budget) :
    errorAt [] budget [] complete.error = some 0 := by
  simp [complete, Entry.goals, errorAt, ratioTerms, NatExpr.eval?]

/-- **The goal of completeness of the opened entry** at the deployment over the line with the tree:
the honest prover's proof of a related claim is always accepted. -/
theorem completeHolds : GoalStatement overLine model scheme ⟨1, by decide⟩ :=
  table.complete_of_accepts assembly_valid scheme ⟨1, by decide⟩ rfl rfl rfl programs
    accepts fun budget => ⟨0, errorAt_complete budget⟩

/-- **The statement of the goal of completeness of the opened entry** at the scheme's
assembly. -/
theorem complete_holds : statement request ⟨1, by decide⟩ :=
  (statement_iff request _).mpr ⟨rfl, coveredComplete, completeHolds⟩

end

end QuodSchemes.OpenedEntry.Prover
