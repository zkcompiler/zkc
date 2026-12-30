module

public import QuodLibrary.Provers
import DemonstrandumTests.Support.Sources
import QuodLibraryTests.Commitment.Datum
import QuodLibraryTests.Transport.Programs

/-!
# What a prover runs beside a catalogue, one part at a time

What a prover runs of the transport and of the tree is what is asked of it
(`QuodLibrary.Transport.lawful_proves`, `QuodLibrary.HashTree.lawful_run`). Here one differs from it
in one thing, and the part that speaks of this thing is false of it:

- `commits`: the programs of the tree stand beside the record of a unit that declares nothing, and
  the commit asks the hashes of the tree;
- `alone`: a transport gives the program that speaks as the prover, which says a message to a
  verifier;
- `asks`: it stands beside the record of a unit that declares nothing, and its provers ask the hash
  of a line.

**A prover that a deployment makes** speaks to nobody (`Catalogue.alone_of_prover`): of a program
that says a message and draws a sample it asks the hash of the line and the sample, and nothing
else.

**What a prover has of a commitment** is the use that a verifier has, with the two programs that the
list gives (`Catalogue.uses_of_committingUses`), and these are a function of the use, as what is
proved of a prover takes them (`Catalogue.runs_of_committingUses`). Where the list has not the unit,
and where the programs that it gives are of a digest of another width (`narrow`), the deployment
gives a verifier its use and a prover none.

**The list and the catalogue agree at the same uses**: about who makes provers and verifiers
(`proves_iff`), and about the commitments to a kind (`commits_iff`). With no list, and with one that
has a second version of the transport alone (`second`), the catalogue makes verifiers where nothing
makes provers; with no list, and with the transport alone, it gives a verifier the code of a
commitment where a prover has nothing to run. At a second version of a unit it is the other way
round.
-/

namespace QuodLibraryTests.Provers

open Quod.Datum Demonstrandum QuodLibrary
open QuodLibraryTests.Commitment.Datum (maskKind)

/-- What a prover runs of a second version of the transport, as of the first. -/
@[expose] public def second : ProvingUnit where
  record := { Transport.record with name := ⟨Transport.record.name.key, 2⟩ }
  runs := Transport.provingAt
  lawful use capacity placed runs :=
    have lawful := Transport.proving.lawful use capacity placed runs
    ⟨lawful.commits, lawful.alone, lawful.asks⟩

/-- A use of the transport with slots of a number of bytes. -/
def use (width : Nat) : UnitUse :=
  ⟨key% "line", Transport.record.name, [width], [.named key% "shake128"]⟩

/-- A program that takes a claim and a witness, draws a sample and says the witness. -/
def speaking : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .bool], Core.unit, [Core.sample.key, Core.send.key]⟩
  body := .mk [
    .op .bool Core.sample.key ⟨[], [.bool]⟩ [],
    .op Core.unit Core.send.key ⟨[], [.bool]⟩ [1]] 0

/-- The program, the decision beside it and the signature of the stage that they are of. -/
def speaker : Resolved := .mk speaking 0 [] [] [] []
def decision : Resolved := .mk Transport.Programs.decision 0 [] [] [] []
def signature : DescriptionSignature := DemonstrandumTests.Sources.rounds.signature

/-! ## What is asked of what a prover runs -/

/-- What a prover runs of the transport, at slots of one byte and blocks of one coin. -/
def line : PlacedProver := { proves := some (Transport.proves 1 1) }

example : line.Lawful Transport.record (use 1) 1 := Transport.lawful_proves rfl one_ne_zero

/-- A use of the tree as the commitment to the masks, with digests of 32 bytes. -/
def tree : CommitmentUse := ⟨maskKind, HashTree.record.name, [32], [.named key% "sha2-256"]⟩

/-- What a prover runs of the tree at that use. -/
def committing : PlacedProver := HashTree.run 32 maskKind.key

example : committing.Lawful HashTree.record tree.use 1 :=
  HashTree.lawful_run (width := 32) (use := tree.use) rfl (by decide)

example : ¬ committing.Lawful Clear.record ⟨maskKind.key, Clear.record.name, [], []⟩ 1 :=
  fun lawful => by
    have asks : (committing.commits 0 [] [] maskKind).map (·.commit.signature.interface.keys) =
      some [(HashTree.leafHash maskKind.key 32).key, (HashTree.nodeHash maskKind.key 32).key] := by
      decide +kernel
    obtain ⟨code, gives, keys⟩ := Option.map_eq_some_iff.mp asks
    obtain ⟨_, declares, own⟩ := lawful.commits 0 [] [] maskKind code gives _
      (List.mem_append_left _ (keys ▸ List.mem_cons_self))
    cases declares
    cases own

/-- The transport, where it gives the program that speaks as the prover. -/
def bare : PlacedProver where
  proves := some { Transport.proves 1 1 with prover := fun _ _ _ _ _ _ speaker => some speaker }

example : ¬ bare.Lawful Transport.record (use 1) 1 := fun lawful =>
  absurd (lawful.alone _ rfl .none [] [] 0 signature decision speaker _ rfl Core.send.key
    (by decide +kernel)) (by decide +kernel)

example : ¬ line.Lawful Clear.record ⟨key% "line", Clear.record.name, [], []⟩ 1 :=
  fun lawful => by
    rcases lawful.asks _ rfl .none [] [] 0 signature decision speaker _ rfl (Transport.hash 1 1).key
      (by decide +kernel) with ⟨_, declares, own⟩ | ⟨_, none, _⟩ | spoken
    · cases declares
      cases own
    · cases none
    · exact absurd spoken (by decide +kernel)

/-! ## A prover that a deployment makes -/

/-- A deployment over a line and nothing beside, with slots of one byte. -/
def choices : DeploymentChoices := ⟨0, .line [7] (use 1), [], []⟩

/-- What a list of what makes provers gives there of the program that speaks, at blocks of one
coin. -/
def proverBeside (provers : Provers) : Option Resolved :=
  catalogue.prover provers choices 1 signature decision speaker

example : (proverBeside provers).map (·.signature.interface.keys) =
    some [(Transport.hash 1 1).key, Core.sample.key] := by decide +kernel

example {made : Resolved} (makes : proverBeside provers = some made) :
    ∀ key ∈ made.signature.interface.keys, Core.isInteraction key = false :=
  Catalogue.alone_of_prover makes

/-! ## What a prover has of a commitment -/

/-- The deployment with the tree as the commitment to the masks. -/
def masked : DeploymentChoices := { choices with commitments := [tree] }

/-- What the units of that deployment declare together. -/
def whole : Vocabulary :=
  ((masked.all.mapM (catalogue.place 1)).map (PlacedUnit.vocabulary masked.kinds)).getD .none

/-- What a prover has there of the commitment, beside a list. -/
def committed (provers : Provers) : Option (List CommittingUse) :=
  catalogue.committingUses provers whole masked 1

/-- What a prover runs of the tree, where it makes digests of 16 bytes whatever the use says. -/
def narrow : ProvingUnit where
  record := HashTree.record
  runs use capacity :=
    (HashTree.provingAt use capacity).map fun _ => HashTree.run 16 use.key
  lawful use capacity placed runs := by
    obtain ⟨_, takes, rfl⟩ := Option.map_eq_some_iff.mp runs
    obtain ⟨width, given, positive, -⟩ := HashTree.run_of_provingAt takes
    exact {
      commits := by
        intro _ _ _ _ _ gives key asked
        refine ⟨HashTree.declarations use.key width, ?_, ?_⟩
        · simp only [HashTree.record, given, Arguments.width?_of_ne_zero positive,
            Option.map_some]
        · rcases HashTree.asks_of_run gives key asked with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self }

-- The list gives a prover the use. The control: one without the tree, and one whose programs make a
-- digest of 16 bytes, which do not serve beside the code of 32.
example : [provers, [Transport.proving], [Transport.proving, narrow]].map
    (fun provers => (committed provers).isSome) = [true, false, false] := by decide +kernel

/-- It is the use that a verifier has. -/
example {uses : List CommittingUse} (found : committed provers = some uses) :
    catalogue.uses whole masked 1 = some (checkedUses uses) :=
  Catalogue.uses_of_committingUses found

/-- What it runs is a function of that use, and serves the kind beside the code. -/
example {uses : List CommittingUse} (found : committed provers = some uses) :
    ∃ checked runs, catalogue.uses whole masked 1 = some checked ∧
      uses = committingUses runs checked ∧
        ∀ use ∈ checked, (runs use).serves use.code whole use.kind = true :=
  Catalogue.runs_of_committingUses (by decide +kernel) found

/-! ## The list beside the catalogue -/

-- With no list, and with one that has another version of the transport, no prover is made.
example : [provers, [], [second], [second, Transport.proving]].map (fun provers =>
    (proverBeside provers).isSome) = [true, false, false, true] := by decide +kernel

/-- Whether a list makes provers at a use where the library's catalogue makes verifiers, and not
where it makes none. -/
def agrees (provers : Provers) (use : UnitUse) : Bool :=
  ((provers.place 1 use).bind (·.proves)).isSome ==
    ((catalogue.place 1 use).bind (·.wraps)).isSome

example (use : UnitUse) : agrees provers use = true := beq_iff_eq.mpr (proves_iff use 1)

example : [[], [second]].map (agrees · (use 1)) = [false, false] := by decide +kernel

/-- A use of the second version of the transport. -/
def later : UnitUse := { use 1 with unit := second.record.name }

-- There the list of that version makes provers, and the catalogue no verifier.
example : ((Provers.place [second] 1 later).bind (·.proves)).isSome = true ∧
    agrees [second] later = false := by decide +kernel

/-- Whether a list gives a prover what it runs of a commitment to the masks at a use. -/
def runsAt (provers : Provers) (use : UnitUse) : Bool :=
  ((provers.place 1 use).bind (·.commits 0 [] [] maskKind)).isSome

/-- Whether it does so where the library's catalogue gives a verifier the code of one, and not where
it gives none. -/
def commitsAlike (provers : Provers) (use : UnitUse) : Bool :=
  runsAt provers use == ((catalogue.place 1 use).bind (·.commits 0 [] [] maskKind)).isSome

example (use : UnitUse) : commitsAlike provers use = true :=
  beq_iff_eq.mpr (commits_iff use 1 0 [] [] maskKind)

example : [[], [Transport.proving]].map (commitsAlike · tree.use) = [false, false] := by
  decide +kernel

/-- What a prover runs of a second version of the flat hash, as of the first. -/
def secondFlat : ProvingUnit where
  record := { Flat.record with name := ⟨Flat.record.name.key, 2⟩ }
  runs := Flat.provingAt
  lawful use capacity placed runs :=
    have lawful := Flat.proving.lawful use capacity placed runs
    ⟨lawful.commits, lawful.alone, lawful.asks⟩

/-- A use of the second version of the flat hash. -/
def laterFlat : UnitUse := { tree.use with unit := secondFlat.record.name }

-- There the list of that version gives a prover what it runs, and the catalogue a verifier no code.
example : runsAt [secondFlat] laterFlat = true ∧ commitsAlike [secondFlat] laterFlat = false := by
  decide +kernel

-- Both take the use at one byte and at two, and neither at none.
example : [1, 2, 0].map (fun width => ((provers.place 1 (use width)).bind (·.proves)).isSome) =
    [true, true, false] := by decide +kernel
-- Both have each of the three commitments, and neither the tree of digests of no bytes nor the
-- transport as a commitment.
example : [tree.use, { tree.use with unit := Flat.record.name },
    { tree.use with unit := Clear.record.name, arguments := [] },
    { tree.use with arguments := [0] }, use 1].map (runsAt provers) =
      [true, true, true, false, false] := by decide +kernel

/-- The second version is no unit of the catalogue. -/
example : ¬ Provers.Beside [second] catalogue := fun beside =>
  absurd (congrArg Option.isSome (beside second List.mem_cons_self)) (by decide +kernel)

end QuodLibraryTests.Provers
