module

public import QuodSchemesTests.Support.SourceStage
public import QuodLibraryTests.Transport.Opening.Stated

/-! Routes of the checked source of the stage at the tables of the tree and of the payload in the
clear. At the relation `same` of equal values and the relation `unit` that holds everywhere,
`author` exports the ideal interaction of `interaction` with the claim itself as the witness, the
ideal interaction closes at `unit` (`closes`), and its hearing has at most one block
(`idealBlocks`); the valid claims are those with a witness by `same` (`good`), the line `line`
writes a value and the chunks as themselves, and the kinds at every claim are `kindAt` at the empty
tuple (`kinds`).

In `TreeRoute` and in `ClearRoute`, the hearing of chunks (`wire`) reads the compiled hearing
(`format`, `body`) by position (`reading`). The game over `line` (`start`) has a route to the ideal
game and the provider's game (`transfer`), and the ideal game a route with no target from `author`
(`evidence`); the description deployed gives a route from `start` with no target (`closed`), which
is the deployment of the two at the provider's certificate (`same_route`), while `transfer` alone
has targets (`different_targets`). At a goal of soundness with no reductions and no construction,
and a generated verifier, an entry to `start` within the goal's error with `closed` substituted
states the goal (`fits_goal`). -/

@[expose] public section

/-! ## The exported vector description at the service table of each commitment -/

namespace QuodSchemesTests.SourceStage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.Commitment.Premises QuodLibraryTests.Commitment.Premises.SourceStage
open Demonstrandum.Source
open scoped Classical

/-- Two values are equal. -/
def same (x y : V) : Prop := x = y
/-- The relation that holds at every value and the empty tuple. -/
def unit (_ : V) (_ : Unit) : Prop := True
/-- A value with a witness by `same`. -/
abbrev good (s : V) := ∃ y, same s y

/-- The line of a value and the chunks heard, written as themselves. -/
def line : Line V (List UInt8) (V × Chunks) := ⟨id, some, fun _ => rfl, by simp⟩

/-- The kinds at every claim: `kindAt` at the empty tuple. -/
abbrev kinds (_ : V) := kindAt ()

section Ideal

variable {ι : Type} {prim : OracleSpec.{0, 0} ι}
  {g : Grounds}
  (P : Rules prim (ComOf J g) (SentOf J g) (QueryPosition J) (AnswerOf J) (EvidenceOf J g))

/-- The export of the ideal interaction of `interaction` at payloads with no salt and the read of
`P`, at the relations `same` and `unit`, with the claim itself as the witness extracted. -/
def author : Export (interaction.ideal Unsalted P.read) same unit :=
  Export.ofAccepts (fun s _ _ => s) (fun _ _ _ _ _ _ _ _ => rfl)

/-- The ideal interaction of `interaction` at payloads with no salt and the read of `P` closes at
`unit`. -/
theorem closes : Closes (interaction.ideal Unsalted P.read) unit :=
  fun _ _ _ _ _ _ => ⟨(),trivial⟩

/-- At every claim, the hearing of the ideal interaction of `interaction` at the commitments of `g`
and the read of `P` has at most one block. -/
theorem idealBlocks (s : V) :
    ((interaction.ideal (ComOf J g) P.read).hearing s).blocksAtMost 1 :=
  (blocks_positioned (interaction.hearing s)
    ([] : Handles OracleLabel (Salted (ComOf J g) (SentOf J g)))).1 (blocks s)

end Ideal

namespace TreeRoute

open QuodLibraryTests.Commitment.Premises.Tree

/-- The format of an occurrence of the tree at the profile 0, by `Premises.Tree.exact`. -/
noncomputable abbrev format :=
  occurrenceFormat J 0 g QuodLibraryTests.Commitment.Premises.Tree.exact
/-- The hearing of the compiled interaction of `interaction` at `provider` and `format`. -/
noncomputable abbrev body := (provider.compile format interaction).hearing
/-- The hearing of chunks at a claim: `body` heard through the reader of a place at the kinds
`kinds`, from no chunk. -/
noncomputable def wire (s : V) := Hearing.through (stageReader J 0 g (kinds s)) [] (body s)
/-- `wire` reads `body` by position, one to one. -/
noncomputable def reading : PositionalReading wire body :=
  positional J 0 g canonical kinds body

/-- The game over the line `line`: the non-interactive game of `provider` at the hearing `wire`, the
drawing of the line's slots, the world `world`, the empty start, the classes `classes` and the
validity `good`. -/
noncomputable abbrev start :=
  provider.overWire drawing world ∅ classes good wire line

/-- The ideal game of `interaction` at the commitments of the tree, the read of `provider`, the
drawing of the line's slots and the validity `good`. -/
noncomputable abbrev ideal := interaction.idealGame Com provider.read drawing good

/-- The route from `start` to `ideal` and the provider's game `game`, at the extraction `extract`,
the tariff `tariff`, one value heard, the count 2 and the work 6. -/
noncomputable def transfer : Route start [ideal, game] :=
  provider.transfer format interaction drawing world ∅ classes good extract tariff
    1 2 6 wire line reading extracts heard (SourceStage.bounded tariff)

/-- The route from `ideal` with no target, from `author` and `closes` at one block on a path. -/
noncomputable def evidence : Route ideal [] :=
  authorRoute (description := source) (hears := reader) (sizes := []) provider drawing
    (author provider) (closes provider) 1 (idealBlocks provider) 0 (fun _ _ => le_rfl)

/-- **The route from `start` with no target at the tree**: the description `source` deployed at
`provider`, by `author`, `closes`, the premises of `transfer` and the provider's `certificate`. -/
noncomputable def closed : Route start [] :=
  deployDescription (description := source) (hears := reader) (sizes := []) provider drawing
    (author provider) (closes provider) 1 (idealBlocks provider) 0 (fun _ _ => le_rfl)
    format world ∅ classes extract tariff 1 2 6 wire line reading extracts
    heard (SourceStage.bounded tariff) certificate

/-- `closed` is the deployment of `transfer` and `evidence` at `certificate`. -/
theorem same_route : closed = deploy transfer evidence certificate := rfl

/-- The targets of `transfer` are not empty. -/
theorem different_targets : [ideal, game] ≠ ([] : List Game) := by simp

/-- **The goal from `closed`**: at a goal of soundness with no reductions and no construction, and
at a generated verifier `verify`, an entry route from the game of soundness to `start` whose error
with `closed` substituted is at every budget at most the goal's states the goal. -/
theorem fits_goal {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify : Resolved} {c p w : GroundTy}
    (programs : scheme.GeneratedVerifier v deployments verify ⟨c,p,w⟩)
    (entry : Route (model.sound verify scheme.relation scheme.naturals c p w) [start])
    (stated : ∀ budget, ∃ value,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some value ∧
        (entry.substitute closed).error budget [] ≤ value) :
    GoalStatement deployments model scheme position :=
  goal_of_closed model scheme position property alone unconstructed programs entry closed stated

end TreeRoute

namespace ClearRoute

open QuodLibraryTests.Commitment.Premises.Clear

/-- The format of an occurrence of the payload in the clear at the profile 0, by
`Premises.Clear.exact`. -/
noncomputable abbrev format :=
  occurrenceFormat J 0 g QuodLibraryTests.Commitment.Premises.Clear.exact
/-- The hearing of the compiled interaction of `interaction` at `provider` and `format`. -/
noncomputable abbrev body := (provider.compile format interaction).hearing
/-- The hearing of chunks at a claim: `body` heard through the reader of a place at the kinds
`kinds`, from no chunk. -/
noncomputable def wire (s : V) := Hearing.through (stageReader J 0 g (kinds s)) [] (body s)
/-- `wire` reads `body` by position, one to one. -/
noncomputable def reading : PositionalReading wire body :=
  positional J 0 g canonical kinds body

/-- The game over the line `line`: the non-interactive game of `provider` at the hearing `wire`, the
drawing of the line's slots, the world `world`, the empty start, the classes `classes` and the
validity `good`. -/
noncomputable abbrev start :=
  provider.overWire drawing world ∅ classes good wire line

/-- The ideal game of `interaction` at the commitments of the payload in the clear, the read of
`provider`, the drawing of the line's slots and the validity `good`. -/
noncomputable abbrev ideal := interaction.idealGame Com provider.read drawing good

/-- The route from `start` to `ideal` and the provider's game `game`, at the extraction of `toSent`
at each label, the tariff `tariff`, one value heard, the count 2 and the work 2. -/
noncomputable def transfer : Route start [ideal, game] :=
  provider.transfer format interaction drawing world ∅ classes good (fun l c _ => toSent l c) tariff
    1 2 2 wire line reading extracts heard (SourceStage.bounded tariff)

/-- The route from `ideal` with no target, from `author` and `closes` at one block on a path. -/
noncomputable def evidence : Route ideal [] :=
  authorRoute (description := source) (hears := reader) (sizes := []) provider drawing
    (author provider) (closes provider) 1 (idealBlocks provider) 0 (fun _ _ => le_rfl)

/-- **The route from `start` with no target at the payload in the clear**: the description `source`
deployed at `provider`, by `author`, `closes`, the premises of `transfer` and the provider's
`certificate`. -/
noncomputable def closed : Route start [] :=
  deployDescription (description := source) (hears := reader) (sizes := []) provider drawing
    (author provider) (closes provider) 1 (idealBlocks provider) 0 (fun _ _ => le_rfl)
    format world ∅ classes (fun l c _ => toSent l c) tariff 1 2 2 wire line reading extracts
    heard (SourceStage.bounded tariff) certificate

/-- `closed` is the deployment of `transfer` and `evidence` at `certificate`. -/
theorem same_route : closed = deploy transfer evidence certificate := rfl

/-- The targets of `transfer` are not empty. -/
theorem different_targets : [ideal, game] ≠ ([] : List Game) := by simp

/-- **The goal from `closed`**: at a goal of soundness with no reductions and no construction, and
at a generated verifier `verify`, an entry route from the game of soundness to `start` whose error
with `closed` substituted is at every budget at most the goal's states the goal. -/
theorem fits_goal {v : Vocabulary} {deployments : Deployments} (model : Model v)
    (scheme : CheckedScheme) (position : Fin scheme.goals.length)
    (property : scheme.goals[position].property = Property.soundness)
    (alone : scheme.goals[position].reductions = [])
    (unconstructed : scheme.goals[position].construction = none)
    {verify : Resolved} {c p w : GroundTy}
    (programs : scheme.GeneratedVerifier v deployments verify ⟨c,p,w⟩)
    (entry : Route (model.sound verify scheme.relation scheme.naturals c p w) [start])
    (stated : ∀ budget, ∃ value,
      errorAt scheme.naturals budget [] scheme.goals[position].error = some value ∧
        (entry.substitute closed).error budget [] ≤ value) :
    GoalStatement deployments model scheme position :=
  goal_of_closed model scheme position property alone unconstructed programs entry closed stated

end ClearRoute

end QuodSchemesTests.SourceStage

end
