module

import Demonstrandum.Game
import Demonstrandum.Game.Laws
import Demonstrandum.Probability
import Demonstrandum.Theory.StateRestoration.BadCells
import Demonstrandum.Theory.Route.Carried
import Demonstrandum.Theory.Route.Keys
import Demonstrandum.Theory.Commitment.Route
import Demonstrandum.Theory.Commitment.Notes
import Demonstrandum.Theory.Commitment.Players
import Demonstrandum.Theory.Commitment.Referee
import Demonstrandum.Theory.Commitment.Replay
import Demonstrandum.Bridge.Opening.CheckedDecision
import Demonstrandum.Bridge.Opening.CheckedHearer
import Demonstrandum.Bridge.Opening.CheckedStage
import Demonstrandum.Bridge.Opening.Committing
import Demonstrandum.Bridge.Opening.CommittingStage
import Demonstrandum.Bridge.Opening.CommittingReaches
import Demonstrandum.Bridge.Opening.CommittingSamples
import Demonstrandum.Bridge.Opening.WriterRecord
import Demonstrandum.Bridge.Opening.Grounds
import Demonstrandum.Bridge.Opening.Names
import Demonstrandum.Bridge.Opening.Settling
import Demonstrandum.Bridge.Opening.Budget
import Demonstrandum.Bridge.Opening.Services
import Demonstrandum.Bridge.Opening.Charges
import Demonstrandum.Bridge.Opening.Entry
import Demonstrandum.Bridge.Opening.Cells
import Demonstrandum.Bridge.Opening.Search
import Demonstrandum.Bridge.Opening.Shares
import Demonstrandum.Bridge.Opening.Complete
import Demonstrandum.Bridge.Opening.Goal
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.Goal.Generated
import Demonstrandum.Theory.Line.Route
import Demonstrandum.Theory.Oracle.Salt
import Demonstrandum.Theory.StateRestoration.Replay
import Demonstrandum.Theory.StateRestoration.Ahead
import Demonstrandum.Theory.Commitment
import Demonstrandum.Statement.Games
import Demonstrandum.Statement.Template
import Demonstrandum.Statement.GoalStatement
import Demonstrandum.Theory.Interaction
import Demonstrandum.Theory.Interaction.Paths
import Demonstrandum.Theory.Interaction.Drawing
import Demonstrandum.Theory.Line
import Demonstrandum.Theory.Line.Verifier
import Demonstrandum.Theory.Transport.Frames
import Demonstrandum.Theory.Transport.Slots
import Demonstrandum.Theory.Transport.Profile
import Demonstrandum.Theory.Transport.Reduction
import Demonstrandum.Theory.Interaction.Coinless
import Demonstrandum.Theory.Hash.Kept
import Demonstrandum.Theory.Hash.Logged
import Demonstrandum.Theory.Hash.Paths
import Demonstrandum.Theory.Hash.Tree
import Demonstrandum.Theory.Interaction.Along
import Demonstrandum.Theory.Interaction.Split
import Demonstrandum.Theory.Opening.Trivial
import Demonstrandum.Theory.Oracle.Ideal
import Demonstrandum.Theory.Oracle.Kinds
import Demonstrandum.Theory.StateRestoration.Renamed
import Demonstrandum.Theory.Interaction.Reads
import Demonstrandum.Theory.Interaction.Positional
import Demonstrandum.Theory.Interaction.Through
import Demonstrandum.Theory.Compose.Seq
import Demonstrandum.Theory.Compose.Export
import Demonstrandum.Theory.Compose.Iterate
import Demonstrandum.Theory.Compose.Acceptance
import Demonstrandum.Theory.Bounds
import Demonstrandum.Theory.Speaking
import Demonstrandum.Theory.Speaking.Bound
import Demonstrandum.Theory.Speaking.Through
import Demonstrandum.Theory.Speaking.Along
import Demonstrandum.Theory.Compose.InStep
import Demonstrandum.Theory.Compose.Heard
import Demonstrandum.Theory.Compose.Inside
import Demonstrandum.Theory.Compose.InsideSeq
import Demonstrandum.Theory.Compose.Frame
import Demonstrandum.Theory.Compose.Restoration
import Demonstrandum.Theory.Compose.Decided
import Demonstrandum.Theory.Transport.Seeds
import Demonstrandum.Theory.Transport.Stream
import Demonstrandum.Statement.Model
import Demonstrandum.Statement.Ownership
import Demonstrandum.Statement.Rule
import Demonstrandum.Statement.Rule.Answer
import Demonstrandum.Statement.Assembly
import Demonstrandum.Statement.Catalogue
import Demonstrandum.Statement.Catalogue.Agree
import Demonstrandum.Statement.Catalogue.Prover
import Demonstrandum.Statement.Catalogue.Verifier
import Demonstrandum.Statement.Published
import Demonstrandum.Statement.Published.Laws
import Demonstrandum.Statement.Published.Scheme
import Demonstrandum.Statement.Published.Verdict
import Demonstrandum.Statement.Supplied
import Demonstrandum.Statement.Scheme
import Demonstrandum.Statement.Deployment
import Demonstrandum.Statement.Generic
import Demonstrandum.Bridge.Program.Decoded
import Demonstrandum.Bridge.Program.Instance
import Demonstrandum.Source.Round
import Demonstrandum.Source.Round.Aligned
import Demonstrandum.Source.Round.Callable
import Demonstrandum.Source.Round.Code
import Demonstrandum.Source.Round.Each
import Demonstrandum.Source.Round.Ideal
import Demonstrandum.Source.Round.Keeps
import Demonstrandum.Source.Round.Means
import Demonstrandum.Source.Round.Paired
import Demonstrandum.Source.Round.Plain
import Demonstrandum.Source.Round.Programs
import Demonstrandum.Source.Round.Prover
import Demonstrandum.Source.Round.Quiet
import Demonstrandum.Source.Round.Reads
import Demonstrandum.Source.Round.Record
import Demonstrandum.Source.Round.Renamed
import Demonstrandum.Source.Round.Row
import Demonstrandum.Source.Round.Runs
import Demonstrandum.Source.Round.Says
import Demonstrandum.Source.Round.Sent
import Demonstrandum.Source.Round.Speaks
import Demonstrandum.Source.Round.Spoken
import Demonstrandum.Source.Round.Stands
import Demonstrandum.Source.Round.Steps
import Demonstrandum.Source.Round.Winning
import Demonstrandum.Source.Round.Writing
import Demonstrandum.Source.Law.Owes
import Demonstrandum.Source.Law.Owes.Nothing
import Demonstrandum.Source.Law.Whole
import Demonstrandum.Source.Law.Whole.Transfer
import Demonstrandum.Source.Law.Whole.Positions
import Demonstrandum.Source.Law.Whole.Frames
import Demonstrandum.Source.Law.Whole.Rounds
import Demonstrandum.Source.Law.Whole.Meaning
import Demonstrandum.Source.Law.Whole.Called
import Demonstrandum.Source.Law.Follows.Coin
import Demonstrandum.Source.Law.Follows.Tell
import Demonstrandum.Source.Law.Follows.Nodes
import Demonstrandum.Source.Law.Follows.Straight
import Demonstrandum.Source.Law.Follows.Loop
import Demonstrandum.Source.Law.Follows.Call
import Demonstrandum.Source.Law.Inside.Plain
import Demonstrandum.Source.Law.Inside.Linked
import Demonstrandum.Source.Law.Inside.Quiet
import Demonstrandum.Source.Law.Inside.Callee
import Demonstrandum.Source.Law.Sound
import Demonstrandum.Source.Law.Sound.Nodes
import Demonstrandum.Source.Law.Sound.Before
import Demonstrandum.Source.Law.Sound.Callee
import Demonstrandum.Source.Law.Round.LastCoin
import Demonstrandum.Source.Hearing
import Demonstrandum.Source.Speaks
import Demonstrandum.Source.Opening
import Demonstrandum.Source.Decides
import Demonstrandum.Source.Supported
import Demonstrandum.Source.Tally.Bounds
import Demonstrandum.Source.Tally.Counts
import Demonstrandum.Source.Tally.Tells
import Demonstrandum.Source.Tally.Total
import Demonstrandum.Source.Ties
import Demonstrandum.Source.Compose
import Demonstrandum.Source.Kept
import Demonstrandum.Source.Follows
import Demonstrandum.Source.Follows.Root
import Demonstrandum.Source.Follows.Steps
import Demonstrandum.Source.Follows.Call
import Demonstrandum.Source.Follows.Loop
import Demonstrandum.Source.Follows.CallLoop
import Demonstrandum.Source.Follows.Parts
import Demonstrandum.Source.Follows.Ideal
import Demonstrandum.Source.Follows.Fixed
import Demonstrandum.Source.Follows.Messages
import Demonstrandum.Source.Meaning
import Demonstrandum.Source.Program.Scope
import Demonstrandum.Source.Program.Means
import Demonstrandum.Source.Program.Scoped
import Demonstrandum.Source.Program.Sites
import Demonstrandum.Source.Program.Leaves
import Demonstrandum.Source.Program.Call
import Demonstrandum.Source.Program.Loop
import Demonstrandum.Source.Program.Branch
import Demonstrandum.Source.Program.Steps
import Demonstrandum.Source.Program.View
import Demonstrandum.Source.Program.Typed
import Demonstrandum.Source.Program.Tree
import Demonstrandum.Source.Decision.Counted
import Demonstrandum.Source.Decision.Reads
import Demonstrandum.Source.Decision.Code
import Demonstrandum.Source.Decision.Calls
import Demonstrandum.Source.Decision.Branch
import Demonstrandum.Source.Decision.Loop
import Demonstrandum.Source.Decision.Steps
import Demonstrandum.Source.Decision.Tree
import Demonstrandum.Source.Unsized.Callees
import Demonstrandum.Source.Unsized.Computed
import Demonstrandum.Source.Unsized.Larger
import Demonstrandum.Source.Unsized.Relations
import Demonstrandum.Source.Unsized.Round
import Demonstrandum.Source.Unsized.Site
import Demonstrandum.Source.Unsized.Speaking.Loop
import Demonstrandum.Source.Unsized.Speaking.Nodes
import Demonstrandum.Source.Unsized.Speaking.Protocol
import Demonstrandum.Source.Unsized.Speaking.Typed
import Demonstrandum.Source.Unsized.Speaking.Wire
import Demonstrandum.Semantics.Checked.Stops
import Demonstrandum.Statement.Registry
import Demonstrandum.Statement.Ideal.RandomOracle
import Demonstrandum.Bridge.World.Answers
import Demonstrandum.Bridge.World.Declared
import Demonstrandum.Bridge.World.Held
import Demonstrandum.Bridge.World.RandomOracle
import Demonstrandum.Bridge.Table.OracleTable
import Demonstrandum.Bridge.Table.Restoration
import Demonstrandum.Bridge.Program.Restrict
import Demonstrandum.Bridge.Program.Appended
import Demonstrandum.Bridge.Line.Transport
import Demonstrandum.Bridge.Goal.Deployed
import Demonstrandum.Bridge.Line.Chunks
import Demonstrandum.Bridge.World.Coins
import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Bridge.World.Coverage
import Demonstrandum.Bridge.World.Direct
import Demonstrandum.Bridge.Goal.Knowledge
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Bridge.World.Ownership
import Demonstrandum.Bridge.World.Services
import Demonstrandum.Theory.Oracle
import Demonstrandum.Theory.Route
import Demonstrandum.Theory.StateRestoration
import Demonstrandum.Bridge.Program.Reading
import Demonstrandum.Bridge.Program.Positions
import Demonstrandum.Bridge.World.Safety
import Demonstrandum.Statement.Execution
import Demonstrandum.Statement.Messages
import Demonstrandum.Statement.Sampling
import Demonstrandum.Statement.World
import Demonstrandum.Theory.StateRestoration.Bound
import Demonstrandum.Theory.StateRestoration.TableRuns
import Demonstrandum.Bridge.World.Worlds
import Demonstrandum.Bridge.World.Sampled
import Demonstrandum.Bridge.World.Store
import Demonstrandum.Bridge.Program.Rejecting
import Demonstrandum.Bridge.Program.Samples
import Demonstrandum.Bridge.World.Simulates
import Demonstrandum.Bridge.World.PackageLaw
import Demonstrandum.Bridge.Line.Address
import Demonstrandum.Bridge.Line.HeardValues
import Demonstrandum.Bridge.Line.LineReader
import Demonstrandum.Bridge.Line.Sampled
import Demonstrandum.Bridge.Program.Speaking
import Demonstrandum.Bridge.Line.Speaker
import Demonstrandum.Bridge.Table.Completeness
import Demonstrandum.Bridge.World.Units
import Demonstrandum.Publication
import Demonstrandum.Publication.Carried
import Demonstrandum.Publication.Goal
import Demonstrandum.Statement.Published.Goal
import Demonstrandum.Publication.Installed
import Demonstrandum.Publication.Services
import Demonstrandum.Publication.Verdict
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Exits
import Demonstrandum.Semantics.Logged
import Demonstrandum.Semantics.Spec.Answered
import Demonstrandum.Semantics.Spec.Cost
import Demonstrandum.Semantics.Checked.Safe
import Demonstrandum.Semantics.Types.Facts
import Demonstrandum.Semantics.Checked.Strict
import Demonstrandum.Semantics.Checked.Function
import Demonstrandum.Semantics.Checked.Expression
import Demonstrandum.Semantics.Checked.Operation
import Demonstrandum.Semantics.Checked.Body
import Demonstrandum.Semantics.Checked.Package
import Demonstrandum.Semantics.Checked.Larger
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Checked.SafeLaws
import Demonstrandum.Semantics.Checked.Iteration
import Demonstrandum.Semantics.Checked.Effects
import Demonstrandum.Semantics.Checked.EffectBound
import Demonstrandum.Semantics.Checked.HandleValues
import Demonstrandum.Semantics.Checked.HandleFunctions
import Demonstrandum.Semantics.Checked.HandleProcesses
import Demonstrandum.Semantics.Checked.HandleOrigin
import Demonstrandum.Semantics.Checked.HeldApart
import Demonstrandum.Semantics.Checked.HeldTypes
import Demonstrandum.Semantics.Checked.HeldProcesses
import Demonstrandum.Semantics.Checked.HeldBody
import Demonstrandum.Semantics.Checked.HeldHandles
import Demonstrandum.Semantics.Spends
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Calls
import Demonstrandum.Semantics.PackageStep
import Demonstrandum.Semantics.Binders.Run
import Demonstrandum.Semantics.Binders.Related
import Demonstrandum.Semantics.Binders.Adequate
import Demonstrandum.Semantics.Binders.Rules
import Demonstrandum.Semantics.Packing
import Demonstrandum.Semantics.Cost
import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.Bounded
import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.Positions
import Demonstrandum.Semantics.Format
import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.Least
import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Over
import Demonstrandum.Semantics.Over.Meaning
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Value
import Demonstrandum.Semantics.Types.Instantiate
import Demonstrandum.Semantics.Types.Size
import Demonstrandum.Semantics.Types.SizeScope
import Demonstrandum.Semantics.Unsized.Code
import Demonstrandum.Semantics.Unsized.Core
import Demonstrandum.Semantics.Unsized.Decides
import Demonstrandum.Semantics.Unsized.Decision
import Demonstrandum.Semantics.Unsized.Means
import Demonstrandum.Semantics.Unsized.Shape
import Demonstrandum.Semantics.Unsized.Size
import Demonstrandum.Semantics.UseKey
import Demonstrandum.Semantics.Spec.Eval
import Demonstrandum.Semantics.Spec.Exits
import Demonstrandum.Semantics.Spec.Function
import Demonstrandum.Semantics.Spec.Interpretation
import Demonstrandum.Semantics.Spec.Format
import Demonstrandum.Semantics.Spec.Kind
import Demonstrandum.Semantics.Spec.Run
import Demonstrandum.Semantics.Spec.Signature
import Demonstrandum.Semantics.Spec.Turns
import Demonstrandum.Semantics.Spec.Value
import Demonstrandum.Text.Meaning
import Demonstrandum.Substrate
import Demonstrandum.Theory.Opening.Acceptance
import Demonstrandum.Theory.Opening.Budgets
import Demonstrandum.Theory.Opening.Completeness
import Demonstrandum.Theory.Opening.Composition
import Demonstrandum.Theory.Opening.Core
import Demonstrandum.Theory.Opening.Games
import Demonstrandum.Theory.Opening.HashBound
import Demonstrandum.Theory.Opening.HashOpenings
import Demonstrandum.Theory.Opening.HashRules
import Demonstrandum.Theory.Opening.IdealHalf
import Demonstrandum.Theory.Opening.Independent
import Demonstrandum.Theory.Opening.Located
import Demonstrandum.Theory.Opening.NamedReading
import Demonstrandum.Theory.Opening.Players
import Demonstrandum.Theory.Opening.PrivateHandlers
import Demonstrandum.Theory.Opening.Projection
import Demonstrandum.Theory.Opening.Prover
import Demonstrandum.Theory.Opening.Reading
import Demonstrandum.Theory.Opening.Replay
import Demonstrandum.Theory.Opening.Resources
import Demonstrandum.Theory.Opening.SharedSplit
import Demonstrandum.Theory.Opening.SideGames
import Demonstrandum.Theory.Opening.SumOracle
import Demonstrandum.Theory.Opening.Tables
import Demonstrandum.Theory.Opening.Transfer
import Demonstrandum.Theory.Opening.Trim
import Demonstrandum.Theory.Opening.Uncommitted
import Demonstrandum.Theory.Opening.Verdict
import Quod.Codec.Def
import Quod.Codec.Deployment
import Quod.Codec.Digest
import Quod.Codec.Instance
import Quod.Codec.Key
import Quod.Datum.KeyBytes
import Quod.Codec.NatExpr
import Quod.Codec.Packed
import Quod.Codec.Resolved
import Quod.Codec.Ty
import Quod.Codec.Vocabulary
import Quod.Bytes.Frame
import Quod.Bytes.Natural
import Quod.Bytes.Natural.Laws
import Quod.Datum.Check.Static
import Quod.Datum.Check.Vocabulary
import Quod.Datum.Check.Code
import Quod.Datum.Check.Header
import Quod.Datum.Check.Held
import Quod.Datum.Check.Least
import Quod.Datum.Check.Mentions
import Quod.Datum.Check.Total
import Quod.Description.Check
import Quod.Description.Check.Nodes
import Quod.Description.Typing
import Quod.Datum.Core
import Quod.Datum.Def
import Quod.Datum.Deployment
import Quod.Datum.Equality
import Quod.Bytes.Digest
import Quod.Bytes.Digest.Laws
import Quod.Bytes.Digest.Packed
import Quod.Bytes.Packed
import Quod.Datum.Ground
import Quod.Datum.Ground.Facts
import Quod.Datum.Instance
import Quod.Datum.Joined
import Quod.Datum.Key
import Quod.Datum.Least
import Quod.Datum.Mention
import Quod.Datum.NatExpr
import Quod.Description.Blocks
import Quod.Description.Code
import Quod.Description.Demand
import Quod.Description.Tally
import Quod.Description.Group
import Quod.Description.Hearer
import Quod.Description.Layout
import Quod.Description.Least
import Quod.Description.Linked
import Quod.Description.Local
import Quod.Description.Mention
import Quod.Description.Packing
import Quod.Description.Project
import Quod.Description.Role
import Quod.Description.RoleMap
import Quod.Description.Scheme
import Quod.Description.Description
import Quod.Frontend.Beside
import Quod.Frontend.Code
import Quod.Frontend.File
import Quod.Frontend.File.Laws
import Quod.Frontend.Kind
import Quod.Frontend.Linked
import Quod.Frontend.Magnitude
import Quod.Frontend.Parse
import Quod.Frontend.Protocol
import Quod.Frontend.Refusal
import Quod.Frontend.Relation
import Quod.Frontend.Scheme
import Quod.Frontend.Scheme.Laws
import Quod.Frontend.Scheme.Statements
import Quod.Frontend.Site
import Quod.Frontend.Size
import Quod.Frontend.State
import Quod.Frontend.Text
import Quod.Frontend.Token
import Quod.Frontend.Tokens
import Quod.Frontend.Tree
import Quod.Frontend.Type
import Quod.Frontend.Unit
import Quod.Frontend.Value
import Quod.Printer.Datum
import Quod.Printer.Scheme
import Quod.Printer.Source
import Quod.Printer.Written
import Quod.Cli.Data
import Quod.Cli.Rules.Code
import Quod.Cli.Rules.Completeness
import Quod.Cli.Rules.Decision
import Quod.Cli.Rules.Function
import Quod.Cli.Rules.Here
import Quod.Cli.Rules.Line
import Quod.Cli.Rules.Modules
import Quod.Cli.Rules.Node
import Quod.Cli.Rules.Outside
import Quod.Cli.Rules.Phrase
import Quod.Cli.Rules.Record
import Quod.Cli.Rules.Relation
import Quod.Cli.Rules.Soundness
import Quod.Cli.Rules.SpokenStep
import Quod.Cli.Rules.Step
import Quod.Cli.Rules.Text
import Quod.Cli.Rules.Type
import Quod.Cli.Write
import Quod.Datum.Resolved
import Quod.Datum.Selection
import Quod.Datum.Binders
import Quod.Datum.Commitment
import Quod.Datum.Goal
import Quod.Datum.Size
import Quod.Datum.Ty
import Quod.Datum.Ty.Facts
import Quod.Datum.Unit
import Quod.Datum.Vocabulary
import DemonstrandumTests.Support.RestsOn
import DemonstrandumTests.Theory.SameNumberSound
import DemonstrandumTests.Theory.Opening.Controls
import DemonstrandumTests.Theory.Speaking
import DemonstrandumTests.Theory.Speaking.Through
import DemonstrandumTests.Theory.Speaking.Along
import DemonstrandumTests.Theory.Transport.PathStream
import DemonstrandumTests.Theory.Compose.Heard
import DemonstrandumTests.Source.Follows.Controls
import DemonstrandumTests.Source.Follows.Evidence
import DemonstrandumTests.Source.FollowsLoop

/-!
What the two libraries rest on, by the kernel's own account and not read off the sources.
This module imports every module of the two libraries (`just check` refuses a module that
is not imported here). Every theorem and every definition that a module of a library
publishes is asked, whatever its namespace: one that rests on an axiom other than the three
of the library is refused, and the ones that rest on a hole are listed here. A part that
Lean generated for a declaration is asked as the rest. A private declaration is not seen from
here; every declaration over it is, with its axioms among theirs, and the sandboxed check
replays it.

The command below gives that list, so what it does not report rests on the three axioms alone.
Which declarations are open, and what each owes, is said in `docs/holes.md`. The laws that the
other parts of the repository read most are printed by name after it.
-/

/-- info: [] -/
#guard_msgs in
#rests_on_holes Demonstrandum Quod

/-! It refuses a declaration that rests on another axiom, as some of the toolchain's `Init.Prelude`
rest on the compiler's, and roots under which no module declares anything. -/

/-- rests on the axiom -/
#guard_msgs (substring := true) in
#rests_on_holes Init.Prelude

/-- error: no declaration in a module under these roots -/
#guard_msgs in
#rests_on_holes Absent

/-! That the live code of a group means what the group's local description means, the hearing
of the hearer that the compiler gives over it, and that the decision's code is the decision fold
rest on no hole. -/

/--
info: 'Demonstrandum.Source.decision_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Source.decision_code

/--
info: 'Quod.Datum.ResolvedDescription.program_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Quod.Datum.ResolvedDescription.program_run

/--
info: 'Demonstrandum.Source.hearing_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Source.hearing_code

/-! That checked code means the same with its least headers and at every larger vocabulary, and that
the program of a role means what projection gives, rest on no hole. -/

/--
info: 'Demonstrandum.meaning_least' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.meaning_least

/--
info: 'Demonstrandum.meaning_over' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.meaning_over

/--
info: 'Demonstrandum.meaning_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.meaning_restrict

/-! An interaction compiled at rules of openings: the route from its game over the wire to the ideal
game and the game of the rules, with the bound and the route that it stands on; what the bound rests
on at the verdict and at the player of the ideal game; the verdict of its games, which is that of
the compiled decision; the run of the compiled prover, which the compiled decision accepts; and what
a compiled hearing hears. They rest on no hole. -/

/--
info: 'Demonstrandum.Opening.Rules.committed_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.committed_le

/--
info: 'Demonstrandum.Opening.Rules.verdict_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.verdict_le

/--
info: 'Demonstrandum.Opening.Rules.ideal_within' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.ideal_within

/--
info: 'Demonstrandum.Opening.Rules.extractingIdeal_advantage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.extractingIdeal_advantage

/--
info: 'Demonstrandum.Opening.Rules.accepted_le_of_extracts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.accepted_le_of_extracts

/--
info: 'Demonstrandum.Opening.Rules.extracting_accepted_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.extracting_accepted_le

/--
info: 'Demonstrandum.Opening.Rules.extractingRoute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.extractingRoute

/--
info: 'Demonstrandum.Opening.Rules.transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.transfer

/--
info: 'Demonstrandum.Opening.Rules.wireRoute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.wireRoute

/--
info: 'Demonstrandum.Opening.Rules.verdict_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.verdict_eq

/--
info: 'Demonstrandum.Opening.speaking_ends' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.speaking_ends

/--
info: 'Demonstrandum.Opening.compiled_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.compiled_count

/--
info: 'Demonstrandum.Opening.Rules.resources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.resources

/-! The rules of a hash: the bound of their game, at the openings of a binary tree and of a flat
hash, the provers of the two, whose openings pass, and the game of rules whose commitments are of an
empty type. They rest on no hole. -/

/--
info: 'Demonstrandum.Opening.Hash.bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Hash.bounded

/--
info: 'Demonstrandum.Opening.Tree.sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Tree.sound

/--
info: 'Demonstrandum.Opening.Flat.sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Flat.sound

/--
info: 'Demonstrandum.Opening.Tree.opens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Tree.opens

/--
info: 'Demonstrandum.Opening.Flat.opens' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Flat.opens

/--
info: 'Demonstrandum.Opening.Rules.game_bounded_of_isEmpty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.game_bounded_of_isEmpty

/-! Rules put together: the prover of a sum opens the sum, a prover lifted into more oracles opens
the lifted rules, and the game of two rules over one hash or over two is bounded through the games
of the two. They rest on no hole. -/

/--
info: 'Demonstrandum.Opening.sum_opens' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.sum_opens

/--
info: 'Demonstrandum.Opening.extend_opens' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.extend_opens

/--
info: 'Demonstrandum.Opening.Rules.shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.shared

/--
info: 'Demonstrandum.Opening.Rules.independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Rules.independent

/--
info: 'Demonstrandum.Opening.Split.bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.Split.bounded

/-! The entry at a table of services, the line's hash and any list of hashes, and the search game
there that no player wins, rest on no hole. -/

/--
info: 'Demonstrandum.Opening.entry_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.entry_le

/--
info: 'Demonstrandum.Opening.ServiceTable.entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.ServiceTable.entry

/--
info: 'Demonstrandum.Opening.ServiceTable.search_never' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.ServiceTable.search_never

/-! The bound of the non-interactive game of a protocol with an oracle message, through a
commitment package and a line, with no assumption left: its modules rest on no hole. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes DemonstrandumTests.Theory.SameNumberSound DemonstrandumTests.Theory.Binding
  DemonstrandumTests.Theory.SameNumber

/-! The rules of openings at a folding protocol of symbolic sizes, whose matrix is in a tree and
whose layers are under a flat hash, with an accepting run, and the controls of the premises of what
is printed above: their modules rest on no hole. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes DemonstrandumTests.Theory.Opening

/-! A prover as a program at the wire, the chance that it does not pass a hearing with its rules
of a sequence, of rounds and of the leaves, a speaker carried to another wire and other own
operations, the speaker of a line as the handler that listens,
the rules of a loop and of a call of a speaking group, and the values that a hearing hears on
the way to an end, with their instances and controls: their modules rest on no hole. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes Demonstrandum.Theory.Speaking Demonstrandum.Theory.Speaking.Bound
  Demonstrandum.Theory.Speaking.Through Demonstrandum.Theory.Bounds Demonstrandum.Bridge.Program.Speaking
  DemonstrandumTests.Theory.Speaking DemonstrandumTests.Theory.Speaking.Through
  Demonstrandum.Source.Speaks Demonstrandum.Theory.Compose.Heard
  DemonstrandumTests.Theory.Compose.Heard

/-! The path of what a speaker says and the stream of a path's frames, with their instances and
controls; the writer of a proof at fixed answers, the handler that commits over a program that
samples, and the code that commits where the theory's prover speaks: their modules rest on no
hole. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes Demonstrandum.Theory.Speaking.Along Demonstrandum.Theory.Transport.Seeds
  Demonstrandum.Theory.Interaction.Paths Demonstrandum.Theory.Opening.Completeness
  Demonstrandum.Bridge.Opening.WriterRecord Demonstrandum.Bridge.Opening.CommittingSamples
  Demonstrandum.Bridge.Opening.CommittingReaches DemonstrandumTests.Theory.Speaking.Along
  DemonstrandumTests.Theory.Transport.PathStream

/-! The rules by which the steps of a description follow an interaction, at descriptions that ask
oracle messages heard in a loop and through calls that pass a handle, with their runs, evidence and
controls: their modules rest on no hole. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes DemonstrandumTests.Source.Follows DemonstrandumTests.Source.FollowsLoop

/-! The passage from the statement of a goal to what is published of an instance, for a scheme with
no setup and a goal whose error names no advantage of a solver. -/

/--
info: 'Demonstrandum.Publishes.sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Publishes.sound

/--
info: 'Demonstrandum.Publishes.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Publishes.complete

/-! That a goal is published says that the instance is sound, or that it is complete with the
prover, at any reading of the goal. -/

/--
info: 'Demonstrandum.GoalPublished.sound_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.GoalPublished.sound_iff

/--
info: 'Demonstrandum.GoalPublished.complete_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.GoalPublished.complete_iff

/-! No module derives an equation of the interpreter's recursion. The interpreter is two
recursions on the code (a statement, a body, statements and an arm; code in hand, a package in
hand and what fills them). A proof that unfolds one of them (`unfold`, `rw` or `simp` with its
name) makes Lean derive the equations of the whole recursion in the module of the proof, and
publish them there; a proof rewrites by one step instead (`Demonstrandum.Semantics.Steps`).
The functions of the interpreter that are no recursion (an expression, an operation, a
definition, a package, each construct's meaning) unfold as any definition does. -/

/-- info: [] -/
#guard_msgs in
#derives_equations_of Demonstrandum.evalStatement Demonstrandum.evalBody
  Demonstrandum.evalStatements Demonstrandum.evalArm Demonstrandum.meaning
  Demonstrandum.packageMeaning Demonstrandum.meanings Demonstrandum.packageMeanings

/-! The command refuses a name that no declaration has. -/

/-- error: no declaration Absent -/
#guard_msgs in
#derives_equations_of Absent

/-! Nor of the recursion of the cost of code, which has the interpreter's shape: a proof
rewrites by one step of it (`Demonstrandum.Semantics.Cost`). -/

/-- info: [] -/
#guard_msgs in
#derives_equations_of Demonstrandum.costStatement Demonstrandum.costBody
  Demonstrandum.costStatements Demonstrandum.costArms Demonstrandum.costIn
  Demonstrandum.packageCostIn Demonstrandum.costsOf Demonstrandum.packageCostsOf

/-! No name is declared by two modules of the libraries. -/

/-- info: [] -/
#guard_msgs in
#declared_twice Demonstrandum Quod

/-! The shares of a commitment, for every checked code that serves its kind, at kinds that the
vocabulary declares under keys that are apart: the test and the two programs that the code gives are
its check, its commit and its present. They rest on no hole. -/

/--
info: 'Demonstrandum.Opening.checkShare_of_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.checkShare_of_code

/--
info: 'Demonstrandum.Opening.commitShare_of_code' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Demonstrandum.Opening.commitShare_of_code
