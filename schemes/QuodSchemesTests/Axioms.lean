module

import DemonstrandumTests.Support.Published
import DemonstrandumTests.Support.RestsOn
import QuodLibrary.Provers
import QuodSchemes.Record
import QuodSchemes.Record.Instance
import QuodSchemes.Record.OverLine
import QuodSchemes.Record.Law.OfExport
import QuodSchemes.Record.Law.OfSpoken
import QuodSchemes.Record.OverLine.Choices
import QuodSchemes.Record.OverLine.Completeness
import QuodSchemes.Record.OverLine.Covers
import QuodSchemes.Record.OverLine.Error
import QuodSchemes.Record.OverLine.Soundness
import QuodSchemes.Record.Placed
import QuodSchemes.Record.Round
import QuodSchemes.EqualRatio.Datum
import QuodSchemes.EqualRatio.Spec
import QuodSchemes.EqualRatio.Generated
import QuodSchemes.EqualRatio.Installation
import QuodSchemes.EqualRatio.Protocol
import QuodSchemes.EqualRatio.Code
import QuodSchemes.EqualRatio.Services
import QuodSchemes.EqualRatio.Soundness
import QuodSchemes.EqualRatio.Completeness
import QuodSchemes.EqualRatioLine.Datum
import QuodSchemes.EqualRatioLine.Spec
import QuodSchemes.EqualRatioLine.Generated
import QuodSchemes.EqualRatioLine.Installation
import QuodSchemes.EqualRatioLine.Code
import QuodSchemes.EqualRatioLine.Hearing
import QuodSchemes.EqualRatioLine.Completeness
import QuodSchemes.EqualRatioLine.Soundness
import QuodSchemes.EqualRatioLine.Instance
import QuodSchemes.EqualRatioLine.Published
import QuodSchemes.Schnorr.Datum
import QuodSchemes.Schnorr.Spec
import QuodSchemes.RepeatedRound.Datum
import QuodSchemes.RepeatedRound.Spec
import QuodSchemes.RepeatedRound.Protocol
import QuodSchemes.RepeatedRound.Round
import QuodSchemes.RepeatedRound.Loop
import QuodSchemes.RepeatedRound.Speaks
import QuodSchemes.RepeatedRound.Generated
import QuodSchemes.RepeatedRound.Code
import QuodSchemes.RepeatedRound.Installation
import QuodSchemes.RepeatedRound.Soundness
import QuodSchemes.RepeatedRound.Completeness
import QuodSchemes.RepeatedRound.Instance
import QuodSchemes.RepeatedRound.Published
import QuodSchemes.EqualLogarithm.Datum
import QuodSchemes.EqualLogarithm.Instance
import QuodSchemes.EqualLogarithm.Relation
import QuodSchemes.EqualLogarithm.Argument
import QuodSchemes.EqualLogarithm.Published
import QuodSchemes.SumCheck.Datum
import QuodSchemes.SumCheck.Functions
import QuodSchemes.SumCheck.Decisions
import QuodSchemes.SumCheck.Decided
import QuodSchemes.SumCheck.Steps
import QuodSchemes.SumCheck.Rules
import QuodSchemes.SumCheck.Nodes
import QuodSchemes.SumCheck.Stated
import QuodSchemes.SumCheck.Records
import QuodSchemes.SumCheck.SpokenSteps
import QuodSchemes.SumCheck.SpokenRules
import QuodSchemes.SumCheck.SpokenRecords
import QuodSchemes.SumCheck.Author.Relations
import QuodSchemes.SumCheck.Author.Ordinary
import QuodSchemes.SumCheck.Author.RoundPolynomial
import QuodSchemes.SumCheck.Author.Cube
import QuodSchemes.SumCheck.Author.Cube.Gates
import QuodSchemes.SumCheck.Author.Rounds
import QuodSchemes.SumCheck.Author.Layers
import QuodSchemes.SumCheck.Author.Circuits.Gates
import QuodSchemes.SumCheck.Author.Circuits.Layers
import QuodSchemes.SumCheck.Author.Circuits.Outputs
import QuodSchemes.SumCheck.Author.Soundness
import QuodSchemes.SumCheck.Author.Completeness
import QuodSchemes.SumCheck.Author.Given
import QuodSchemes.SumCheck.Published
import QuodSchemes.SumCheck.Released
import QuodSchemes.OpenedEntry.Datum
import QuodSchemes.OpenedEntry.Spec
import QuodSchemes.OpenedEntry.Protocol
import QuodSchemes.OpenedEntry.Generated
import QuodSchemes.OpenedEntry.Code
import QuodSchemes.OpenedEntry.Relation
import QuodSchemes.OpenedEntry.Evidence
import QuodSchemes.OpenedEntry.Installation
import QuodSchemes.OpenedEntry.Tree
import QuodSchemes.OpenedEntry.Stage
import QuodSchemes.OpenedEntry.Soundness
import QuodSchemes.OpenedEntry.Knowledge
import QuodSchemes.OpenedEntry.Speaker
import QuodSchemes.OpenedEntry.Prover
import QuodSchemes.OpenedEntry.Instance
import QuodSchemes.OpenedEntry.Published
import QuodSchemesTests.EqualRatioLine.Published
import QuodSchemesTests.EqualRatioLine.Verdict
import QuodSchemesTests.OpenedEntry.Completeness
import QuodSchemesTests.OpenedEntry.Instance
import QuodSchemesTests.OpenedEntry.Published
import QuodSchemesTests.OpenedEntry.Steps
import QuodSchemesTests.OpenedEntry.Verdict
import QuodSchemesTests.RepeatedRound.Goal
import QuodSchemesTests.RepeatedRound.Published
import QuodSchemesTests.RepeatedRound.Verdict

/-! Check the schemes, the selected interpretations and the proofs of their goals. Include every
scheme module, regardless of its namespace.

The command below reports every declaration of the schemes that rests on an open one, so what
it does not report rests on none. It reports none: the two goals of equal ratio, the two goals of
equal ratio over the line (`sound_holds`, `complete_holds`), the goals of soundness and
completeness of the repeated round at their statements at the scheme's assembly (`sound_holds`,
`complete_holds`), the goals of soundness and completeness of the opened entry
(`sound_holds`, `complete_holds`), and what is published of sum-check, of the tree of products and
of a circuit at every size rest on no hole. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemes

/-! No declaration of the repeated round rests on a hole: its two goals, and that its prover
passes the protocol's detailed interaction with no error at a true claim, at every count of
rounds and top value, are proved from the description, with no fact about the prover's run
assumed. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemes.RepeatedRound

/-! What is published of the schemes: every theorem of `QuodSchemes` in one of the two published
forms, with the digests that its statement names. Each is at the library's catalogue and rests on
the three axioms alone, or the command refuses it, as it does what has a form in its type and is no
theorem of it, or is stated over a definition whose body is not seen here. The releases have the
same theorems, as `scripts/check_digests.py` says with no build. -/

/--
info: complete QuodSchemes.EqualLogarithm.Published.complete
  0x3f2c3560ce68149eb871ed462806dc2c8602937d8722b6d3269e3401dd53b983
  0x88fcb5fb097e9819fb8315e61d039a4c2d2a234897f1c535a1cdef954b3eb273
sound QuodSchemes.EqualLogarithm.Published.sound
  0x3f2c3560ce68149eb871ed462806dc2c8602937d8722b6d3269e3401dd53b983
complete QuodSchemes.EqualRatioLine.Published.complete_p25519
  0x5f3475c85cdf3352e0f1488591dfa02d8daf7171b46561e1a62bdb126511cedc
  0x52854f33ab6a1a0a51483b810c84edff0e943ba03e725e0077f142cd6936bd9a
sound QuodSchemes.EqualRatioLine.Published.sound_p25519
  0x5f3475c85cdf3352e0f1488591dfa02d8daf7171b46561e1a62bdb126511cedc
complete QuodSchemes.OpenedEntry.Published.complete_opening
  0xf78b0a59c257694e10184a4fe9c5fb4cee12cc94b9778d0e18a67af0b137a27e
  0x65ec6581b7e3122624d26f602e9f9c7486fed610e7d47c8c0f5a2e3d0e1cd6c5
sound QuodSchemes.OpenedEntry.Published.sound_opening
  0xf78b0a59c257694e10184a4fe9c5fb4cee12cc94b9778d0e18a67af0b137a27e
complete QuodSchemes.RepeatedRound.Published.complete_bytes
  0x313914b314dd0a2b7bb6aaf1fc3f61124ffa96ae946436a14da311e6b7151606
  0xa160ba9e1fbfd871baf40aa43e800f479b318bc8727657faec27d912b18eb434
sound QuodSchemes.RepeatedRound.Published.sound_bytes
  0x313914b314dd0a2b7bb6aaf1fc3f61124ffa96ae946436a14da311e6b7151606
complete QuodSchemes.SumCheck.Released.Circuit.complete_1_2
  0x2fc971d8fba169d089c523893e2012889d380fffe5f4b9494621faac17f8b15a
  0x6beb263d6b710f3651f6cfe4b6660f412f103a1ac51fefcd3416894320caf6d9
sound QuodSchemes.SumCheck.Released.Circuit.sound_1_2
  0x2fc971d8fba169d089c523893e2012889d380fffe5f4b9494621faac17f8b15a
complete QuodSchemes.SumCheck.Released.CircuitAt.complete_1_1
  0xb070cb39b5dd833e5ec719227b1500d216a5a903137104660fcfde3d2fe8ac38
  0xa8af1e2e7d986cc049cb540678adb6c900fe0c3c7dc31f448fbb8349aee1ffa9
sound QuodSchemes.SumCheck.Released.CircuitAt.sound_1_1
  0xb070cb39b5dd833e5ec719227b1500d216a5a903137104660fcfde3d2fe8ac38
complete QuodSchemes.SumCheck.Released.Table.complete_2_3
  0xee3480b13fb5fe579b0f498be6bd2b35c82138d132908e4fdfb7ae891d381f06
  0xcf5cff7aa94fd06231ccf69b20b87f4a850d8a8ae6affa3eebaf0638e5ceef05
sound QuodSchemes.SumCheck.Released.Table.sound_2_3
  0xee3480b13fb5fe579b0f498be6bd2b35c82138d132908e4fdfb7ae891d381f06
complete QuodSchemes.SumCheck.Released.Tree.complete_3
  0x656e64612094c355409a317f97554feb24ca1cb9f9be9e93e296658fd8727013
  0x6905c6e1ba2089a9f213e67d376c4e8896efda7c16f1b3f88fd37ea8dd13abc3
sound QuodSchemes.SumCheck.Released.Tree.sound_3
  0x656e64612094c355409a317f97554feb24ca1cb9f9be9e93e296658fd8727013
-/
#guard_msgs (whitespace := lax) in
#published_theorems QuodSchemes at QuodLibrary.catalogue

/-! What is published of sum-check, of the tree of products and of a circuit at every size at which
their records make an instance has no digest of one. Each theorem rests on the three axioms. The
theorems at the digests of four instances stand above. -/

/--
info: 'QuodSchemes.SumCheck.Published.Table.sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Table.sound

/--
info: 'QuodSchemes.SumCheck.Published.Table.sound_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Table.sound_goal

/--
info: 'QuodSchemes.SumCheck.Published.Table.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Table.complete

/--
info: 'QuodSchemes.SumCheck.Published.Table.complete_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Table.complete_goal

/--
info: 'QuodSchemes.SumCheck.Published.Tree.sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Tree.sound

/--
info: 'QuodSchemes.SumCheck.Published.Tree.sound_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Tree.sound_goal

/--
info: 'QuodSchemes.SumCheck.Published.Tree.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Tree.complete

/--
info: 'QuodSchemes.SumCheck.Published.Tree.complete_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Tree.complete_goal

/--
info: 'QuodSchemes.SumCheck.Published.CircuitAt.sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.CircuitAt.sound

/--
info: 'QuodSchemes.SumCheck.Published.CircuitAt.sound_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.CircuitAt.sound_goal

/--
info: 'QuodSchemes.SumCheck.Published.CircuitAt.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.CircuitAt.complete

/--
info: 'QuodSchemes.SumCheck.Published.CircuitAt.complete_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.CircuitAt.complete_goal

/--
info: 'QuodSchemes.SumCheck.Published.Circuit.sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Circuit.sound

/--
info: 'QuodSchemes.SumCheck.Published.Circuit.sound_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Circuit.sound_goal

/--
info: 'QuodSchemes.SumCheck.Published.Circuit.complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Circuit.complete

/--
info: 'QuodSchemes.SumCheck.Published.Circuit.complete_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.SumCheck.Published.Circuit.complete_goal

/-! What an instance has in common with its scheme, where the scheme writes out the assembly of its
model, rests on the three axioms too. -/

/--
info: 'QuodSchemes.RepeatedRound.Published.publishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.RepeatedRound.Published.publishes

/--
info: 'QuodSchemes.EqualRatioLine.Published.publishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.EqualRatioLine.Published.publishes

/--
info: 'QuodSchemes.OpenedEntry.Published.publishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.OpenedEntry.Published.publishes

/-! That the published theorems are the goals of the schemes as they are written rests on the three
axioms, and so do the goals of the repeated round that are not published, each one of the two with
one thing changed. -/

/--
info: 'QuodSchemes.RepeatedRound.Published.sound_bytes_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.RepeatedRound.Published.sound_bytes_goal

/--
info: 'QuodSchemes.RepeatedRound.Published.complete_bytes_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.RepeatedRound.Published.complete_bytes_goal

/--
info: 'QuodSchemes.EqualRatioLine.Published.sound_p25519_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.EqualRatioLine.Published.sound_p25519_goal

/--
info: 'QuodSchemes.EqualRatioLine.Published.complete_p25519_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.EqualRatioLine.Published.complete_p25519_goal

/--
info: 'QuodSchemes.OpenedEntry.Published.sound_opening_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.OpenedEntry.Published.sound_opening_goal

/--
info: 'QuodSchemes.OpenedEntry.Published.complete_opening_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.OpenedEntry.Published.complete_opening_goal

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemesTests.RepeatedRound.Goal

/-! Nor do the statements of the tests in the same forms rest on a hole, or on another axiom: of the
repeated round at other counts of rounds and top values, of equal ratio modulo `2 ^ 31 - 1`, and of
the opened entry at other types of its digests. The same holds of what the tests refute there: a
verifier that accepts everything does not satisfy the one form, a prover that says nothing does not
satisfy the other, and the opened entry's verifier satisfies neither in a deployment that commits
otherwise. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemesTests.RepeatedRound.Published QuodSchemesTests.EqualRatioLine.Published
  QuodSchemesTests.OpenedEntry.Published

/-! How the verdict of an instance (`Quod.Datum.Instance.verdict`) stands to the runs of its game.
A run ends with the verdict where each answer that the verifier was given is that of the functions
that the deployment names. There is such a run from each state in which the hashes hold no other
answer to what the verifier asks when it runs at these functions, and from no other state. The first
state of a game is among them, and every claim and every proof has a verdict. An instance with a
verdict has what a statement asks of it, but for the end of every run. These hold at every
catalogue. The kernel decides a verdict of the repeated round, one of the published equal ratio over
the line and one of the published opened entry, on the bytes of a claim and of a proof. -/

/--
info: 'Quod.Datum.Instance.verdict_of_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Quod.Datum.Instance.verdict_of_run

/--
info: 'Quod.Datum.Instance.exists_run_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Quod.Datum.Instance.exists_run_iff

/--
info: 'Quod.Datum.Instance.exists_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Quod.Datum.Instance.exists_run

/--
info: 'Quod.Datum.Instance.RunsAt.verdict_isSome_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Quod.Datum.Instance.RunsAt.verdict_isSome_iff

/--
info: 'Quod.Datum.Instance.of_verdict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Quod.Datum.Instance.of_verdict

/--
info: 'QuodSchemesTests.RepeatedRound.Verdict.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemesTests.RepeatedRound.Verdict.accepted

/--
info: 'QuodSchemesTests.EqualRatioLine.Verdict.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemesTests.EqualRatioLine.Verdict.accepted

/--
info: 'QuodSchemesTests.OpenedEntry.Verdict.accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemesTests.OpenedEntry.Verdict.accepted

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemesTests.RepeatedRound.Verdict QuodSchemesTests.EqualRatioLine.Verdict
  QuodSchemesTests.OpenedEntry.Verdict

/-! The number of the language with a digest of what gives code its meaning, a published statement
its content and an instance its verdict: every declaration of the language and of the semantics that
the two published forms, the verdict of an instance and the units of the catalogue are stated over,
the rule by which a hash is asked and answers among them. Where a change gives a program or a
statement another meaning, or an instance another verdict, `Quod.Datum.languageVersion` takes the
next value. Where it says the same in other words, the digest alone moves here. So it does before a
release is given out where every published statement says of its instance at least what it said. -/

/--
info: language 0: 0xa94d417c49eb01a477787f02119a5f02a39d3beeebc0e3b72ea3d51a9cb4a9b7,
over 2718 declarations
-/
#guard_msgs (whitespace := lax) in
#language_recorded Demonstrandum.Sound Demonstrandum.Complete Quod.Datum.Instance.verdict
  QuodLibrary.catalogue

/-! That the ideal hearing and acceptance of the opened entry follow from its two views by the rules
of steps, and are the scheme's own, rests on no hole. Nor does that its ideal decision accepts a
related claim, nor what is said of its deployments. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemesTests.OpenedEntry.Steps QuodSchemesTests.OpenedEntry.Completeness
  QuodSchemesTests.OpenedEntry.Instance

/-! The digest of a statement covers what the statement is stated over in each library of this
package: the goal of a scheme is stated over all four. -/

/-- info: [Demonstrandum, Quod, QuodLibrary, QuodSchemes] -/
#guard_msgs in
#stated_over QuodSchemes.RepeatedRound.Soundness.sound_holds

/-! What is published of a scheme is stated over nothing of the scheme. -/

/-- info: [Demonstrandum, Quod, QuodLibrary] -/
#guard_msgs in
#stated_over QuodSchemes.RepeatedRound.Published.sound_bytes

/-- info: [Demonstrandum, Quod, QuodLibrary] -/
#guard_msgs in
#stated_over QuodSchemes.RepeatedRound.Published.complete_bytes

/-! **No published theorem is stated over anything that only a prover runs.** Two audits say so of
all of them.

These are the programs that the published theorems share with what the provers of the library are
made of (`QuodLibrary.provers`), and what a prover runs of a commitment is among that. A verifier
runs each: the hash of a payload; of the line its start, the frames of the naturals, the setups, the
state before a block is opened and the body that draws a coin; and functions of the language on
code. A program is seen by its name wherever it stands, also where a unit names it and makes nothing
of it. -/

/--
info: [Quod.Datum.ending,
 QuodLibrary.Flat.hashCode,
 QuodLibrary.Transport.closedState,
 QuodLibrary.Transport.coinBody,
 QuodLibrary.Transport.frameStatements,
 QuodLibrary.Transport.lineStart,
 QuodLibrary.Transport.naturalsCode,
 QuodLibrary.Transport.partCode,
 QuodLibrary.Transport.plainSetups,
 QuodLibrary.Transport.setupsDef?,
 QuodLibrary.Transport.startCode,
 Quod.Datum.Def.body,
 Quod.Datum.Package.operations,
 Quod.Datum.Resolved.closed,
 Quod.Datum.Use.code,
 Quod.Datum.Binders.Code.body,
 Quod.Datum.Binders.Code.each,
 Quod.Datum.Binders.Code.statements]
-/
#guard_msgs (whitespace := lax) in
#published_shared_programs with QuodLibrary.provers in QuodSchemes at QuodLibrary.catalogue

-- The control: a theorem of completeness that has the prover, where the published one has a digest,
-- shares the programs of the tree.
/-- QuodLibrary.HashTree.commitCode, QuodLibrary.HashTree.committing, -/
#guard_msgs (substring := true, whitespace := lax) in
#shared_programs with QuodLibrary.provers in QuodSchemes.OpenedEntry.Published.complete

/-! **The places at which a program can stand under a published theorem**: the verifier of an
instance, the verifiers that a transport makes and the two programs that it reads back out of one,
and the check of a commitment. None of these is a prover's. A unit that is given a place for another
program is seen here, whatever the program is called.

**What the two do not see** is a copy: a program of a prover that is written again under another
name, and that a unit makes and drops. Under the meaning of the unit the digest of the meaning is
another then (`#meanings_recorded`). Under its record nothing tells it. -/

/--
info: [Demonstrandum.Programs.decision,
 Demonstrandum.Programs.hearer,
 Demonstrandum.Wraps.verifier,
 Quod.Datum.CommitmentCode.check,
 Quod.Datum.Instance.verifier]
-/
#guard_msgs (whitespace := lax) in
#published_places_of_code QuodSchemes at QuodLibrary.catalogue

-- The control: the theorem of completeness that has the prover has the two places of what a prover
-- runs of a commitment. The others that no published theorem has are of a description.
/--
info: [Demonstrandum.Programs.decision,
 Demonstrandum.Programs.hearer,
 Demonstrandum.Wraps.verifier,
 Quod.Datum.CommitmentCode.check,
 Quod.Datum.CommittingCode.commit,
 Quod.Datum.CommittingCode.present,
 Quod.Datum.Instance.verifier,
 Quod.Datum.Projection.code,
 Quod.Datum.ResolvedDescription.packages,
 Quod.Datum.ResolvedDescription.slots]
-/
#guard_msgs (whitespace := lax) in
#places_of_code QuodSchemes.OpenedEntry.Published.complete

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
#declared_twice QuodSchemes QuodLibrary Demonstrandum Quod
