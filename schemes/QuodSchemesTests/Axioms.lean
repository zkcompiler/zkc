module

import DemonstrandumTests.Support.Published
import DemonstrandumTests.Support.RestsOn
import QuodLibrary.Provers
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
import QuodSchemes.OpenedEntry.Completeness
import QuodSchemes.OpenedEntry.Speaker
import QuodSchemes.OpenedEntry.Prover
import QuodSchemes.OpenedEntry.Instance
import QuodSchemes.OpenedEntry.Published
import QuodSchemesTests.EqualRatioLine.Published
import QuodSchemesTests.EqualRatioLine.Verdict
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
`complete_holds`), and the goals of soundness and completeness of the opened entry
(`sound_holds`, `complete_holds`) rest on no hole. -/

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
info: complete QuodSchemes.EqualRatioLine.Published.complete_p25519
  0x26083f128b208523d21612726c992da2720479b25208af197e6ed697a7f0188f
  0x52854f33ab6a1a0a51483b810c84edff0e943ba03e725e0077f142cd6936bd9a
sound QuodSchemes.EqualRatioLine.Published.sound_p25519
  0x26083f128b208523d21612726c992da2720479b25208af197e6ed697a7f0188f
complete QuodSchemes.OpenedEntry.Published.complete_opening
  0xcc236de053537bc15963f28beb063c2450858656fc7a863b2cd30410aadc3694
  0x65ec6581b7e3122624d26f602e9f9c7486fed610e7d47c8c0f5a2e3d0e1cd6c5
sound QuodSchemes.OpenedEntry.Published.sound_opening
  0xcc236de053537bc15963f28beb063c2450858656fc7a863b2cd30410aadc3694
complete QuodSchemes.RepeatedRound.Published.complete_bytes
  0x49b1570c034feb052b2028318ff247d07d24b68e4302c2b2936d878ea96ba4d3
  0xa160ba9e1fbfd871baf40aa43e800f479b318bc8727657faec27d912b18eb434
sound QuodSchemes.RepeatedRound.Published.sound_bytes
  0x49b1570c034feb052b2028318ff247d07d24b68e4302c2b2936d878ea96ba4d3
-/
#guard_msgs (whitespace := lax) in
#published_theorems QuodSchemes at QuodLibrary.catalogue

/-! What each of the three instances has in common with its scheme at the scheme's assembly rests on
the three axioms too. -/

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
info: language 0: 0x463c1d800017d71032b7006d0873cffd7d02f808bc8d944d24d2577c207d4cb2,
over 2736 declarations
-/
#guard_msgs (whitespace := lax) in
#language_recorded Demonstrandum.Sound Demonstrandum.Complete Quod.Datum.Instance.verdict
  QuodLibrary.catalogue

/-! That the ideal hearing and acceptance of the opened entry follow from its two views by the rules
of steps, and are the scheme's own, rests on no hole. Nor does what is said of its deployments. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemesTests.OpenedEntry.Steps QuodSchemesTests.OpenedEntry.Instance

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

Of what the provers of the library are made of (`QuodLibrary.provers`), and what a prover runs of a
commitment is among it, the published theorems have what is listed here, with what stands under it,
and nothing else: the game, the data of an instance, the records of the units, the verifier that the
line makes of the programs of a scheme, and the check of each commitment. The last of the list is
the signature of a description: a unit of a library may have readers of deployments, and the type of
a reader names it, though no published theorem has a reader. -/

#published_share_only Demonstrandum.Model.sound Quod.Datum.Instance QuodLibrary.Transport.record
    QuodLibrary.Transport.wrapped QuodLibrary.HashTree.record QuodLibrary.HashTree.code?
    QuodLibrary.Flat.record QuodLibrary.Flat.code? QuodLibrary.Clear.record QuodLibrary.Clear.code?
    Quod.Datum.DescriptionSignature
  with QuodLibrary.provers in QuodSchemes at QuodLibrary.catalogue

-- The controls: with one name of the list left out each published theorem is refused, by its name.
/--
error: QuodSchemes.EqualRatioLine.Published.complete_p25519 shares [QuodLibrary.Clear.space]
QuodSchemes.EqualRatioLine.Published.sound_p25519 shares [QuodLibrary.Clear.space]
QuodSchemes.OpenedEntry.Published.complete_opening shares [QuodLibrary.Clear.space]
QuodSchemes.OpenedEntry.Published.sound_opening shares [QuodLibrary.Clear.space]
QuodSchemes.RepeatedRound.Published.complete_bytes shares [QuodLibrary.Clear.space]
QuodSchemes.RepeatedRound.Published.sound_bytes shares [QuodLibrary.Clear.space]
-/
#guard_msgs (whitespace := lax) in
#published_share_only Demonstrandum.Model.sound Quod.Datum.Instance QuodLibrary.Transport.record
    QuodLibrary.Transport.wrapped QuodLibrary.HashTree.record QuodLibrary.HashTree.code?
    QuodLibrary.Flat.record QuodLibrary.Flat.code? QuodLibrary.Clear.record
    Quod.Datum.DescriptionSignature
  with QuodLibrary.provers in QuodSchemes at QuodLibrary.catalogue

-- And a theorem of completeness that has the prover, where the published one has a digest.
/-- error: QuodSchemes.OpenedEntry.Published.complete shares [Quod.Datum.CommittingCode, -/
#guard_msgs (substring := true) in
#shares_only Demonstrandum.Model.sound Quod.Datum.Instance QuodLibrary.Transport.record
    QuodLibrary.Transport.wrapped QuodLibrary.HashTree.record QuodLibrary.HashTree.code?
    QuodLibrary.Flat.record QuodLibrary.Flat.code? QuodLibrary.Clear.record QuodLibrary.Clear.code?
    Quod.Datum.DescriptionSignature
  with QuodLibrary.provers in QuodSchemes.OpenedEntry.Published.complete

/-! **The places at which a program can stand under a published theorem**: the verifier of an
instance, the verifiers that a transport makes and the two programs that it reads back out of one,
and the check of a commitment. None of these is a prover's. The type of a reader of deployments has
a place for each side, and no published theorem has a reader. A unit that is given a place for
another program is seen here, whatever the program is called.

**What the two do not see.** The first does not ask what stands under a name that it lists. The
second sees no place whose type is code under another name, by a definition, or bytes. Neither tells
a program that a unit names inside a place that a verifier has, as a copy of a prover's program that
is made there and dropped: the digest of the unit's meaning is another then
(`#meanings_recorded`). -/

/--
info: [Demonstrandum.DeploymentReader.prover,
 Demonstrandum.DeploymentReader.verifier,
 Demonstrandum.Programs.decision,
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
info: [Demonstrandum.DeploymentReader.prover,
 Demonstrandum.DeploymentReader.verifier,
 Demonstrandum.Programs.decision,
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

/-! ## The purposes of the schemes over the line

A deployment over the line starts its line from its purpose alone, so two schemes with one
purpose would share every input of the hash. The purposes of the schemes here are distinct. -/

example : [QuodSchemes.RepeatedRound.purpose, QuodSchemes.OpenedEntry.purpose,
    QuodSchemes.EqualRatioLine.purpose].Nodup := by decide
