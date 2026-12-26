module

import DemonstrandumTests.Support.RestsOn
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
import QuodSchemes.RepeatedRound.Loop
import QuodSchemes.RepeatedRound.Speaks
import QuodSchemes.RepeatedRound.Generated
import QuodSchemes.RepeatedRound.Installation
import QuodSchemes.RepeatedRound.Soundness
import QuodSchemes.RepeatedRound.Completeness
import QuodSchemes.RepeatedRound.Instance
import QuodSchemes.RepeatedRound.Published
import QuodSchemes.OpenedEntry.Datum
import QuodSchemes.OpenedEntry.Spec
import QuodSchemes.OpenedEntry.Protocol
import QuodSchemes.OpenedEntry.Generated
import QuodSchemes.OpenedEntry.Relation
import QuodSchemes.OpenedEntry.Evidence
import QuodSchemes.OpenedEntry.Installation
import QuodSchemes.OpenedEntry.Tree
import QuodSchemes.OpenedEntry.Committing
import QuodSchemes.OpenedEntry.Stage
import QuodSchemes.OpenedEntry.Soundness
import QuodSchemes.OpenedEntry.Knowledge
import QuodSchemes.OpenedEntry.Completeness
import QuodSchemes.OpenedEntry.Speaker
import QuodSchemes.OpenedEntry.Prover
import QuodSchemes.Verdict
import QuodSchemesTests.EqualRatioLine.Published
import QuodSchemesTests.EqualRatioLine.Verdict
import QuodSchemesTests.OpenedEntry.Steps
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

/-! What is published of the repeated round rests on the three axioms and on no hole: what the
instance and the scheme at its assembly have in common, and the two statements. So do the same
statements at other counts of rounds and top values, that a verifier that accepts everything
does not satisfy the one, and that the scheme's verifier with a prover that says nothing does not
satisfy the other. -/

/--
info: 'QuodSchemes.RepeatedRound.Published.publishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.RepeatedRound.Published.publishes

/--
info: 'QuodSchemes.RepeatedRound.Published.sound_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.RepeatedRound.Published.sound_bytes

/--
info: 'QuodSchemes.RepeatedRound.Published.complete_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.RepeatedRound.Published.complete_bytes

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemesTests.RepeatedRound.Published

/-! That the two statements are the scheme's goals as they are written rests on the three axioms and
on no hole, and so do the goals that are not published, each one of the two with one thing
changed. -/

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

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemesTests.RepeatedRound.Goal

/-! Nor does what is published of equal ratio over the line, at every prime modulus and at
`2 ^ 255 - 19`, or its two statements modulo `2 ^ 31 - 1` in the tests. What the instance and the
scheme have in common, the four statements at a digest, and that those modulo `2 ^ 255 - 19` are the
scheme's goals rest on the three axioms too. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemes.EqualRatioLine QuodSchemesTests.EqualRatioLine.Published

/--
info: 'QuodSchemes.EqualRatioLine.Published.publishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.EqualRatioLine.Published.publishes

/--
info: 'QuodSchemes.EqualRatioLine.Published.sound_p25519' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.EqualRatioLine.Published.sound_p25519

/--
info: 'QuodSchemes.EqualRatioLine.Published.complete_p25519' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.EqualRatioLine.Published.complete_p25519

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
info: 'QuodSchemesTests.EqualRatioLine.Published.sound_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemesTests.EqualRatioLine.Published.sound_small

/--
info: 'QuodSchemesTests.EqualRatioLine.Published.complete_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemesTests.EqualRatioLine.Published.complete_small

/-! How the verdict of an instance (`Quod.Datum.Instance.verdict`) stands to the runs of its game.
A run ends with the verdict where each answer that the verifier was given is that of the functions
that the deployment names. At the library's catalogue there is such a run from each state in which
the hashes hold no other answer to what the verifier asks when it runs at these functions, and from
no other state. The first state of a game is among them, and every claim and every proof has a
verdict. An instance with a verdict has what a statement asks of it, but for the end of every run.
The kernel decides a verdict of the repeated round, and one of the published equal ratio over the
line, on the bytes of a claim and of a proof. -/

/--
info: 'Quod.Datum.Instance.verdict_of_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Quod.Datum.Instance.verdict_of_run

/--
info: 'QuodSchemes.exists_run_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.exists_run_iff

/--
info: 'QuodSchemes.exists_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.exists_run

/--
info: 'QuodSchemes.verdict_isSome_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms QuodSchemes.verdict_isSome_iff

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

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemesTests.RepeatedRound.Verdict QuodSchemesTests.EqualRatioLine.Verdict

/-! The number of the language with a digest of what gives code its meaning, a published statement
its content and an instance its verdict: every declaration of the language and of the semantics that
the two published forms, the verdict of an instance and the units of the catalogue are stated over,
the rule by which a hash is asked and answers among them. Where a change gives a program or a
statement another meaning, or an instance another verdict, `Quod.Datum.languageVersion` takes the
next value. Where it says the same in other words, the digest alone moves here. So it does before
the first release where every published statement says of its instance at least what it said. -/

/--
info: language 0: 0xb0253be305b6cb3e52b45be050e17171cec41167a4411916e2a241763c6cb55c,
over 2574 declarations
-/
#guard_msgs (whitespace := lax) in
#language_recorded Demonstrandum.Sound Demonstrandum.Complete Quod.Datum.Instance.verdict
  QuodLibrary.catalogue

/-! That the ideal hearing and acceptance of the opened entry follow from its two views by the rules
of steps, and are the scheme's own, rests on no hole. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemesTests.OpenedEntry.Steps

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
