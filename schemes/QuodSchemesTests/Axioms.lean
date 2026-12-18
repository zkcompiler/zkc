module

import DemonstrandumTests.Support.RestsOn
import QuodSchemes.EqualRatio.Datum
import QuodSchemes.EqualRatio.Spec
import QuodSchemes.EqualRatio.Generated
import QuodSchemes.EqualRatio.Installation
import QuodSchemes.EqualRatio.Algebra
import QuodSchemes.EqualRatio.Algebra.UniqueChallenge
import QuodSchemes.EqualRatio.Algebra.HonestResponse
import QuodSchemes.EqualRatio.Protocol.Bound
import QuodSchemes.EqualRatio.Soundness.Rule
import QuodSchemes.EqualRatio.Completeness.Rule
import QuodSchemes.EqualRatio.Protocol
import QuodSchemes.EqualRatio.Code
import QuodSchemes.EqualRatio.Services
import QuodSchemes.EqualRatio.Soundness
import QuodSchemes.EqualRatio.Completeness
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
import QuodSchemes.OpenedEntry.Datum
import QuodSchemes.OpenedEntry.Spec
import QuodSchemes.OpenedEntry.Protocol
import QuodSchemes.OpenedEntry.Generated
import QuodSchemes.OpenedEntry.Relation
import QuodSchemes.OpenedEntry.Evidence
import QuodSchemes.OpenedEntry.Installation
import QuodSchemes.OpenedEntry.Soundness
import QuodSchemes.OpenedEntry.Knowledge
import QuodSchemes.OpenedEntry.Completeness
import QuodSchemes.OpenedEntry.Prover

/-! Check the schemes, the selected interpretations and the proofs of their goals. Include every
scheme module, regardless of its namespace.

Equal ratio rests on no hole, and neither does the repeated round: its goal of soundness, at
its statement at the scheme's assembly (`sound_holds`), and its goal of completeness
(`complete_holds`) are proved from the description. That the live program of a group means the
run of the group (`ResolvedDescription.program_run`), over which the hearer that the compiler
gives hears as the description does (`hearing_code`), that the decision that projection gives is
the decision fold of the description (`decision_code`), the line's draw of slots within a ratio
and the bias of a slot, which the statement of soundness takes as the goal's hypothesis, are
proved. So is what the goals read: that the program of the speaking group passes the hearer and
the decision with no error (`speaker_passes`), the meaning of the speaking group's program
(`speaker_meaning`), the bound of the blocks of the hearer (`atMost`), the values that it hears
(`readable`), the coins that it draws (`hearer_permits`, `permitted`), that the hearer and the
decision end with a verdict on every path (`total`, `decisive`), the record of soundness of a
round and the export of the protocol, composed round by round, the protocol's hearing and
decision as its rounds in turn, the installation of the assembly, the admission at every count
and top value that a slot holds, and the coverage at every count and top value.

The goal of soundness of the opened entry, at its statement at the scheme's assembly
(`sound_holds`), rests on the law of the tree's code at the verifier that the tree's reader gives
(`treeCodeLaw`), and on no other hole: the bound of the tree provider's game
(`Provider.tree_bounded`), which the deployed route of the tree provider reads, is proved; that
the line's slots draw each block within a ratio (`slotsWithin`) rests on none. The record of the
ideal interaction and its route (`idealSound`, `evidence`), the decision's acceptance at the
ideal interaction (`ideal_accepts_iff`), the ideal hearing, the kinds of the hearer and its
bounds rest on none. Neither do the record of knowledge at the ideal interaction and its bound
(`idealKnows`, `knows_bounded`), the bound at the scheme's table (`knows_at_table`), that the
ideal interaction accepts a related claim at a payload that answers each entry of the witness
(`ideal_accepts_related`), and the decision's output there (`ideal_outputs_iff`). The laws that
the check reads at the library's interpretation (`check_law`, with the position unit's sum), the
meaning of the relation and its witnesses, the installation of the tree unit, the decision as
one query, the installation of the assembly, the admission and the coverage rest on none.

The goal of completeness of the opened entry, at its statement at the scheme's assembly
(`complete_holds`), rests on the law of the prover's code at the prover and the verifier that the
tree's reader gives (`treeProverLaw`), and on no other hole. The law at the scheme
(`proverLaw`) rests on the law of the prover's code alone. That the speaking group's program at
the wire at names passes the hearing at leaf payloads with no error, giving first the
transcript's view at an end from which the tree provider compiles (`speaker_passes`), what an
end compiles (`end_compiles`) and its queries (`asked`), the closed hearing at leaf payloads
(`leaf_hearing`), the coins that the hearing draws (`permits`) and that the line's slots permit
them (`permitted`) rest on none. The speaking group's program at the wire at names written out
(`speaker_wire`, with `speaker_meaning`), the program that projection gives written out, the
leaves of a witness, the generated prover, the error and the coverage of the goal rest on
none. -/

/--
info: [QuodSchemes.OpenedEntry.Prover.completeHolds,
 QuodSchemes.OpenedEntry.Prover.complete_holds,
 QuodSchemes.OpenedEntry.Prover.proverLaw,
 QuodSchemes.OpenedEntry.Soundness.goalHolds,
 QuodSchemes.OpenedEntry.Soundness.law,
 QuodSchemes.OpenedEntry.Soundness.sound_holds]
-/
#guard_msgs (whitespace := lax) in
#rests_on_holes QuodSchemes

/-! No declaration of the repeated round rests on a hole: its two goals, and that its prover
passes the protocol's detailed interaction with no error at a true claim, at every count of
rounds and top value, are proved from the description, with no fact about the prover's run
assumed. -/

/-- info: [] -/
#guard_msgs in
#rests_on_holes QuodSchemes.RepeatedRound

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
