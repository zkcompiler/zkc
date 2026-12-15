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

Equal ratio rests on no hole. The goal of soundness of the repeated round rests on the holes of
projection (that the hearer and the decision that projection gives are the folds of the description,
`hearing_code` and `decision_code`), on the law that code the check of totality admits never
stops (`meaning_neverStops`), and on the hole that the goal over the line rests on, the
line's draw of slots within a ratio; the bias of a slot
is its hypothesis, which its statement at the scheme's assembly (`sound_holds`) takes from the
open statement of the bias of a slot. The goal of completeness of the repeated round
(`complete_holds`) rests on the two holes of projection, on the law that checked code never stops
(at the decision, `decisive`), on the tie of the speaking group's program to the prover of the
protocol's record of completeness at every count and top value (`speaker_ties`), and, over the
line, on the bound of a search game whose referee wins only where a run leaves a missing seed
(`OracleTable.search_missing`), through the statement of completeness where a slot may miss a
coin (`complete_of_line_missing`). The chance that a slot misses a challenge (`rare`) is
proved. The record over the two programs (`record`) and what reads its prover (`readable`) rest
on the two holes of projection, through which the record is carried; the bound of the blocks of
the hearer (`atMost`) and the coins that it draws (`hearer_permits`, `drawn`) rest on the hole of
the hearer. The records of soundness and of completeness of a round and of the
protocol, composed from its blocks, the protocol's agreement with the rounds of the round, the
installation of the assembly, the admission at every count and top value that a slot holds, and
the coverage at every count and top value rest on none.

The goal of soundness of the opened entry, at its statement at the scheme's assembly
(`sound_holds`), rests on the law of the tree's code at the verifier that the tree's reader gives
(`treeCodeLaw`), on the bound of the tree provider's game (`Provider.tree_bounded`), which the
deployed route of the tree provider rests on, on the draw of slots within a ratio and the bias of a slot
(`slotDraw_within`, `slotCoin_within`), at which the line's slots are drawn, and on the two holes
of projection. The record of the ideal interaction and its route (`idealSound`, `evidence`) rest
on the two holes of projection alone, through which the ideal hearing and the decision are read,
and the decision's acceptance at the ideal interaction (`ideal_accepts_iff`) on the hole of the
decision; the kinds of the hearer and its bounds rest on the hole of the hearer. The record of
knowledge at the ideal interaction and its bound (`idealKnows`, `knows_bounded`) rest on the two
holes of projection alone, and the bound at the scheme's table (`knows_at_table`) on those and on
the draw of slots within a ratio and the bias of a slot, at which the line's slots are drawn. The
record of completeness at the ideal interaction (`idealComplete`, `tableComplete`) rests on the
two holes of projection, and the decision's output there (`ideal_outputs_iff`) on the hole of the
decision. The laws that the check reads at the library's interpretation (`check_law`, with
the position unit's sum), the meaning of the relation and its witnesses, the installation of the
tree unit, the decision as one query, the installation of the assembly, the admission and the
coverage rest on none.

The goal of completeness of the opened entry, at its statement at the scheme's assembly
(`complete_holds`), rests on the law of the prover's code at the prover and the verifier that the
tree's reader gives (`treeProverLaw`), and on the two holes of projection. The law at the scheme (`proverLaw`) rests on the law of the prover's code and on the
hole of the hearer, through which the bound of commitments is read. The tie of the speaking
group's program to the record's prover (`speaker_ties`), the payloads apart (`apart`) and the
queries within the openings (`within`) rest on the two holes of projection, through the record
and the closed forms of the hearing and the decision; the queries of an end (`asked`) on the hole
of the decision; the closed hearings at leaf payloads and at payloads (`leaf_hearing`,
`over_hearing`), the coins that the hearing draws (`permits`) and every coin drawn at every seed
(`drawn`) on the hole of the hearer. The run of the speaking group's program at names
(`speaker_run`), the program that projection gives written out, the slot's decoding of every coin
that the hearing draws, the generated prover, the error and the coverage of the goal rest on
none. -/

/--
info: [QuodSchemes.OpenedEntry.Completeness.idealComplete,
 QuodSchemes.OpenedEntry.Completeness.ideal_outputs_iff,
 QuodSchemes.OpenedEntry.Completeness.tableComplete,
 QuodSchemes.OpenedEntry.Evidence.evidence,
 QuodSchemes.OpenedEntry.Evidence.evidence_error,
 QuodSchemes.OpenedEntry.Evidence.idealAcceptance_hearing,
 QuodSchemes.OpenedEntry.Evidence.idealNames_blocks,
 QuodSchemes.OpenedEntry.Evidence.idealNames_hearing,
 QuodSchemes.OpenedEntry.Evidence.idealSound,
 QuodSchemes.OpenedEntry.Evidence.ideal_accepts,
 QuodSchemes.OpenedEntry.Evidence.ideal_accepts_iff,
 QuodSchemes.OpenedEntry.Generated.deciding_same,
 QuodSchemes.OpenedEntry.Generated.handlesAtMost,
 QuodSchemes.OpenedEntry.Generated.heardAtMost,
 QuodSchemes.OpenedEntry.Generated.hearing_same,
 QuodSchemes.OpenedEntry.Generated.kinds,
 QuodSchemes.OpenedEntry.Knowledge.idealKnows,
 QuodSchemes.OpenedEntry.Knowledge.knows_at_table,
 QuodSchemes.OpenedEntry.Knowledge.knows_bounded,
 QuodSchemes.OpenedEntry.Prover.apart,
 QuodSchemes.OpenedEntry.Prover.asked,
 QuodSchemes.OpenedEntry.Prover.completeHolds,
 QuodSchemes.OpenedEntry.Prover.complete_holds,
 QuodSchemes.OpenedEntry.Prover.drawn,
 QuodSchemes.OpenedEntry.Prover.leaf_hearing,
 QuodSchemes.OpenedEntry.Prover.over_hearing,
 QuodSchemes.OpenedEntry.Prover.permits,
 QuodSchemes.OpenedEntry.Prover.proverLaw,
 QuodSchemes.OpenedEntry.Prover.speaker_ties,
 QuodSchemes.OpenedEntry.Prover.within,
 QuodSchemes.OpenedEntry.Soundness.atMost,
 QuodSchemes.OpenedEntry.Soundness.deployed_error,
 QuodSchemes.OpenedEntry.Soundness.goalHolds,
 QuodSchemes.OpenedEntry.Soundness.idealEvidence,
 QuodSchemes.OpenedEntry.Soundness.law,
 QuodSchemes.OpenedEntry.Soundness.sound_holds,
 QuodSchemes.OpenedEntry.Soundness.stated,
 QuodSchemes.OpenedEntry.Soundness.within,
 QuodSchemes.RepeatedRound.Completeness.accepts_more,
 QuodSchemes.RepeatedRound.Completeness.completeHolds,
 QuodSchemes.RepeatedRound.Completeness.complete_holds,
 QuodSchemes.RepeatedRound.Completeness.decisive,
 QuodSchemes.RepeatedRound.Completeness.drawn,
 QuodSchemes.RepeatedRound.Completeness.hearer_permits,
 QuodSchemes.RepeatedRound.Completeness.readable,
 QuodSchemes.RepeatedRound.Completeness.record,
 QuodSchemes.RepeatedRound.Completeness.speaker_ties,
 QuodSchemes.RepeatedRound.Generated.atMost,
 QuodSchemes.RepeatedRound.Generated.decision_answered,
 QuodSchemes.RepeatedRound.Generated.hearing_same,
 QuodSchemes.RepeatedRound.Generated.total,
 QuodSchemes.RepeatedRound.Soundness.accepts_fewer,
 QuodSchemes.RepeatedRound.Soundness.goalHolds,
 QuodSchemes.RepeatedRound.Soundness.sound,
 QuodSchemes.RepeatedRound.Soundness.sound_holds]
-/
#guard_msgs (whitespace := lax) in
#rests_on_holes QuodSchemes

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
