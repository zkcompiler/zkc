module

public import QuodSchemes.RepeatedRound.Generated
public import QuodSchemes.RepeatedRound.Installation
public import QuodLibrary.Transport.Complete
public import QuodSchemes.RepeatedRound.Speaks
import Demonstrandum.Bridge.World.Coins

/-!
# A round repeated: completeness over the line

The scheme's goal of completeness follows from `QuodLibrary.Transport.complete_of_line` at every
table of the line, every count of rounds and every top value that a slot of one byte reduces to, at
the registry of deployments of the table's assembly where it reads the deployment with the line's
reader, from a bound on the program of its speaking group: read at the wire, the program fails the
hearer and the decision with no chance at a related claim and witness (`speaker_passes`). The
program means the run of the protocol's prover (`speaker_meaning`), which passes the protocol's
detailed interaction round by round (`QuodSchemes.RepeatedRound.Speaks.repeated_speaks_detailed`);
the hearer is the run of the protocol's public verifier
(`QuodSchemes.RepeatedRound.Generated.hearing_same`); and where the decision fold of the protocol
gives a value, the decision gives it too (`QuodSchemes.RepeatedRound.Generated.decision_answered`),
and a decision that performs nothing returns the value that it gives. A claim related to a value
below the size is true (`holds_of_relates`). At a true claim the check of a round gives true
before it compares.

The other conditions of the line: every value that the hearer hears on the way to an end is a
natural below the size, which reads back from its chunk (`readable`, from the protocol's tally of
the types heard); the speaking group's program says values and hears coins, by the keys of its
interface (`lineProved`, `QuodLibrary.Transport.LineProved.speaks`); and every coin of a path that
the hearer follows is the one coin of its block and is below the size, a type that a slot of one
byte gives a coin of at every byte where it reduces to the size (`permitted`, from the protocol's
tally of coins). So the line adds no error, and the error of completeness is zero
(`errorAt_complete`). At the table of the scheme's assembly this is the statement of the goal of
completeness at every count and every top value that a slot reduces to (`complete_holds`).

The goal rests on no hole: the tie of the decision that projection gives to the decision's
fold, through which the decision is read, and the tie of the program of the speaking group to
its run, through which the program and the hearing are read, are proved.
-/

namespace QuodSchemes.RepeatedRound.Completeness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol QuodSchemes.RepeatedRound.Generated
open QuodSchemes.RepeatedRound.Speaks

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer decisionCode speakerCode

@[expose] public section

/-! ## A related claim -/

variable {I : Interpretation vocabulary}

/-- The claim of a claim and a witness that the relation relates is true. -/
theorem holds_of_relates {count top : Nat} {stated : El I.carrier .bool}
    {known : El I.carrier (.bounded (challengeSize top))}
    (related : relates I relationR [count, top]
      [encode I.carrier .bool stated, encode I.carrier (.bounded (challengeSize top)) known]) :
    holdsWith top (encode I.carrier .bool stated) known := by
  obtain ⟨_, held⟩ := (Generated.related count top stated).mpr ⟨known, related⟩
  exact held

/-! ## The conditions of the line -/

/-- **Every value that the hearer hears on the way to an end reads back from its chunk**, at
every count and top value: it is a natural below the size. -/
theorem readable (count top : Nat) (stated : El I.carrier .bool) :
    ((valueInteraction I hearer decision [count, top] .bool).hearing stated).HearsOnly
      (ReadsBack (I := I) 0) :=
  (stageHears count top).readable 0 (Loop.types_tally count top rfl) _

/-- **The line's slots permit the hearer** at every top value that a slot of one byte reduces
to: a block holds one coin, below the size. -/
theorem permitted (count : Nat) {top : Nat} (fits : reduces 1 (challengeSize top) = true)
    (stated : El I.carrier .bool) :
    ((valueInteraction I hearer decision [count, top] .bool).hearing stated).permits
      (fun type => slotSupports I 1 type = true) 1 :=
  (stageHears count top).permits (ok := coinReduces I.ranks.sizes 1) _
    (Loop.coins_tally count top fits) _

/-- The error of the goal of completeness is zero at every count of rounds, top value and
budget. -/
theorem errorAt_complete (count top : Nat) (budget : Budget) :
    errorAt [count, top] budget [] complete.error = some 0 := by
  simp [complete, errorAt, ratioTerms, NatExpr.eval?]

/-! ## The speaking group's program against the hearer -/

/-- The code of the speaking group is linked. -/
theorem speakerCode_linked : speakerCode.linked vocabulary = true := by decide +kernel

/-- The program of the scheme's speaking group means the run of the protocol's prover. -/
theorem speaker_meaning (given : List Nat) (values : List (Val I.carrier)) :
    meaning I speaker given values = repeatedLinked.run I [0] given values :=
  (congrFun (congrFun (meaning_restrict_of_linked (I := I) speakerCode speakerCode_linked) given)
    values).trans (ResolvedDescription.program_run (I := I) speakerCode_projected given values)

/-- **The program of the scheme's speaking group passes the scheme's hearer and decision**, with
no error, at every count and top value, at a claim and a witness that the relation relates. -/
theorem speaker_passes [∀ type, SampleableType (CoinOf I type)]
    (answer : QueryImpl (signature I) (OptionT ProbComp)) (count top : Nat)
    (stated : El I.carrier .bool) (known : El I.carrier (.bounded (challengeSize top)))
    (related : relates I relationR [count, top]
      [encode I.carrier .bool stated, encode I.carrier (.bounded (challengeSize top)) known]) :
    FailsAtMost answer uniformly
      ((valueInteraction I hearer decision [count, top] .bool).hearing stated)
      (simulateQ (classify I) (meaning I speaker [count, top, 0, 1]
        [encode I.carrier .bool stated, encode I.carrier (.bounded (challengeSize top)) known]))
      (fun transcript mine => wireOf mine = transcript ∧
        (valueInteraction I hearer decision [count, top] .bool).accepts stated transcript ())
      0 := by
  have held : encode I.carrier .bool stated = .bool true := holds_of_relates related
  rw [hearing_same, speaker_meaning]
  change FailsAtMost answer uniformly
    (publicHearing I (decode I.carrier) repeatedLinked [count, top] (encode I.carrier .bool stated))
    _ _ _
  rw [publicHearing_eq, held]
  refine ((repeated_speaks_detailed answer noAnswers count top known).map wireOf).mono ?_ le_rfl
  rintro - transcript mine - ⟨packet, rfl, rfl, result, accepted⟩
  refine ⟨rfl, result, ?_⟩
  have gives := (decision_answered count top _ _).trans accepted
  rw [held]
  exact returns_of_answeredBy (decision_only count top _ _) gives

/-! ## The goal -/

/-- **The repeated round deployed over the line with its prover**: its speaking group's program,
of the claim and the prover's value below the size, says values and hears coins, and the
calling convention of the prover is the games'. -/
theorem lineProved (a : OracleTable vocabulary ByteArray (Seed 1 1)) (installed : LineTable a)
    (read : a.assembly.deployments.reader? (lineDeployment purpose 0 1 1) =
      some (lineReader 1 1)) (count top : Nat) :
    LineProved a (scheme count top) purpose 0 repeatedLinked hearer decision speaker .bool
      (challenge 1) .bool (.bounded (challengeSize top)) :=
  ⟨lineDeployed a installed read count top, spoke count top, speaker_shape.2.1,
    proverInputs count top read, by rw [speaker_shape.2.2]; decide⟩

/-- **The goal of completeness of the repeated round**, at every table of one slot of one byte
in which the line's unit is installed, at the registry of deployments of its assembly, at every
count of rounds and at
every top value that the slot reduces to: the honest run of the generated prover and verifier
accepts a true claim. -/
theorem completeHolds (a : OracleTable vocabulary ByteArray (Seed 1 1))
    (installed : LineTable a)
    (read : a.assembly.deployments.reader? (lineDeployment purpose 0 1 1) =
      some (lineReader 1 1))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (count : Nat) {top : Nat} (fits : reduces 1 (challengeSize top) = true) :
    GoalStatement a.assembly.deployments a.model (scheme count top) ⟨1, Nat.one_lt_two⟩ :=
  complete_of_line a (scheme count top) ⟨1, Nat.one_lt_two⟩ rfl rfl rfl
    (lineProved a installed read count top)
    (fun stated known related tape => by
      rw [(lineProved a installed read count top).unsampled
        (by rw [speaker_shape.2.2]; decide)]
      exact (speaker_passes _ count top stated known related).mono
        (fun _ _ _ _ both => both.2) le_rfl)
    (readable count top) (permitted count fits)
    (fun budget => ⟨_, errorAt_complete count top budget⟩)

/-- **The statement of the goal of completeness of the repeated round** at every count of rounds
and every top value that the line's slot of one byte reduces to, at the scheme's assembly: the
honest run of the generated prover and verifier accepts a true claim. -/
theorem complete_holds (count : Nat) {top : Nat} (fits : reduces 1 (challengeSize top) = true) :
    statement request count top ⟨1, Nat.one_lt_two⟩ := by
  refine (statement_iff request count fits _).mpr ⟨rfl, covered_complete count top, ?_⟩
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := sampling.uniform
  exact completeHolds table table_installed read count fits

end

end QuodSchemes.RepeatedRound.Completeness
