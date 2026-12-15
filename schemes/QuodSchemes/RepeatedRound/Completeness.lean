module

public import QuodSchemes.RepeatedRound.Generated
public import QuodSchemes.RepeatedRound.Installation
public import QuodLibrary.Transport.Complete
import Demonstrandum.Bridge.Coins

/-!
# A round repeated: completeness over the line

The scheme's goal of completeness follows from `QuodLibrary.Transport.complete_of_line` at every
table of the line and every count of rounds, at the registry of deployments of the table's
assembly where it reads the deployment with the line's reader, with the record of completeness of
the loop computed from the record of one round
(`QuodSchemes.RepeatedRound.Protocol.loopComplete`). The record carries to the interaction of the
two programs (`record`) because the hearer is the fold of the loop's hearer
(`QuodSchemes.RepeatedRound.Generated.hearing_same`), and the decision accepts at least where the
loop does: where the rounds accept a true last claim, the decision fold of the loop gives a value
(`QuodSchemes.RepeatedRound.Protocol.repeated_gives`), which the decision gives too
(`QuodSchemes.RepeatedRound.Generated.decision_answered`), so it does not reject (`accepts_more`).
A claim related to a bit is true, as the record of the loop asks.

The other conditions of the line: the decision ends with a verdict at every transcript that the
hearer reaches, since it is checked and cannot stop (`decisive`); every value that the record's
prover says is a Boolean, which reads back from its chunk (`readable`); the speaking group's
program says values and hears coins (`speaks`); and every coin of a path that the hearer follows
comes right after a value heard and is a Boolean, which every slot of one byte decodes, so the
line misses no coin (`drawn`). At the table of the scheme's assembly this is the statement of the
goal of completeness at every count (`complete_holds`).

SKELETON: the tie of the speaking group's program to the record's prover at every count
(`speaker_ties`) is owed. The program that projection gives of the speaking group at a count
that is a variable is not computed, as the hearer that projection gives is not
(`Demonstrandum.Source.hearing_code`); at a count that is a number the kernel computes it, and the
tests prove the tie there.
-/

namespace QuodSchemes.RepeatedRound.Completeness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol QuodSchemes.RepeatedRound.Generated

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] hearerCode decisionCode speakerCode

@[expose] public section

/-! ## The record over the two programs -/

variable {I : Interpretation vocabulary}

/-- The claim of a claim and a witness that the relation relates is true. -/
theorem holds_of_relates {count : Nat} {stated known : El I.carrier .bool}
    (related : relates I relationR [count]
      [encode I.carrier .bool stated, encode I.carrier .bool known]) :
    holdsWith (encode I.carrier .bool stated) known := by
  obtain ⟨_, held⟩ := (Generated.related count stated).mpr ⟨known, related⟩
  exact held

/-- **The decision accepts at least where the loop does**, at a transcript that the hearing
reaches: the rounds accept a true last claim there, so the decision fold of the loop gives a
value, and so does the decision. -/
theorem accepts_more (count : Nat) (stated : El I.carrier .bool)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (transcript : Val I.carrier)
    (result : Unit)
    (reached : (((loopInteraction noAnswers count).comap (encode I.carrier .bool)).hearing
      stated).advance path = some (.done transcript))
    (accepted : ((loopInteraction noAnswers count).comap (encode I.carrier .bool)).accepts stated
      transcript result) :
    (valueInteraction I hearer decision [count] .bool).accepts stated transcript result := by
  obtain ⟨heard, rfl⟩ := reached_bound reached
  obtain ⟨last, accepted, _, held⟩ := accepted
  change (rounds noAnswers count).accepts _ (unbound count (bound count heard)) last at accepted
  rw [unbound_bound] at accepted
  have folded := rounds_accepts noAnswers accepted
  rw [show last = .bool true from held] at folded
  have gives := (decision_answered count _ _).trans (repeated_gives noAnswers folded)
  intro rejects
  rw [rejects, answeredBy_exit] at gives
  cases gives

/-- **The record of completeness of the scheme's two programs**, with no error, carried from the
record of the loop, which is computed from the record of one round. -/
noncomputable def record [∀ type, SampleableType (CoinOf I type)] (count : Nat) :
    Complete (valueInteraction I hearer decision [count] .bool) (fun _ _ => ())
      (fun stated known => relates I relationR [count]
        [encode I.carrier .bool stated, encode I.carrier .bool known])
      (fun _ (_ : Unit) => True) 0 :=
  ((loopComplete noAnswers count).comap (encode I.carrier .bool)).ofMore (hearing_same count)
    (accepts_more count) fun _ _ related => holds_of_relates related

/-! ## The conditions of the line -/

/-- The decision ends with a verdict at every transcript that the hearer reaches: it is checked
and cannot stop. -/
theorem decisive (count : Nat) (stated : El I.carrier .bool)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (transcript : Val I.carrier)
    (reached : ((valueInteraction I hearer decision [count] .bool).hearing stated).advance path =
      some (.done transcript)) :
    EndsByVerdict (meaning I decision [count] [encode I.carrier .bool stated, transcript]) :=
  endsByVerdict_of_safe
    (meaning_safe I false decision decision_checked [count] _ decision_shape.1.symm
      (decision_reads reached))
    (meaning_neverStops I false decision decision_checked decision_stopFree [count] _
      decision_shape.1.symm (decision_reads reached))

/-- Every value that the record's prover says reads back from its chunk: it is a Boolean. -/
theorem readable [∀ type, SampleableType (CoinOf I type)] (count : Nat)
    (stated known : El I.carrier .bool) (before : Path (Val I.carrier) (CoinTypeOf vocabulary)
      (CoinOf I)) (message : Val I.carrier)
    (said : (record count).speak stated known before = some message) :
    ReadsBack (I := I) 0 message := by
  obtain ⟨bit, rfl⟩ := loopComplete_says noAnswers count _ known before message said
  exact readsBack_bool 0 bit

/-- The speaking group's program says values and hears coins, as its checked interface says. -/
theorem speaks (count : Nat) (stated known : El I.carrier .bool) :
    Effects.Only [Core.send.key, Core.getCoin.key]
      (meaning I speaker [count, 0, 1]
        [encode I.carrier .bool stated, encode I.carrier .bool known]) := by
  rw [← speaker_shape.2.2]
  exact Effects.of_checked I false speaker speaker_checked _ _

/-- A round hears before it draws, and draws one Boolean coin. -/
theorem round_permits (claim : Val I.carrier) :
    ((roundInteraction noAnswers).hearing claim).permitsWithin (· = boolCoin) 1 0 := by
  rw [roundInteraction_hearing]
  intro message
  change (match decode I.carrier .bool message with
    | none => .reject
    | some bit => .coin boolCoin fun drawn => .done (.tuple [.bool bit, .bool drawn]) :
      Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)).permitsWithin
        (· = boolCoin) 1 1
  split
  · trivial
  · exact ⟨rfl, fun _ => trivial⟩

/-- The hearer hears before it draws, and draws Boolean coins one to a block. -/
theorem hearer_permits (count : Nat) (stated : El I.carrier .bool) :
    ((valueInteraction I hearer decision [count] .bool).hearing stated).permitsWithin
      (· = boolCoin) 1 0 := by
  rw [hearing_same]
  exact Hearing.permitsWithin_map _ _
    (Interaction.iterate_permitsWithin (fun _ claim => round_permits claim) count 0 _)

/-- A Boolean coin decodes from every slot of one byte, at the first index of a block: the
parity of the byte. -/
theorem bool_drawn (seed : Seed 1 1) : (lineDraw I 1 1 0 boolCoin seed).isSome = true := rfl

/-- Every coin of a path that the hearer follows to an end is one that every slot decodes, at its
index in its block: a Boolean, right after a value heard. -/
theorem drawn (count : Nat) (stated : El I.carrier .bool)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (transcript : Val I.carrier)
    (reached : ((valueInteraction I hearer decision [count] .bool).hearing stated).advance path =
      some (.done transcript))
    (before : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I))
    (type : CoinTypeOf vocabulary) (value : CoinOf I type)
    (rest : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I))
    (split : path = before ++ .coin type value :: rest) (seed : Seed 1 1) :
    (lineDraw I 1 1 (Path.coinsSince before) type seed).isSome = true := by
  subst split
  obtain ⟨rfl, below⟩ := Hearing.permitsWithin_path (hearer_permits count stated)
    (Nat.zero_le _) reached
  rw [show Path.coinsSince before = 0 by omega]
  exact bool_drawn seed

set_option warn.sorry false in
/-- **The tie of the speaking group's program to the record's prover**, at every count of rounds:
at a claim and a bit that the relation relates, against every chooser of coins, wherever the
hearing with the record's prover ends, the program that projection gives of the speaking group,
at the count and the addresses of the two roles, ends having said that run's path. Its path is a
round's at each round: the bit said, and the coin heard.

HOLE(repeated.speaks): the program that projection gives of the speaking group at a count that
is a variable, run against a chooser of coins, is a loop of the count's rounds, each saying the
prover's bit and hearing one Boolean coin: an induction over the rounds with the steps of the
interpreter at the loop, as the hearer's tie to the fold of its hearer
(`Demonstrandum.Source.hearing_code`) is owed. -/
theorem speaker_ties [∀ type, SampleableType (CoinOf I type)] (count : Nat)
    (stated known : El I.carrier .bool)
    (related : relates I relationR [count]
      [encode I.carrier .bool stated, encode I.carrier .bool known]) :
    SpeaksAs I
      (meaning I speaker [count, 0, 1]
        [encode I.carrier .bool stated, encode I.carrier .bool known])
      ((valueInteraction I hearer decision [count] .bool).hearing stated)
      ((loopComplete noAnswers count).speak (encode I.carrier .bool stated) known) := by
  sorry

/-! ## The goal -/

/-- The error of the goal of completeness has a value at every budget: zero. -/
theorem stated (count : Nat) (budget : Budget) :
    ∃ bound, errorAt [count] budget [] complete.error = some bound :=
  ⟨0, by simp [complete, errorAt, ratioTerms, NatExpr.eval?]⟩

/-- **The goal of completeness of the repeated round**, at every table of the line with one slot
of one byte, at the registry of deployments of its assembly, and at every count of rounds: the
honest run of the generated prover and verifier accepts every true claim, with no error. -/
theorem completeHolds (a : OracleTable vocabulary ByteArray (Seed 1 1))
    (found : vocabulary.operationInScope? (hash 1 1).key = some (hash 1 1))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true)
    (supplied : entry a.library.carrier 1 1 ∈ a.library.units)
    (read : a.assembly.deployments.reader? (lineDeployment purpose 0 1 1) =
      some (lineReader 1 1))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)] (count : Nat) :
    GoalStatement a.assembly.deployments a.model (scheme count) ⟨1, Nat.one_lt_two⟩ :=
  complete_of_line a found line installed supplied (scheme count) ⟨1, Nat.one_lt_two⟩ rfl rfl rfl
    purpose 0 rfl read rfl rfl rfl (heard count) (decided count) (spoke count) speaker_shape.2.1
    (proverInputs count read) rfl (only count) decision_keys (speaks count) (record count)
    (readable count) (speaker_ties count) (decisive count) (drawn count) (stated count)

/-- **The statement of the goal of completeness of the repeated round** at every count of rounds,
at the scheme's assembly: the honest run of the generated prover and verifier accepts every true
claim, with no error. -/
theorem complete_holds (count : Nat) : statement request count ⟨1, Nat.one_lt_two⟩ := by
  refine (statement_iff request count _).mpr ⟨rfl, covered_complete count, ?_⟩
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := sampling.uniform
  exact completeHolds table found rfl assembly_valid (List.mem_singleton_self _) read count

end

end QuodSchemes.RepeatedRound.Completeness
