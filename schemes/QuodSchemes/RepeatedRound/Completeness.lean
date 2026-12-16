module

public import QuodSchemes.RepeatedRound.Generated
public import QuodSchemes.RepeatedRound.Installation
public import QuodLibrary.Transport.Missing
public import QuodSchemes.RepeatedRound.Speaks
import Demonstrandum.Bridge.Coins

/-!
# A round repeated: completeness over the line

The scheme's goal of completeness follows from
`QuodLibrary.Transport.complete_of_line_missing` at every table of the line, every count of
rounds and every top value that a slot of one byte holds, at the registry of deployments of the
table's assembly where it reads the deployment with the line's reader, with the record of
completeness of the protocol computed from the record of one round, round by round
(`QuodSchemes.RepeatedRound.Loop.repeatedComplete`). The record carries to the interaction of the
two programs (`record`) because the hearer is the run of the protocol's public verifier
(`QuodSchemes.RepeatedRound.Generated.hearing_same`), and the decision accepts at least where the
protocol does: where the decision fold of the protocol gives a value, the decision gives it too
(`QuodSchemes.RepeatedRound.Generated.decision_answered`), so it does not reject (`accepts_more`).
A claim related to a value below the size is true, as the record of the protocol asks. The record
needs no law of the unit: at a true claim the check of a round gives true before it compares.

The other conditions of the line: the decision ends with a verdict at every transcript that the
hearer reaches, since it is checked and cannot stop (`decisive`); every value that the record's
prover says is a natural below the size, which reads back from its chunk (`readable`); the
speaking group's program says values and hears coins (`speaks`); and every coin of a path that
the hearer follows comes right after a value heard and is below the size (`hearer_permits`). A
slot decodes such a coin except where its byte, cut to the bits of the top value, is not below
the size (`missing`), so every coin of such a path decodes from a seed whose first slot does not
miss (`drawn`). A uniform slot misses with the share of the values of those bits not below the
size (`rare`, `miss`), none where the size is a power of two (`miss_pow`), which the line charges
at each query and each round (`stated`, `errorAt_complete`, which holds at every top value, as
the error reads the bit length of the top value); so the error of completeness is zero at every
size that is a power of two (`errorAt_complete_pow`). At the table of the scheme's assembly this
is the statement of the goal of completeness at every count and every top value that a slot
holds (`complete_holds`).

The program of the speaking group, read at the wire, passes the hearer and the decision with no
error at a related claim and witness (`speaker_passes`): it means the run of the protocol's
prover (`speaker_meaning`), which passes the protocol's detailed interaction
(`QuodSchemes.RepeatedRound.Speaks.repeated_speaks_detailed`). So against every chooser of coins
it returns with a path that ends the hearer at a transcript that the decision accepts
(`speaker_returns`). It rests on the two holes of projection, through which the program and the
two folds are read, and not on the tie below; the goal does not read it yet.

SKELETON: the tie of the speaking group's program to the prover of the protocol's record of
completeness at every count and top value (`speaker_ties`) is owed. The program that projection
gives of the speaking group at a count that is a variable is not computed; at naturals that are
numbers the kernel computes it, and the tests prove the tie there.
-/

namespace QuodSchemes.RepeatedRound.Completeness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol QuodSchemes.RepeatedRound.Generated
open QuodSchemes.RepeatedRound.Speaks

/- What projection gives is read through its equations and decided by the kernel; the
elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer decisionCode speakerCode

@[expose] public section

/-! ## The record over the two programs -/

variable {I : Interpretation vocabulary}

/-- The claim of a claim and a witness that the relation relates is true. -/
theorem holds_of_relates {count top : Nat} {stated : El I.carrier .bool}
    {known : El I.carrier (.bounded (challengeSize top))}
    (related : relates I relationR [count, top]
      [encode I.carrier .bool stated, encode I.carrier (.bounded (challengeSize top)) known]) :
    holdsWith top (encode I.carrier .bool stated) known := by
  obtain ⟨_, held⟩ := (Generated.related count top stated).mpr ⟨known, related⟩
  exact held

/-- **The decision accepts at least where the protocol does**: where the decision fold of the
protocol gives a value, so does the decision. -/
theorem accepts_more (count top : Nat) (stated : El I.carrier .bool)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (transcript : Val I.carrier)
    (result : Unit)
    (_ : ((((repeatedExport.interaction I (decode I.carrier) noAnswers [count, top]).acceptedWhere
      fun _ => True).comap (encode I.carrier .bool)).hearing stated).advance path =
        some (.done transcript))
    (accepted : (((repeatedExport.interaction I (decode I.carrier) noAnswers
      [count, top]).acceptedWhere fun _ => True).comap (encode I.carrier .bool)).accepts stated
        transcript result) :
    (valueInteraction I hearer decision [count, top] .bool).accepts stated transcript result := by
  obtain ⟨_, accepted, -⟩ := accepted
  have gives := (decision_answered count top _ _).trans accepted
  intro rejects
  rw [rejects, answeredBy_exit] at gives
  cases gives

/-- **The record of completeness of the scheme's two programs**, with no error, carried from the
record of the protocol, which is computed from the record of one round. -/
noncomputable def record [∀ type, SampleableType (CoinOf I type)] (count top : Nat) :
    Complete (valueInteraction I hearer decision [count, top] .bool) (fun _ _ => ())
      (fun stated known => relates I relationR [count, top]
        [encode I.carrier .bool stated, encode I.carrier (.bounded (challengeSize top)) known])
      (fun _ (_ : Unit) => True) 0 :=
  (((Loop.repeatedComplete noAnswers count top).acceptedWhere (check := fun _ => True)
      fun _ _ _ => trivial).comap (encode I.carrier .bool)).ofInside
    (Interaction.inside_of_more (hearing_same count top) (accepts_more count top))
    (Interaction.same_outputs (hearing_same count top))
    fun _ _ related => holds_of_relates related

/-! ## The conditions of the line -/

/-- The decision ends with a verdict at every transcript that the hearer reaches: it is checked
and cannot stop. -/
theorem decisive (count top : Nat) (stated : El I.carrier .bool)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (transcript : Val I.carrier)
    (reached : ((valueInteraction I hearer decision [count, top] .bool).hearing stated).advance
      path = some (.done transcript)) :
    EndsByVerdict (meaning I decision [count, top] [encode I.carrier .bool stated, transcript]) :=
  endsByVerdict_of_safe
    (meaning_safe I false decision decision_checked [count, top] _ decision_shape.1.symm
      (decision_reads reached))
    (meaning_neverStops I decision decision_stopFree [count, top] _)

/-- Every value that the record's prover says reads back from its chunk: it is a natural below
the size. -/
theorem readable [∀ type, SampleableType (CoinOf I type)] (count top : Nat)
    (stated : El I.carrier .bool) (known : El I.carrier (.bounded (challengeSize top)))
    (before : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (message : Val I.carrier)
    (said : (record count top).speak stated known before = some message) :
    ReadsBack (I := I) 0 message := by
  obtain ⟨value, rfl⟩ := Loop.repeatedComplete_says noAnswers count top _ known before message said
  exact readsBack_bounded 0 value.val

/-- The speaking group's program says values and hears coins, as its checked interface says. -/
theorem speaks (count top : Nat) (stated : El I.carrier .bool)
    (known : El I.carrier (.bounded (challengeSize top))) :
    Effects.Only [Core.send.key, Core.getCoin.key]
      (meaning I speaker [count, top, 0, 1]
        [encode I.carrier .bool stated, encode I.carrier (.bounded (challengeSize top)) known]) := by
  rw [← speaker_shape.2.2]
  exact Effects.of_checked I false speaker speaker_checked _ _

/-- A round hears before it draws, and draws one coin below the size. -/
theorem round_permits (top : Nat) (claim : Val I.carrier) :
    ((roundInteraction noAnswers top).hearing claim).permitsWithin (· = challengeCoin top) 1 0 := by
  rw [roundInteraction_heard]
  intro message
  change (match decode I.carrier (.bounded (challengeSize top)) message with
    | none => .reject
    | some value => .coin (challengeCoin top) fun drawn =>
      match passed top claim (.nat value.val) (.nat drawn.val) with
      | some _ => .done (.tuple [.nat value.val, .nat drawn.val])
      | none => .reject :
      Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)).permitsWithin
        (· = challengeCoin top) 1 1
  split
  · trivial
  · refine ⟨rfl, fun drawn => ?_⟩
    beta_reduce
    split <;> trivial

/-- The hearer hears before it draws, and draws coins below the size one to a block: it is in step
with the rounds of the round, each of which does. -/
theorem hearer_permits (count top : Nat) (stated : El I.carrier .bool) :
    ((valueInteraction I hearer decision [count, top] .bool).hearing stated).permitsWithin
      (· = challengeCoin top) 1 0 := by
  rw [hearing_same]
  refine ((Loop.repeated_agree _ noAnswers count top).1 _).permitsWithin ?_
  have rounds : ((Loop.roundsPart (decode I.carrier) noAnswers count top).hearing
      (encode I.carrier .bool stated)).permitsWithin (· = challengeCoin top) 1 0 := by
    unfold Loop.roundsPart
    rw [calledRounds_eq]
    exact Interaction.iterate_permitsWithin
      (fun _ (held : Val I.carrier × Val I.carrier) =>
        ((Exported.interaction_agree_detailed (decode I.carrier) noAnswers roundExport
          [top]).2 held.2).permitsWithin (round_permits top held.2)) count 0 _
  exact Hearing.permitsWithin_bind
    (fun _ => Hearing.permitsWithin_map _ (Hearing.done (Val.tuple [])) trivial) _
    (Hearing.permitsWithin_bind
      (fun _ => Hearing.permitsWithin_map _ (Hearing.done ()) trivial) _ rounds)

/-- That a seed misses a challenge: the first slot of its one block does not decode as a value
below the size. -/
def missing (I : Interpretation vocabulary) (top : Nat) (seed : Seed 1 1) : Prop :=
  lineDraw I 1 1 0 (challengeCoin top) seed = none

/-- The share of the values of the bits of the top value that are not below the size: what a
slot misses where the top value fits a slot, and the error's share at every top value. -/
noncomputable def miss (top : Nat) : ENNReal :=
  ((2 ^ bitLength top - challengeSize top : Nat) : ENNReal) / ((2 ^ bitLength top : Nat) : ENNReal)

/-- Every coin of a path that the hearer follows to an end decodes from a seed that does not miss,
at its index in its block: a coin below the size, right after a value heard. -/
theorem drawn (count top : Nat) (stated : El I.carrier .bool)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (transcript : Val I.carrier)
    (reached : ((valueInteraction I hearer decision [count, top] .bool).hearing stated).advance
      path = some (.done transcript))
    (before : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I))
    (type : CoinTypeOf vocabulary) (value : CoinOf I type)
    (rest : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I))
    (split : path = before ++ .coin type value :: rest) (seed : Seed 1 1)
    (hits : ¬ missing I top seed) :
    (lineDraw I 1 1 (Path.coinsSince before) type seed).isSome = true := by
  subst split
  obtain ⟨rfl, below⟩ := Hearing.permitsWithin_path (hearer_permits count top stated)
    (Nat.zero_le _) reached
  rw [show Path.coinsSince before = 0 by omega]
  exact Option.isSome_iff_ne_none.mpr hits

/-- **A uniform seed misses a challenge with the share `miss`**, where the top value fits a slot
of one byte: the first slot of the seed is a uniform slot, which misses with the share of the
values of the bits of the top value not below the size. -/
theorem rare (I : Interpretation vocabulary) {top : Nat} (fits : (bitLength top + 7) / 8 ≤ 1) :
    Pr{let seed ← $ᵗ (Seed 1 1)}[missing I top seed] = miss top := by
  have sized : challengeSize top - 1 = top := by
    rw [challengeSize_eq, Nat.add_sub_cancel]
  have fitting : (bitLength (challengeSize top - 1) + 7) / 8 ≤ 1 := by
    rw [sized]
    exact fits
  have missed := (slotDraw_miss (Fin 1 → Fin 256) 1 (slotCoin I 1) (index := 0) Nat.one_pos
    (challengeCoin top)).trans (slotMiss_bounded I 1 (challengeSize top) (challengeSize_pos top)
      fitting)
  rw [sized] at missed
  exact missed

/-- The error of the goal of completeness at a count of rounds, a top value and a budget: the
queries of the hash and the rounds, each at the share of a miss. -/
theorem errorAt_complete (count top : Nat) (budget : Budget) :
    errorAt [count, top] budget [] complete.error =
      some (((budget queries + count : Nat) : ENNReal) * miss top) := by
  rw [miss, challengeSize_eq]
  simp [complete, sizeExpression, errorAt, ratioTerms, NatExpr.eval?, queries,
    lt_two_pow_bitLength top]

/-- The error of the goal at every budget is what the misses of the slots give: the queries of
the hash and the rounds, each at the share of a miss. -/
theorem stated (count top : Nat) (budget : Budget) :
    ∃ bound, errorAt [count, top] budget [] complete.error = some bound ∧
      ((budget queries + count : Nat) : ENNReal) * miss top ≤ bound :=
  ⟨_, errorAt_complete count top budget, le_rfl⟩

/-- One less than a power of two has as many bits as the exponent. -/
theorem bitLength_pow_sub_one (exponent : Nat) : bitLength (2 ^ exponent - 1) = exponent := by
  rcases Nat.eq_zero_or_pos exponent with zero | positive
  · subst zero
    decide
  have large : 2 ≤ 2 ^ exponent := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ exponent := Nat.pow_le_pow_right (by norm_num) positive
  have above := lt_two_pow_bitLength (2 ^ exponent - 1)
  have below := two_pow_bitLength_le (value := 2 ^ exponent - 1) (by omega)
  have atLeast : exponent ≤ bitLength (2 ^ exponent - 1) := by
    by_contra fewer
    have smaller : 2 ^ bitLength (2 ^ exponent - 1) ≤ 2 ^ (exponent - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have twice : 2 ^ exponent = 2 ^ (exponent - 1) * 2 := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel positive]
    omega
  have atMost : bitLength (2 ^ exponent - 1) ≤ exponent := by
    by_contra more
    have larger : 2 ^ exponent ≤ 2 ^ (bitLength (2 ^ exponent - 1) - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

/-- Where the size is a power of two, the bits of the top value hold exactly the values below
the size, and a slot misses no challenge. -/
theorem miss_pow (exponent : Nat) : miss (2 ^ exponent - 1) = 0 := by
  rw [miss, bitLength_pow_sub_one, challengeSize_eq, Nat.sub_add_cancel Nat.one_le_two_pow,
    Nat.sub_self]
  simp

/-- **The error of completeness is zero at every size that is a power of two**, at every count
of rounds and every budget. -/
theorem errorAt_complete_pow (count exponent : Nat) (budget : Budget) :
    errorAt [count, 2 ^ exponent - 1] budget [] complete.error = some 0 := by
  rw [errorAt_complete, miss_pow, mul_zero]

set_option warn.sorry false in
/-- **The tie of the speaking group's program to the record's prover**, at every count of rounds
and top value: at a claim and a value below the size that the relation relates, against every
chooser of coins, wherever the hearing with the prover of the protocol's record of completeness
(`QuodSchemes.RepeatedRound.Loop.repeatedComplete`, composed from the round's record at each
round of the loop) ends, the program that projection gives of the
speaking group, at the count, the top value and the addresses of the two roles, ends having said
that run's path. Its path is a round's at each round: the value said, and the coin heard.

HOLE(repeated.speaks): the program that projection gives of the speaking group at naturals that
are variables, run against a chooser of coins, is a loop of the count's rounds, each saying the
prover's value below the size and hearing one coin below the size, which is what the prover of
the protocol's record says in each round: an induction over the rounds with the steps of the
interpreter at the loop, or the run of the speaking group in closed form over the tie of a
program to the run of its group (`Quod.Datum.ResolvedDescription.program_run`). -/
theorem speaker_ties [∀ type, SampleableType (CoinOf I type)] (count top : Nat)
    (stated : El I.carrier .bool) (known : El I.carrier (.bounded (challengeSize top)))
    (related : relates I relationR [count, top]
      [encode I.carrier .bool stated, encode I.carrier (.bounded (challengeSize top)) known]) :
    SpeaksAs I
      (meaning I speaker [count, top, 0, 1]
        [encode I.carrier .bool stated, encode I.carrier (.bounded (challengeSize top)) known])
      ((valueInteraction I hearer decision [count, top] .bool).hearing stated)
      ((Loop.repeatedComplete noAnswers count top).speak (encode I.carrier .bool stated)
        known) := by
  sorry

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
  refine ⟨rfl, fun rejects => ?_⟩
  have gives := (decision_answered count top _ _).trans accepted
  rw [held] at rejects
  rw [rejects, answeredBy_exit] at gives
  cases gives

/-- Against every chooser of coins, the program of the scheme's speaking group returns, and the
path that it said ends the hearer at a transcript that the decision accepts. -/
theorem speaker_returns [∀ type, SampleableType (CoinOf I type)] (count top : Nat)
    (stated : El I.carrier .bool) (known : El I.carrier (.bounded (challengeSize top)))
    (related : relates I relationR [count, top]
      [encode I.carrier .bool stated, encode I.carrier (.bounded (challengeSize top)) known])
    (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type) :
    ∃ result path transcript,
      (simulateQ (chooserSpeaker I choose) (meaning I speaker [count, top, 0, 1]
        [encode I.carrier .bool stated,
          encode I.carrier (.bounded (challengeSize top)) known])).run [] =
        pure (result, path) ∧
      ((valueInteraction I hearer decision [count, top] .bool).hearing stated).advance path =
        some (.done transcript) ∧
      (wireOf result = transcript ∧
        (valueInteraction I hearer decision [count, top] .bool).accepts stated transcript ()) :=
  chooser_returns (speaker_passes _ count top stated known related) choose

/-! ## The goal -/

/-- **The goal of completeness of the repeated round**, at every table of the line with one slot
of one byte, whose charge is the class of the queries, at the registry of deployments of its
assembly, at every count of rounds and at every top value whose bits fit the slot: the honest
run of the generated prover and verifier rejects a true claim only where a slot misses a
challenge, at most at the queries of the hash and the rounds, each with the share
`(2 ^ bits - size) / 2 ^ bits` at the bit length `bits` of the top value. -/
theorem completeHolds (a : OracleTable vocabulary ByteArray (Seed 1 1))
    (found : vocabulary.operationInScope? (hash 1 1).key = some (hash 1 1))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true)
    (supplied : entry a.library.carrier 1 1 ∈ a.library.units)
    (read : a.assembly.deployments.reader? (lineDeployment purpose 0 1 1) =
      some (lineReader 1 1))
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (charged : a.charge = queries) (count : Nat) {top : Nat}
    (fits : (bitLength top + 7) / 8 ≤ 1) :
    GoalStatement a.assembly.deployments a.model (scheme count top) ⟨1, Nat.one_lt_two⟩ :=
  complete_of_line_missing a found line installed supplied (scheme count top) ⟨1, Nat.one_lt_two⟩
    rfl rfl rfl purpose 0 rfl read rfl rfl rfl (heard count top) (decided count top)
    (spoke count top) speaker_shape.2.1 (proverInputs count top read) rfl (only count top)
    decision_keys (speaks count top) (record count top) (readable count top)
    (speaker_ties count top) (decisive count top) count (atMost count top)
    (missing a.model.interpretation top) (miss top) (rare a.model.interpretation fits).le
    (drawn count top) (fun budget => by rw [charged]; exact stated count top budget)

/-- **The statement of the goal of completeness of the repeated round** at every count of rounds
and every top value whose bits fit the line's slot of one byte, at the scheme's assembly: the
honest run of the generated prover and verifier rejects a true claim only where a slot misses a
challenge, at most at the queries of the hash and the rounds, each with the share
`(2 ^ bits - size) / 2 ^ bits` at the bit length `bits` of the top value. -/
theorem complete_holds (count : Nat) {top : Nat} (fits : (bitLength top + 7) / 8 ≤ 1) :
    statement request count top ⟨1, Nat.one_lt_two⟩ := by
  refine (statement_iff request count fits _).mpr ⟨rfl, covered_complete count top, ?_⟩
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := sampling.uniform
  exact completeHolds table found rfl assembly_valid (List.mem_singleton_self _) read rfl count
    fits

end

end QuodSchemes.RepeatedRound.Completeness
