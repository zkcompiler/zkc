module

public import Demonstrandum.Theory.Provider
public import Demonstrandum.Theory.Commitment.Notes

/-!
# Compiled interactions of providers, and the law of the prover's side

The trivial provider compiles an interaction to itself: its hearing is the interaction's with a
unit beside the transcript (`Provider.trivial_hearing`), and its decision is the interaction's,
whatever answers the queries, since no query has a label (`Provider.trivial_decision`), so the
compiled interaction accepts what the interaction accepts (`Provider.trivial_accepts`).

A table at commitments read at names through the handles (`AnswerTable.named`) answers a
decision at names as the table answers the decision asked of the handles by position
(`decideWith_answerFrom_named`). So the provider of a commitment package, which reads the
package's table so, compiles an interaction to the package's compiled interaction
(`Provider.ofPackage_hearing`, `Provider.ofPackage_decision`).

The law of the prover's side holds at the trivial provider (`Provider.trivial_opens`).

A compiled interaction hears at most what the interaction hears and what the opening phase
hears at the commitments of the handles heard, which are at most as many as the values heard
(`Provider.compile_heardAtMost`).
-/

namespace Demonstrandum

open OracleSpec OracleComp

variable {CoinType : Type} {Coin : CoinType → Type}

public section

/-- A computation over oracles with no query is a value. -/
theorem computation_eq_pure_of_isEmpty {ι : Type} {spec : OracleSpec.{0, 0} ι} [IsEmpty ι]
    {α : Type} (computation : OracleComp spec α) : ∃ value, computation = pure value := by
  match computation with
  | .pure value => exact ⟨value, rfl⟩
  | .liftBind asked _ => exact (IsEmpty.false asked).elim

/-- A computation over oracles with no query is simulated alike by every handler. -/
theorem simulateQ_eq_of_isEmpty {ι : Type} {spec : OracleSpec.{0, 0} ι} [IsEmpty ι]
    {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (handler other : QueryImpl spec m)
    (computation : OracleComp spec α) :
    simulateQ handler computation = simulateQ other computation := by
  obtain ⟨value, rfl⟩ := computation_eq_pure_of_isEmpty computation
  simp

instance {Position : Empty → Type} {Handle : Empty → Type} :
    IsEmpty ((label : Empty) × Handle label × Position label) :=
  ⟨fun entry => entry.1.elim⟩

section Trivial

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {Plain : Type} {Claim View Output : Type}

/-- **The trivial provider compiles the hearing of an interaction to itself**, with a unit
beside its transcript. -/
theorem Provider.trivial_hearing (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (claim : Claim) :
    ((Provider.trivial prim Plain CoinType Coin).compile most names).hearing claim =
      ((names.over Empty.elim).hearing claim).map fun transcript => (transcript, ()) := by
  simp only [Provider.compile, Provider.trivial, Hearing.reading, Hearing.map]
  exact (Hearing.map_eq_bind _ _).symm

/-- **The trivial provider compiles the decision of an interaction to itself**: the compiled
decision is the interaction's decision with its queries answered by any handler, as it asks
none. -/
theorem Provider.trivial_decision (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (claim : Claim) (transcript : View × Handles Empty Empty.elim)
    (handler : QueryImpl (Queries Empty Empty.elim Empty.elim Empty.elim)
      (OptionT (OracleComp prim))) :
    ((Provider.trivial prim Plain CoinType Coin).compile most names).decision claim
        (transcript, ()) =
      decideWith handler ((names.over Empty.elim).decision claim transcript) := by
  simp only [Provider.compile, Provider.trivial, pure_bind, NamedInteraction.over]
  obtain ⟨value, same⟩ := computation_eq_pure_of_isEmpty (names.decision claim transcript.1).run
  apply OptionT.ext
  simp [decideWith, same]

/-- So the compiled interaction, answered by any world of the primitive, accepts a transcript
with an output exactly where the interaction itself, with no query answered, accepts it. -/
theorem Provider.trivial_accepts (most : Empty → Nat)
    (names : NamedInteraction Plain Empty CoinType Coin Empty.elim Empty.elim Claim View Output)
    (answers : QueryImpl prim Id) (claim : Claim)
    (transcript : View × Handles Empty Empty.elim) (output : Output) :
    (((Provider.trivial prim Plain CoinType Coin).compile most names).answered answers).accepts
        claim (transcript, ()) output ↔
      ((names.over Empty.elim).answered ⟨fun asked => asked.1.elim⟩).accepts claim transcript
        output := by
  simp only [AskingInteraction.answered]
  rw [Provider.trivial_decision most names claim transcript ⟨fun asked => asked.1.elim⟩]
  obtain ⟨value, same⟩ :=
    computation_eq_pure_of_isEmpty ((names.over Empty.elim).decision claim transcript).run
  simp only [decideWith, OptionT.run_mk, same, simulateQ_pure, OptionT.run_pure, map_pure,
    Option.join_some]

/-- The law of the prover's side holds at the trivial provider: there is nothing to commit to
and nothing to open. -/
theorem Provider.trivial_opens [DecidableEq CoinType] :
    (Provider.trivial prim Plain CoinType Coin).Opens := by
  intro answers payloads most asked choose _ _
  exact ⟨(), [], (), rfl, rfl, fun label => label.elim, rfl, fun query _ _ _ => query.1.elim⟩

end Trivial

section Package

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Opening Claim View Output : Type}
  [DecidableEq Label]

/-- A table at commitments read at names through the handles answers a computation at names as
the table answers the computation asked of the handles by position: no query asks the primitive,
and a name that holds no commitment of the label asked is a refusal of both. -/
theorem simulateQ_tableAnswers_named (handles : Handles Label Com)
    (table : AnswerTable Label Com Position Reply) {Result : Type} :
    (computation : OracleComp (Queries Label (Name Label) Position Reply) (Option Result)) →
    (simulateQ (tableAnswers (AnswerTable.named handles table)) computation).join =
      (simulateQ (tableAnswers table)
        (Option.join <$> (simulateQ (byPosition handles) computation).run)).join := by
  intro computation
  induction computation using OracleComp.inductionOn with
  | pure value => simp
  | query_bind asked continuation same =>
    obtain ⟨label, name, position⟩ := asked
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM]
    rcases found : handles[name]? with _ | ⟨other, commitment⟩
    · have refused : (byPosition (Reply := Reply) handles) ⟨label, (name, position)⟩ = failure := by
        simp [byPosition, found]
      have nothing : (tableAnswers (AnswerTable.named handles table))
          ⟨label, (name, position)⟩ = none := by
        simp [tableAnswers, AnswerTable.named, found]
      rw [refused]
      simp [nothing]
    · by_cases sameLabel : other = label
      · subst sameLabel
        have asks : (byPosition (Reply := Reply) handles) ⟨other, (name, position)⟩ =
            OptionT.lift (liftM ((Queries Label Com Position Reply).query
              ⟨other, (commitment, position)⟩)) := by
          simp [byPosition, found]
        have answer : (tableAnswers (AnswerTable.named handles table))
            ⟨other, (name, position)⟩ = table other commitment position := by
          simp [tableAnswers, AnswerTable.named, found]
        rw [asks]
        simp only [OptionT.run_lift, map_bind, simulateQ_bind, simulateQ_spec_query]
        have answerOld : (tableAnswers table) ⟨other, (commitment, position)⟩ =
            table other commitment position := rfl
        rw [answer, answerOld]
        rcases table other commitment position with _ | reply
        · rfl
        · exact same reply
      · have refused :
            (byPosition (Reply := Reply) handles) ⟨label, (name, position)⟩ = failure := by
          simp [byPosition, found, sameLabel]
        have nothing : (tableAnswers (AnswerTable.named handles table))
            ⟨label, (name, position)⟩ = none := by
          simp [tableAnswers, AnswerTable.named, found, sameLabel]
        rw [refused]
        simp [nothing]

/-- **A table at commitments, read at names through the handles, decides as the table at the
commitments.** A decision at names answered from the table read through the handles is the
decision asked of the handles by position, answered from the table: the compiled decision of a
provider that reads a table at commitments so is the decision that the table at commitments
gave before tables were keyed by names. -/
theorem decideWith_answerFrom_named (handles : Handles Label Com)
    (table : AnswerTable Label Com Position Reply) {Result : Type}
    (decision : OptionT (OracleComp (Queries Label (Name Label) Position Reply)) Result) :
    decideWith (answerFrom (hash := prim) (AnswerTable.named handles table)) decision =
      decideWith (answerFrom (hash := prim) table) (decideWith (byPosition handles) decision) := by
  apply OptionT.ext
  simp only [decideWith, OptionT.run_mk]
  rw [simulateQ_answerFrom, simulateQ_answerFrom]
  simp only [OptionT.run_mk, map_pure]
  rw [simulateQ_tableAnswers_named handles table decision.run]

/-- **The provider of a commitment package compiles the hearing of an interaction as the
package does.** -/
theorem Provider.ofPackage_hearing
    (package : CommitmentPackage prim Plain Label Position Reply Com Payload Opening)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (Kept : Label → Type)
    (commit : (label : Label) → Payload label → OracleComp prim (Com label × Kept label))
    (opens : List ((label : Label) × Com label × Payload label × Kept label) →
      List ((label : Label) × Nat × Position label) → Plain) (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output) :
    ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).compile most names).hearing =
      (package.compile names).hearing := by
  funext claim
  simp only [Provider.compile, Provider.ofPackage, CommitmentPackage.compile, Hearing.reading,
    Hearing.map]
  congr 1
  funext transcript
  congr 1
  funext heard
  cases heard <;> rfl

/-- **The provider of a commitment package compiles the decision of an interaction as the
package does.** -/
theorem Provider.ofPackage_decision
    (package : CommitmentPackage prim Plain Label Position Reply Com Payload Opening)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (Kept : Label → Type)
    (commit : (label : Label) → Payload label → OracleComp prim (Com label × Kept label))
    (opens : List ((label : Label) × Com label × Payload label × Kept label) →
      List ((label : Label) × Nat × Position label) → Plain) (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (claim : Claim) (transcript : (View × Handles Label Com) × Plain) :
    ((Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
        opens).compile most names).decision claim transcript =
      (package.compile names).decision claim transcript := by
  simp only [Provider.compile, Provider.ofPackage, CommitmentPackage.compile]
  cases package.opening transcript.2 with
  | none => exact failure_bind _
  | some opening =>
    simp only [bind_map_left]
    refine bind_congr fun table => ?_
    exact decideWith_answerFrom_named transcript.1.2 table _

/-- The table of the trivial provider answers no label, so it answers within the handles. -/
theorem Provider.trivial_answersWithin :
    (Provider.trivial prim Plain CoinType Coin).AnswersWithin := by
  intro handles opened
  change AnswerTable.within handles <$> (pure fun label => label.elim) =
    (pure fun label => label.elim : OptionT (OracleComp prim) _)
  rw [map_pure]
  congr 1
  funext label
  exact label.elim

/-- **The tables of the provider of a commitment package answer within the handles**: each is
the package's table read through the handles. -/
theorem Provider.ofPackage_answersWithin
    (package : CommitmentPackage prim Plain Label Position Reply Com Payload Opening)
    (read : (label : Label) → Payload label → Position label → Reply label)
    (Kept : Label → Type)
    (commit : (label : Label) → Payload label → OracleComp prim (Com label × Kept label))
    (opens : List ((label : Label) × Com label × Payload label × Kept label) →
      List ((label : Label) × Nat × Position label) → Plain) :
    (Provider.ofPackage (CoinType := CoinType) (Coin := Coin) package read Kept commit
      opens).AnswersWithin := by
  intro handles opened
  change AnswerTable.within handles <$> (match package.opening opened with
    | none => failure
    | some opening => AnswerTable.named handles <$> package.check handles opening) =
    (match package.opening opened with
    | none => failure
    | some opening => AnswerTable.named handles <$> package.check handles opening)
  split
  · apply OptionT.ext
    simp
  · rw [Functor.map_map]
    simp only [AnswerTable.within_named]

end Package

section Heard

variable {ι : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Claim View Output : Type} [DecidableEq Label]

/-- **The values heard by a compiled interaction.** An interaction at names that hears at most
`count` values, compiled at a provider whose opening phase hears at most `later` values at the
commitments of at most `count` handles, hears at most `count + later` values. -/
theorem Provider.compile_heardAtMost
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (count later : Nat) (heard : ∀ claim, (names.hearing claim).heardAtMost count)
    (opening : ∀ handles : Handles Label Com, handles.length ≤ count →
      (P.opening handles most).heardAtMost later)
    (claim : Claim) :
    ((P.compile most names).hearing claim).heardAtMost (count + later) :=
  Hearing.heardAtMost_positioned_bind _ later (names.hearing claim) [] count (heard claim)
    fun _ handles below => Hearing.heardAtMost_map _ _ _
      (Hearing.heardAtMost_reading _ _ _ (opening handles (by simpa using below)))

end Heard

end

end Demonstrandum
