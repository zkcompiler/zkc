module

public import Demonstrandum.Theory.Provider
public import Demonstrandum.Theory.Commitment.Notes

/-!
# The compiled interaction of the trivial provider

The trivial provider compiles an interaction to itself: its hearing is the interaction's with a
unit beside the transcript (`Provider.trivial_hearing`), and its decision is the interaction's,
whatever answers the queries, since no query has a label (`Provider.trivial_decision`), so the
compiled interaction accepts what the interaction accepts (`Provider.trivial_accepts`).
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

end Trivial

end

end Demonstrandum
