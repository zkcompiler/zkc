module

public import QuodSchemes.RepeatedRound.Protocol

/-!
# Targets over the actual interaction of one exported round

The first two targets fix the maps and entire error functions. The last target gives only a
bound. The count includes the empty run, and the starting index and two sizes vary independently.
These statements concern ideal interactions. They imply no deployment or speaker identity.
-/

namespace QuodProofsTests.Application.Rounds

open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol
open Demonstrandum Demonstrandum.Source Quod.Datum OracleSpec OracleComp

@[expose] public section

abbrev back (I : Interpretation vocabulary) :=
  Backward.unitTo (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier)
    (Val I.carrier)

/-- The second interaction runs on the output of the first. -/
def two : Prop :=
  ∀ {I : Interpretation vocabulary} [∀ type, SampleableType (CoinOf I type)],
    SameBytes I → ∀ (answers : QueryImpl (Asks I) Id) (a b : Nat),
      Nonempty (RoundByRound
        ((roundInteraction answers a).seq (roundOutput answers a) (roundInteraction answers b))
        holdsTrue holdsTrue (Backward.seq (roundInteraction answers a) (roundOutput answers a)
          (back I) (back I))
        ((roundInteraction answers a).seqError (roundOutput answers a) (roundInteraction answers b)
          (fun _ _ => 1 / (challengeSize a : ENNReal))
          (fun _ _ => 1 / (challengeSize b : ENNReal))))

/-- A single record of a round should suffice at every count and starting index. -/
def many : Prop :=
  ∀ {I : Interpretation vocabulary} [∀ type, SampleableType (CoinOf I type)],
    SameBytes I → ∀ (answers : QueryImpl (Asks I) Id) (top count start : Nat),
      Nonempty (RoundByRound
        (Interaction.iterate (fun _ => roundInteraction answers top)
           (fun _ => roundOutput answers top) count start)
        holdsTrue holdsTrue
        (Backward.iterate (fun _ => roundInteraction answers top)
          (fun _ => roundOutput answers top) (fun _ => back I) count start)
        (Interaction.iterateError (fun _ => roundInteraction answers top)
          (fun _ => roundOutput answers top)
          (fun _ _ _ => 1 / (challengeSize top : ENNReal)) count start))

/-- One forward record must preserve every message predicate of the round's actual
speaker at every size. The same record witnesses completeness for all predicates. -/
def honest : Prop :=
  ∀ {I : Interpretation vocabulary} [∀ type, SampleableType (CoinOf I type)]
    (answers : QueryImpl (Asks I) Id) (top count start : Nat),
    ∃ record : Complete
        (Interaction.iterate (fun _ => roundInteraction answers top)
           (fun _ => roundOutput answers top) count start)
        (Interaction.iterateOutput (fun _ => roundOutput answers top) count start)
        (holdsWith top) (holdsWith top) (count * (0 : ENNReal)),
      ∀ good : Val I.carrier → Prop,
        (∀ claim witness path message, roundSpeak (I := I) top claim witness path = some message →
          good message) →
        ∀ claim witness path message, record.speak claim witness path = some message →
          good message

/-- The proof must construct a record and justify a bound for that very record. -/
def composite : Prop :=
  ∀ {I : Interpretation vocabulary} [∀ type, SampleableType (CoinOf I type)],
    SameBytes I → ∀ (answers : QueryImpl (Asks I) Id) (a b count start : Nat),
      ∃ e : Export ((roundInteraction answers a).seq (roundOutput answers a)
        (Interaction.iterate (fun _ => roundInteraction answers b)
          (fun _ => roundOutput answers b) count start)) holdsTrue holdsTrue,
        ∀ claim path, e.error claim path ≤
          1 / (challengeSize a : ENNReal) + count * (1 / (challengeSize b : ENNReal))

end

end QuodProofsTests.Application.Rounds
