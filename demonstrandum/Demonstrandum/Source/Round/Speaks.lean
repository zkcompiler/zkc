module

public import Demonstrandum.Source.Round.Means
public import Demonstrandum.Theory.Speaking.Bound

/-!
# A speaker against the round of a description

The chance that a speaker does not pass the hearing of a round (`Demonstrandum.FailsAtMost`) is
bounded step by step, along the steps of the round as its description gives them
(`Round.hears`): a value said where the round hears one (`Round.speaks_hear`), a message committed
where the round hears a handle (`Round.speaks_hearHandle`), a coin awaited where the round gives a
challenge (`Round.speaks_given`), nothing where everyone computes
(`Round.speaks_shared`) or a check is told (`Round.speaks_check`), and a result returned at the end
(`Round.speaks_done`). They are the rules of the leaves (`FailsAtMost.say`, `FailsAtMost.coin`,
`FailsAtMost.pure`) at the hearing that the description determines, so an author applies them to
the steps of the description and writes no hearing. What a computation of everyone gives is said
where it stands, with a call as the meaning that fills its slot (`acted`), as an author says it of
a decision (`Round.Outcomes`).

Where the code of the description is its round (`Round.Code`), a bound against the round is one
against the hearing of the code, since the two are in step (`FailsAtMost.inStep`).
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v} {At : OracleLabel → Type} {Message : Type}
  {ι : Type} {own : OracleSpec.{0, 0} ι} {α : Type}
  {answer : QueryImpl own (OptionT ProbComp)}
  {reading : Reading I Message At} {name : Naming At} {bench : Bench I} {scale : Scale}
  {rest : List Local} {before : Handles OracleLabel At} {held : List (Val I.carrier)}
  {error : ENNReal}

/-- **A value said where the round hears one**: the speaker says a message that reads as a value
of the type, and then passes the rest of the round with that value held. -/
theorem speaks_hear {source : (type : CoinTypeOf v) → OptionT ProbComp (CoinOf I type)}
    {type : Ty} {message : Message} {value : El I.carrier (scale.type [] type)}
    {after : Unit → Speaking own Message (CoinOf I) α}
    {good : Values I At (wireOf scale (.hear type :: rest)) → α → Prop}
    (read : reading.said (scale.type [] type) message = some value)
    (bound : FailsAtMost answer source
      (hears reading name bench scale rest before (encode I.carrier _ value :: held)) (after ())
      (fun values mine => good (value, values) mine) error) :
    FailsAtMost answer source (hears reading name bench scale (.hear type :: rest) before held)
      (liftM ((wireSpec Message (CoinOf I) + own).query (.inl (.say message))) >>= after) good
      error := by
  rw [hears_hear]
  refine FailsAtMost.say ?_
  rw [read]
  exact (bound.map fun values => (value, values)).mono
    (fun _ _ _ _ ⟨_, same, holds⟩ => same ▸ holds) le_rfl

/-- **A message committed where the round hears a handle**: the speaker says a message behind which
something stands at the label, and then passes the rest of the round with the handle held, after the
messages committed before it and this one. -/
theorem speaks_hearHandle {source : (type : CoinTypeOf v) → OptionT ProbComp (CoinOf I type)}
    {kind : Key} {statics : StaticArgs} {message : Message} {stood : At (scale.label kind statics)}
    {after : Unit → Speaking own Message (CoinOf I) α}
    {good : Values I At (wireOf scale (.hearHandle kind statics :: rest)) → α → Prop}
    (read : reading.committed before (scale.label kind statics) message = some stood)
    (bound : FailsAtMost answer source
      (hears reading name bench scale rest (before ++ [⟨scale.label kind statics, stood⟩])
        (handleAt (scale.label kind statics) (name before _ stood) :: held)) (after ())
      (fun values mine => good (stood, values) mine) error) :
    FailsAtMost answer source
      (hears reading name bench scale (.hearHandle kind statics :: rest) before held)
      (liftM ((wireSpec Message (CoinOf I) + own).query (.inl (.say message))) >>= after) good
      error := by
  rw [hears_hearHandle]
  refine FailsAtMost.say ?_
  rw [read]
  exact (bound.map fun values => (stood, values)).mono
    (fun _ _ _ _ ⟨_, same, holds⟩ => same ▸ holds) le_rfl

/-- **A coin awaited where the round gives a challenge**, at the uniform source: the speaker
passes the rest of the round with each coin held. -/
theorem speaks_given [∀ type, SampleableType (CoinOf I type)] {type : Ty}
    (coin : GroundTy.isCoin v.coinType (scale.type [] type) = true)
    {after : CoinOf I ⟨scale.type [] type, coin⟩ → Speaking own Message (CoinOf I) α}
    {good : Values I At (wireOf scale (.given type :: rest)) → α → Prop}
    (bound : ∀ value : El I.carrier (scale.type [] type), FailsAtMost answer uniformly
      (hears reading name bench scale rest before (encode I.carrier _ value :: held))
      (after value) (fun values mine => good (value, values) mine) error) :
    FailsAtMost answer uniformly (hears reading name bench scale (.given type :: rest) before held)
      (liftM ((wireSpec Message (CoinOf I) + own).query
        (.inl (.coin ⟨scale.type [] type, coin⟩))) >>= after) good error := by
  rw [hears_given, challenge_bind coin]
  exact FailsAtMost.coin fun value => ((bound value).map fun values => (value, values)).mono
    (fun _ _ _ _ ⟨_, same, holds⟩ => same ▸ holds) le_rfl

/-- **Nothing is said where everyone computes**: the computation gives its value where it stands,
and the speaker passes the rest of the round with that value held. -/
theorem speaks_shared {source : (type : CoinTypeOf v) → OptionT ProbComp (CoinOf I type)}
    {action : Action} {value : Val I.carrier} {speaker : Speaking own Message (CoinOf I) α}
    {good : Values I At (wireOf scale (.shared action :: rest)) → α → Prop}
    (gives : valueOf I (nothingKnown I) (acted bench held action) = some value)
    (bound : FailsAtMost answer source (hears reading name bench scale rest before (value :: held))
      speaker good error) :
    FailsAtMost answer source (hears reading name bench scale (.shared action :: rest) before held)
      speaker good error := by
  rw [hears_shared, actionMeaning_eq, gives]
  exact bound

/-- Nothing is said where a check is told: the round hears it nowhere. -/
theorem speaks_check {source : (type : CoinTypeOf v) → OptionT ProbComp (CoinOf I type)}
    {slot : Nat} {naturals : List Size} {arguments : List Nat}
    {speaker : Speaking own Message (CoinOf I) α}
    {good : Values I At (wireOf scale (.check slot naturals arguments :: rest)) → α → Prop}
    (bound : FailsAtMost answer source (hears reading name bench scale rest before held) speaker
      good error) :
    FailsAtMost answer source
      (hears reading name bench scale (.check slot naturals arguments :: rest) before held)
      speaker good error :=
  bound

/-- **A result returned at the end of the round.** -/
theorem speaks_done {source : (type : CoinTypeOf v) → OptionT ProbComp (CoinOf I type)}
    {result : α} {good : Values I At (wireOf scale []) → α → Prop} (holds : good () result) :
    FailsAtMost answer source (hears reading name bench scale [] before held)
      (pure result : Speaking own Message (CoinOf I) α) good 0 :=
  FailsAtMost.pure holds

end

end Demonstrandum.Source.Round
