module

public import Demonstrandum.Theory.Compose.Restoration
public import DemonstrandumTests.Theory.Compose.Inside
import Demonstrandum.Theory.Provider.Referee

/-!
The game of state restoration at two interactions that agree: the first part of the tests of a
sequence and its form with the transcript the other way round. With every end replaced by the
outputs accepted there, the two are one hearing; so a game whose verdict reads an end only
through those outputs, and the game of state restoration at any drawing, relations and
extractor, is one game at the two.

The controls: the closed decision, which hears alike, is not one hearing with the first part
once the ends are replaced by what is accepted; the two forms are not one hearing as they are,
so a verdict that reads the transcript itself is outside the rule. And a hearing that hears
through a map of heard values other than the identity is not in step with the other.
-/

namespace DemonstrandumTests.Theory.Compose.Restoration

open Demonstrandum OracleSpec OracleComp DemonstrandumTests.Theory.Compose.Seq
  DemonstrandumTests.Theory.Compose.Inside

@[expose] public section

/-! ## One hearing of accepted outputs -/

-- `view_eq`: the two forms are one hearing of accepted outputs.
example (claim : Bool) : (guess.hearing claim).map (guess.accepts claim) =
    (guessSwapped.hearing claim).map (guessSwapped.accepts claim) :=
  guess_agree_swapped.view_eq claim

/-- Control of `view_eq`: the closed decision hears alike but accepts nothing, so it is not that
hearing. -/
theorem closed_view_differs : (acceptsNothing.hearing false).map (acceptsNothing.accepts false) ≠
    (guess.hearing false).map (guess.accepts false) := by
  intro same
  have ends := congrArg (fun hearing => hearing.advance oneZero) same
  simp only [acceptsNothing, guess, Hearing.map, Hearing.advance] at ends
  have accepted := congrFun (Hearing.done.inj (Option.some.inj ends)) false
  simp [guessOutput] at accepted

/-! ## The games -/

-- `stateRestorationAt_map`: a game at a hearing through a function is the game whose verdict
-- reads through it.
example (drawing : Drawing Unit Bit)
    (won : Unit → Bool → Path Bool Unit Bit → Bool × Bool → Bool → StateT Unit ProbComp Bool) :
    stateRestorationAt id drawing (fun claim => (guess.hearing claim).map Prod.swap) unifSpec
        ownDraws () [] won (fun _ state => state) =
      stateRestorationAt id drawing guess.hearing unifSpec ownDraws () []
        (fun state claim path transcript answer => won state claim path transcript.swap answer)
        (fun _ state => state) :=
  stateRestorationAt_map id drawing guess.hearing (fun _ => Prod.swap) unifSpec ownDraws () [] won _

-- `Agree.stateRestorationAt`: a game whose verdict reads the accepted outputs alone.
example (drawing : Drawing Unit Bit)
    (won : Unit → Bool → Path Bool Unit Bit → (Bool → Prop) → Bool → StateT Unit ProbComp Bool) :
    stateRestorationAt id drawing guess.hearing unifSpec ownDraws () []
        (fun state claim path transcript answer =>
          won state claim path (guess.accepts claim transcript) answer) (fun _ state => state) =
      stateRestorationAt id drawing guessSwapped.hearing unifSpec ownDraws () []
        (fun state claim path transcript answer =>
          won state claim path (guessSwapped.accepts claim transcript) answer)
        (fun _ state => state) :=
  guess_agree_swapped.stateRestorationAt id drawing unifSpec ownDraws () [] won _

-- `Agree.stateRestoration`: the game of state restoration is one game at the two forms.
example (drawing : Drawing Unit Bit) (extract : Bool → Path Bool Unit Bit → Bool → Unit →
    Option Unit) :
    guess.stateRestoration drawing holdsTrue holdsTrue extract =
      guessSwapped.stateRestoration drawing holdsTrue holdsTrue extract :=
  guess_agree_swapped.stateRestoration drawing holdsTrue holdsTrue extract

/-- Control of the games: the rule asks the two to agree and the verdict to read only accepted
outputs. The closed decision does not agree with the first part, and the two forms replay
different transcripts, which a verdict that reads the transcript itself sees. -/
theorem games_need_agreement :
    ¬ acceptsNothing.Agree guess ∧ ¬ ∀ claim, guessSwapped.hearing claim = guess.hearing claim :=
  ⟨fun agree => guess_not_inside_closed agree.2, transports_narrower.1⟩

/-! ## In step and hearing alike -/

-- `along_id_iff`: a hearing and itself through a function of its ends hear alike through the
-- identity of heard values, and are in step.
example (claim : Bool) :
    Hearing.InStep (fun transcript later => later = transcript.swap) (guess.hearing claim)
      ((guess.hearing claim).map Prod.swap) :=
  Hearing.along_id_iff.mp (Hearing.along_map Prod.swap _)
example (claim : Bool) : Hearing.Along id Prod.swap (guess.hearing claim)
    (guessSwapped.hearing claim) :=
  Hearing.along_id_iff.mpr (guess_inStep_swapped claim)

/-- A hearing that hears a bit and ends with it. -/
def echo : Hearing Bool Unit Bit Bool := .hear fun heard => .done heard

/-- A hearing that hears a bit and ends with its negation. -/
def echoNot : Hearing Bool Unit Bit Bool := .hear fun heard => .done (!heard)

/-- Control of `along_id_iff`: through the negation of heard values the two hear alike, but they
are not in step: at one heard value they end differently. -/
theorem negated_along_not_inStep :
    Hearing.Along not id echo echoNot ∧
      ¬ Hearing.InStep (fun transcript later => later = id transcript) echo echoNot := by
  refine ⟨.hear fun heard => ?_, fun inStep => ?_⟩
  · show Hearing.Along not id (.done heard) (.done (!(!heard)))
    rw [Bool.not_not]
    exact .done heard
  · cases inStep with
    | hear step =>
      have atTrue := step true
      cases atTrue with
      | done held => exact Bool.noConfusion held

end

end DemonstrandumTests.Theory.Compose.Restoration
