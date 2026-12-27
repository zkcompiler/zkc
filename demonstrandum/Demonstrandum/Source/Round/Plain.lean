module

public import Demonstrandum.Source.Round.Steps
public import Demonstrandum.Source.Round.Quiet
import Demonstrandum.Bridge.Program.Restrict

/-!
# A round that commits to nothing

The code of a description of a round that commits to nothing is that round
(`Round.Code.of_plain`), at every size: such a description is of the class
(`Round.isRound_of_isPlain`), and it is the theorem of the class (`Round.Code.of_round`) there.

Its decision asks nothing (`Round.settled_of_plain`), so a caller has what it asks of it at every
claim (`Round.callableAt_of_plain`).

Its decision performs nothing, so as a process it is a value or an end (`Round.decision_orEnd`),
and the program that projection gives of it asks no operation (`Round.decision_only`).
Where the round gives an output claim, the decision that the code computes is that value
(`Round.decision_of_output`, and `Round.decision_of_gives` of values of the types of the
description): what an author says of the decision read off the description is an equation of the
decision of the code.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum

public section

variable {v : Vocabulary} {I : Interpretation v}

/-- **The code of a description of a round that commits to nothing is that round**, at every
size. -/
theorem Code.of_plain (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true) : Code I exported sizes :=
  .of_round exported sized (isRound_of_isPlain plain)

/-- **The decision of a round that commits to nothing asks nothing**, whatever answers the
queries: a computation of everyone performs nothing, and a told check performs what the decision
of the description may, which here is nothing. -/
theorem settled_of_plain (exported : Exported v) {sizes : List Nat}
    (plain : isPlain exported.description = true) (known : Known I)
    (claim : Val I.carrier) (entries : List (Val I.carrier)) :
    Settled (outputAt I known exported.description sizes claim entries) := by
  obtain ⟨view, viewed, shown, -⟩ := view_of_isRound (isRound_of_isPlain plain)
  have settled := settles_quiet known (benchOf I exported.description sizes)
    (publicView exported.description).body.steps (fun step member => by
      rw [shown] at member
      cases step with
      | shared action => exact shared_quiet exported.supported.1 viewed sizes member
      | check slot naturals arguments =>
        exact check_quiet exported.supported.1 viewed (silent_of_isPlain plain) sizes member
      | _ => trivial) [claim] entries
  unfold outputAt
  rcases found : settles known (benchOf I exported.description sizes)
    (publicView exported.description).body.steps [claim] entries with _ | _ | last
  · exact absurd found settled
  · exact Option.some_ne_none _
  · cases (publicView exported.description).body.results <;> exact Option.some_ne_none _

/-- **What a caller asks of a description of a round that commits to nothing**, at every size,
every reading, everything kept, and every claim. -/
theorem callableAt_of_plain (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true) {Message Inner Kept : Type}
    (read : Reader I Inner) (keeping : Keeping I Inner Message Kept)
    (claim : Val I.carrier × Kept) : exported.CallableAt I read keeping sizes claim :=
  (Code.of_plain exported sized plain).callableAt read keeping
    (opens_of_round exported sized (isRound_of_isPlain plain) read claim.1)
    ((Code.of_plain exported sized plain).settledAt read keeping fun known _ =>
      settled_of_plain exported plain known claim.1 _)

/-! ## The decision as a process -/

/-- An entry of a transcript is read with no operation. -/
theorem entryAt_only (transcript : Val I.carrier) (entry : Nat) :
    Effects.Only [] (entryAt transcript entry : Process I (Val I.carrier)) := by
  unfold entryAt
  split
  · exact .orEnd
  · exact .exit

/-- What a check gave is read with no operation. -/
theorem checked_only (outcome : Val I.carrier) :
    Effects.Only [] (checked outcome : Process I Unit) := by
  unfold checked
  split
  · exact .done
  · exact .exit
  · exact .exit

/-- The decision of the challenges of one round of a row performs nothing, on every transcript. -/
theorem challenges_only (bench : Bench I) (indices : List Nat) : (steps : List Local) →
    steps.all isChallenge = true →
    ∀ (transcript : Val I.carrier) (entry : Nat) (held : List (Val I.carrier)),
      Effects.Only [] (Local.decidesAll bench steps indices transcript entry held)
  | [], _, _, _, _ => by
    simp only [Local.decidesAll]
    exact .done
  | step :: rest, given, transcript, entry, held => by
    rw [List.all_cons, Bool.and_eq_true] at given
    simp only [Local.decidesAll]
    refine Effects.Only.bind ?_ fun after => challenges_only bench indices rest given.2 _ _ _
    cases step with
    | given type =>
      simp only [Local.decides]
      exact (entryAt_only transcript entry).map _
    | _ => cases given.1

/-- **The fold of a decision over plain steps that perform nothing performs nothing**, on every
transcript. -/
theorem decidesAll_only (bench : Bench I) : (steps : List Local) →
    steps.all isPlainStep = true → (∀ step ∈ steps, QuietStep bench step) →
    ∀ (transcript : Val I.carrier) (entry : Nat) (held : List (Val I.carrier)),
      Effects.Only [] (Local.decidesAll bench steps [] transcript entry held)
  | [], _, _, _, _, _ => by
    simp only [Local.decidesAll]
    exact .done
  | step :: rest, plain, quiet, transcript, entry, held => by
    rw [List.all_cons, Bool.and_eq_true] at plain
    simp only [Local.decidesAll]
    refine Effects.Only.bind ?_ fun after => decidesAll_only bench rest plain.2
      (fun other member => quiet other (List.mem_cons_of_mem _ member)) _ _ _
    cases step with
    | hear type | given type =>
      simp only [Local.decides]
      exact (entryAt_only transcript entry).map _
    | shared action =>
      obtain ⟨outcome, same⟩ := quiet (.shared action) (.head _) held
      simp only [Local.decides, same]
      exact Effects.Only.orEnd.map _
    | check slot naturals arguments =>
      obtain ⟨outcome, same⟩ := quiet (.check slot naturals arguments) (.head _) held
      simp only [Local.decides, same]
      exact Effects.Only.orEnd.bind fun value => (checked_only value).map _
    | loop count carried over round =>
      have row : isRow (.loop count carried over round) = true := plain.1
      obtain ⟨_, _, _, same, -⟩ := eq_row row
      cases same
      simp only [Local.decides, at?]
      refine (entryAt_only transcript entry).bind fun sequence => Effects.Only.orEnd.bind fun _ =>
        Effects.Only.orEnd.bind fun _ => Effects.Only.orEnd.bind fun _ =>
          (Effects.Only.iterate _ _ (fun round state => ?_) _).bind fun _ => .done
      split
      · exact (challenges_only bench _ _ (challenges_of_row row) _ _ _).bind fun _ =>
          Effects.Only.orEnd.map _
      · exact .exit
    | _ => cases plain.1

/-- **The decision of a round that commits to nothing is a value or an end**, as a process, at
every claim and on every transcript: it performs nothing. -/
theorem decision_orEnd (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true) (claim transcript : Val I.carrier) :
    ∃ outcome, linkedDecision I exported.description sizes claim transcript = orEnd outcome := by
  obtain ⟨view, viewed, shown, -⟩ := view_of_isRound (isRound_of_isPlain plain)
  have steps := plain_of_isPlain plain
  rw [shown] at steps
  rw [linkedDecision_of_view exported.description sizes claim transcript viewed sized,
    decides_view]
  refine Effects.orEnd_of_only ((decidesAll_only (benchOf I exported.description sizes)
    view.body.steps (List.all_eq_true.mpr steps) (fun step member => by
      cases step with
      | shared action => exact shared_quiet exported.supported.1 viewed sizes member
      | check slot naturals arguments =>
        exact check_quiet exported.supported.1 viewed (silent_of_isPlain plain) sizes member
      | _ => trivial) transcript 0 [claim]).bind fun after => ?_)
  cases view.body.results with
  | nil => exact .exit
  | cons output _ => exact .orEnd

/-- **The decision that projection gives of a plain round performs nothing.** -/
theorem decision_only {root : ResolvedDescription} (plain : isPlain root = true)
    {decision : Resolved} (decides : root.roleProgram? v .decide = some decision)
    (sizes : List Nat) (values : List (Val I.carrier)) :
    Effects.Only [] (meaning I decision sizes values) := by
  have only := ResolvedDescription.roleProgram_only I decides sizes values
  have keys : decision.signature.interface.keys = [] := by
    obtain ⟨full, found, rfl⟩ := ResolvedDescription.roleProgram_spec.mp decides
    have none := silent_of_isPlain plain
    cases root with
    | mk source own families bindings slots packages protocols =>
      rw [Resolved.signature_restrict, ResolvedDescription.program_signature found]
      change (source.signature.decisionInterface.at bindings).keys = []
      rw [show source.signature.decisionInterface = ⟨[], []⟩ from none]
      rfl
  rwa [keys] at only

/-- **Where the round gives an output claim, the decision of the code is that value**, as a
process, whatever answers a query: the decision asks none. -/
theorem decision_of_output (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true) {known : Known I} {claim : Val I.carrier}
    {values : Values I (Name OracleLabel) (wire exported.description sizes)}
    {output : Val I.carrier}
    (gives : outputAt I known exported.description sizes claim (fields byName _ [] values) =
      pure output) :
    linkedDecision I exported.description sizes claim (.tuple (fields byName _ [] values)) =
      pure output := by
  obtain ⟨outcome, same⟩ := decision_orEnd (I := I) exported sized plain claim
    (.tuple (fields byName _ [] values))
  have judged := (Code.of_plain exported sized plain).decides known claim values
  rw [same, gives] at judged
  rw [same]
  cases outcome with
  | ok value =>
    have read : judgedBy I known (pure value : Process I (Val I.carrier)) = pure output := judged
    rw [judgedBy_pure] at read
    exact congrArg pure (pure_inj read)
  | error which =>
    have read : judgedBy I known (exit which : Process I (Val I.carrier)) = pure output := judged
    rw [judgedBy_exit] at read
    exact nomatch congrArg OptionT.run read

/-- **The same of values of the types of the description**: where the decision read off the
description gives an output claim, the decision of the code is that claim, written. -/
theorem decision_of_gives (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true) (known : Known I)
    (claim : El I.carrier (claimType exported.description sizes))
    (values : Values I (Name OracleLabel) (wire exported.description sizes))
    {output : El I.carrier (outputType exported.description sizes)}
    (gave : gives (.names known) exported.description sizes claim values = some output) :
    linkedDecision I exported.description sizes (encode I.carrier _ claim)
        (.tuple (fields byName _ [] values)) = pure (encode I.carrier _ output) :=
  decision_of_output exported sized plain (outputAt_of_gives (.names known) gave)

end

end Demonstrandum.Source.Round
