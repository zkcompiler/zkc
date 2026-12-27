module

public import Demonstrandum.Source.Round.Steps
public import Demonstrandum.Source.Round.Quiet
import Demonstrandum.Bridge.Program.Restrict

/-!
# A round that commits to nothing

The code of a description of a round that commits to nothing and has no row of challenges is that
round (`Round.Code.of_plain`), at every size. It is the induction over the steps of a round
(`Demonstrandum.Source.Round.Steps`) at a description whose steps are plain: what a committed
message and a row of challenges owe is owed at steps that such a description does not have. So
nothing here takes either as a premise.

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

/-- A round that commits to nothing hears no committed message. -/
theorem committed_of_isPlain {root : ResolvedDescription} (plain : isPlain root = true)
    (sizes : List Nat) : CommittedStands I root sizes :=
  fun _ _ member => nomatch plain_of_isPlain plain _ member

/-- A round with no row of challenges owes nothing for one. -/
theorem rows_of_isPlain {root : ResolvedDescription} (plain : isPlain root = true)
    (sizes : List Nat) : RowFollows I root sizes where
  runs _ _ member := nomatch plain_of_isPlain plain _ member
  decides _ _ member := nomatch plain_of_isPlain plain _ member
  typed _ _ member := nomatch plain_of_isPlain plain _ member
  coins _ _ member := nomatch plain_of_isPlain plain _ member

/-- **The code of a description of a round that commits to nothing and has no row of challenges
is that round**, at every size. -/
theorem Code.of_plain (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true) : Code I exported sizes :=
  .of_cases exported sized (isRound_of_isPlain plain) (committed_of_isPlain plain sizes)
    (rows_of_isPlain plain sizes)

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

/-- **What a caller asks of a description of a round that commits to nothing and has no row of
challenges**, at every size, every reading, everything kept, and every claim. -/
theorem callableAt_of_plain (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description)
    (plain : isPlain exported.description = true) {Message Inner Kept : Type}
    (read : Reader I Inner) (keeping : Keeping I Inner Message Kept)
    (claim : Val I.carrier × Kept) : exported.CallableAt I read keeping sizes claim :=
  (Code.of_plain exported sized plain).callableAt read keeping
    (opens_of_cases exported sized (isRound_of_isPlain plain) (rows_of_isPlain plain sizes) read
      claim.1)
    ((Code.of_plain exported sized plain).settledAt read keeping fun known _ =>
      settled_of_plain exported plain known claim.1 _)

/-! ## The decision as a process -/

/-- A value or an end, changed, is one. -/
theorem orEnd_map {α β : Type} (change : α → β) (outcome : Except Ending α) :
    change <$> (orEnd outcome : Process I α) = orEnd (outcome.map change) := by
  cases outcome with
  | ok value => exact map_pure change value
  | error which => exact map_exit change which

/-- A value or an end, and then one at each value, is one. -/
theorem orEnd_bind {α β : Type} (outcome : Except Ending α) {next : α → Process I β}
    (each : ∀ value, ∃ later, next value = orEnd later) :
    ∃ later, (orEnd outcome : Process I α) >>= next = orEnd later := by
  cases outcome with
  | ok value =>
    obtain ⟨later, same⟩ := each value
    exact ⟨later, (pure_bind value next).trans same⟩
  | error which => exact ⟨.error which, exit_bind which next⟩

/-- An entry of a transcript is a value or an end. -/
theorem entryAt_orEnd (transcript : Val I.carrier) (entry : Nat) :
    ∃ outcome, (entryAt transcript entry : Process I (Val I.carrier)) = orEnd outcome := by
  unfold entryAt
  split
  · exact ⟨_, rfl⟩
  · exact ⟨.error .fault, rfl⟩

/-- A told check of a value is a value or an end. -/
theorem checked_orEnd (outcome : Val I.carrier) :
    ∃ later, (checked outcome : Process I Unit) = orEnd later := by
  unfold checked
  split
  · exact ⟨.ok (), rfl⟩
  · exact ⟨.error .reject, rfl⟩
  · exact ⟨.error .fault, rfl⟩

/-- **The fold of a decision over plain steps that perform nothing is a value or an end**, on
every transcript. -/
theorem decidesAll_orEnd (bench : Bench I) : (steps : List Local) →
    steps.all isPlainStep = true → (∀ step ∈ steps, QuietStep bench step) →
    ∀ (transcript : Val I.carrier) (entry : Nat) (held : List (Val I.carrier)),
      ∃ outcome, Local.decidesAll bench steps [] transcript entry held = orEnd outcome
  | [], _, _, _, entry, held => ⟨.ok (entry, held), rfl⟩
  | step :: rest, plain, quiet, transcript, entry, held => by
    have split : isPlainStep step = true ∧ rest.all isPlainStep = true := by simpa using plain
    have later := decidesAll_orEnd bench rest split.2 fun other member =>
      quiet other (List.mem_cons_of_mem _ member)
    have here : ∃ outcome, Local.decides bench step [] transcript entry held = orEnd outcome := by
      cases step with
      | hear type | given type =>
        obtain ⟨outcome, same⟩ := entryAt_orEnd (I := I) transcript entry
        refine ⟨outcome.map fun value => (entry + 1, value :: held), ?_⟩
        simp only [Local.decides, same]
        exact orEnd_map _ outcome
      | shared action =>
        obtain ⟨outcome, same⟩ := quiet (.shared action) (.head _) held
        refine ⟨outcome.map fun value => (entry, value :: held), ?_⟩
        simp only [Local.decides, same]
        exact orEnd_map _ outcome
      | check slot naturals arguments =>
        obtain ⟨outcome, same⟩ := quiet (.check slot naturals arguments) (.head _) held
        simp only [Local.decides, same]
        refine orEnd_bind outcome fun value => ?_
        obtain ⟨passed, means⟩ := checked_orEnd (I := I) value
        exact ⟨passed.map fun _ => (entry, held), by rw [means]; exact orEnd_map _ passed⟩
      | _ => exact absurd split.1 (by simp [isPlainStep])
    obtain ⟨outcome, same⟩ := here
    simp only [Local.decidesAll, same]
    exact orEnd_bind outcome fun after => later transcript after.1 after.2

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
  obtain ⟨outcome, same⟩ := decidesAll_orEnd (benchOf I exported.description sizes)
    view.body.steps (List.all_eq_true.mpr steps) (fun step member => by
      cases step with
      | shared action => exact shared_quiet exported.supported.1 viewed sizes member
      | check slot naturals arguments =>
        exact check_quiet exported.supported.1 viewed (silent_of_isPlain plain) sizes member
      | _ => trivial) transcript 0 [claim]
  rw [same]
  refine orEnd_bind outcome fun after => ?_
  cases view.body.results with
  | nil => exact ⟨.error .fault, rfl⟩
  | cons output _ => exact ⟨_, rfl⟩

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
