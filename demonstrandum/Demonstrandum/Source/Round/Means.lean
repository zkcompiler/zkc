module

public import Demonstrandum.Source.Round
public import Demonstrandum.Bridge.Program.Appended

/-!
# What an author says the decision of a round means

What the decision of a round gives (`Round.gives`) is fixed by what each computation of everyone
and each told check gives where it stands. An author says that of each, in the order of the steps
(`Round.Outcomes`), and what the decision gives is then a computation on the steps of the
description (`Round.gives_of_outcomes`). The steps, the positions that a call reads and the values
of its sizes are read off the description by computation: the author writes none of them.

A call is the meaning that fills its slot, at the values of the sizes of the call and at the values
at its positions (`callMeaning_eq`), and `Round.Outcomes` says a call in that form (`called`). So
what an author owes of a call is what the filler means, which is a statement about the filler
alone, and where the filler performs nothing it is an equation of its meaning
(`Round.valueOf_of_pure`).

Where each of them gives a value, the decision asks nothing that has no answer
(`Round.settled_of_outcomes`), which is what a caller asks of the decision of a round.

The value of a written size is taken in the form that an author writes (`Size.value`): a size is
kept as a sum of products with their units, and at symbolic naturals the units do not compute
away. With them dropped, the value of a parameter at naturals is that natural by computation.
-/

namespace Quod.Datum

@[expose] public section

/-! ## The value of a written size, in the form that an author writes -/

/-- The product of the values of atoms, with no unit at its end. -/
def Atom.product (naturals : List Nat) : List Atom → Nat
  | [] => 1
  | [atom] => atom.eval naturals []
  | atom :: rest => atom.eval naturals [] * Atom.product naturals rest

/-- The value of a term, with no unit among its factors. -/
def Term.value (naturals : List Nat) : Term → Nat
  | .mk coefficient [] (.mk []) => coefficient
  | .mk 1 atoms (.mk []) => Atom.product naturals atoms
  | .mk coefficient atoms (.mk []) => coefficient * Atom.product naturals atoms
  | .mk coefficient atoms exponent =>
    coefficient * Atom.product naturals atoms * 2 ^ exponent.eval naturals []

/-- The sum of the values of terms, with no zero at its end. -/
def Term.total (naturals : List Nat) : List Term → Nat
  | [] => 0
  | [term] => term.value naturals
  | term :: rest => term.value naturals + Term.total naturals rest

/-- **The value of a size outside every loop, in the form that an author writes**: the sum of its
terms and the product of their factors, with no zero and no unit among them. -/
def Size.value (naturals : List Nat) : Size → Nat
  | .mk terms => Term.total naturals terms

theorem Atom.product_eq (naturals : List Nat) : (atoms : List Atom) →
    Atom.product naturals atoms = Atom.evalAll naturals [] atoms
  | [] => by rw [Atom.product, Atom.evalAll]
  | [atom] => by rw [Atom.product, Atom.evalAll, Atom.evalAll, Nat.mul_one]
  | atom :: other :: rest => by
    show atom.eval naturals [] * Atom.product naturals (other :: rest) = _
    conv_rhs => rw [Atom.evalAll]
    rw [Atom.product_eq naturals (other :: rest)]

theorem Term.value_eq (naturals : List Nat) (term : Term) :
    term.value naturals = term.eval naturals [] := by
  unfold Term.value
  split <;>
    simp [Term.eval, Atom.product_eq, Atom.evalAll, Size.eval_mk, Term.evalAll]

theorem Term.total_eq (naturals : List Nat) : (terms : List Term) →
    Term.total naturals terms = Term.evalAll naturals [] terms
  | [] => by rw [Term.total, Term.evalAll]
  | [term] => by rw [Term.total, Term.evalAll, Term.evalAll, Nat.add_zero, Term.value_eq]
  | term :: other :: rest => by
    show term.value naturals + Term.total naturals (other :: rest) = _
    conv_rhs => rw [Term.evalAll]
    rw [Term.total_eq naturals (other :: rest), Term.value_eq]

/-- **The value of a size in the form that an author writes is its value.** -/
theorem Size.value_eq (naturals : List Nat) (size : Size) :
    size.value naturals = size.eval naturals [] := by
  obtain ⟨terms⟩ := size
  rw [Size.value, Size.eval_mk, Term.total_eq]

end

end Quod.Datum

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v}

/-- **A decision that performs a query with an answer goes on at the answer**, where the answer
reads at the type of the reply. -/
theorem judgedBy_query {α : Type} {known : Known I} {operation : Operation I}
    {query : OracleQuery I} {answer : AnswerOf I query.1} {value : El I.carrier operation.reply}
    (asked : operation.query? = some query) (answered : known query = some answer)
    (reads : decode I.carrier operation.reply (encode I.carrier _ answer) = some value)
    (next : El I.carrier operation.reply → Process I α) :
    judgedBy I known (perform operation >>= next) = judgedBy I known (next value) := by
  apply OptionT.ext
  change simulateQ known (decidingAt I operation fun reply => decidingOf I (next reply)).run = _
  unfold decidingAt
  rw [asked]
  refine (simulateQ_asked answered _).trans ?_
  rw [reads]
  rfl

/-- The sizes of a call outside every loop have their values, where they are well scoped. -/
theorem sized_values (naturals : List Nat) : (sizes : List Size) →
    sizes.all (·.wellScoped naturals.length 0) = true →
    sizes.mapM (sized naturals []) = .ok (sizes.map (Size.value naturals))
  | [], _ => rfl
  | size :: rest, within => by
    have split : size.wellScoped naturals.length 0 = true ∧
        rest.all (·.wellScoped naturals.length 0) = true := by simpa using within
    have here : sized naturals [] size = .ok (size.value naturals) := by
      rw [sized_eq, Size.value_eq]
      exact ite_eq_left_of_eq_true _ _ (eq_true split.1)
    rw [List.mapM_cons, here, sized_values naturals rest split.2]
    rfl

/-- **A call outside every loop, as the meaning that fills its slot**: at the values of the sizes of
the call, in the form that an author writes, and at the values at its positions. Where the slot is
not filled, a size is out of scope or a position is, it is the call as it stands. On the call of a
description it is the filler's meaning by computation. -/
def called (environment : Environment I) (naturals : List Nat) (held : List (Val I.carrier))
    (slot : Nat) (sizes : List Size) (arguments : List Nat) : Process I (Val I.carrier) :=
  match environment.slots[slot]?, sizes.all (·.wellScoped naturals.length 0),
    valuesAt held arguments with
  | some callee, true, some values => callee (sizes.map (Size.value naturals)) values
  | _, _, _ => callMeaning environment naturals [] held slot sizes arguments

/-- **A call is the meaning that fills its slot**, at the values of the sizes of the call and at
the values at its positions. -/
theorem callMeaning_eq (environment : Environment I) (naturals : List Nat)
    (held : List (Val I.carrier)) (slot : Nat) (sizes : List Size) (arguments : List Nat) :
    callMeaning environment naturals [] held slot sizes arguments =
      called environment naturals held slot sizes arguments := by
  unfold called
  split
  · rename_i callee values filled within found
    unfold callMeaning
    rw [filled, sized_values naturals sizes within, found]
    rfl
  · rfl

/-- **A computation of everyone outside every loop, with a call as the meaning that fills its
slot.** -/
def acted (bench : Bench I) (held : List (Val I.carrier)) : Action → Process I (Val I.carrier)
  | .compute _ value => orEnd (evalExpression I bench.environment bench.naturals [] held value)
  | .call _ slot naturals arguments =>
    called bench.environment bench.naturals held slot naturals arguments

theorem actionMeaning_eq (bench : Bench I) (held : List (Val I.carrier)) (action : Action) :
    actionMeaning bench [] held action = acted bench held action := by
  cases action with
  | compute type value => rfl
  | call type slot naturals arguments => exact callMeaning_eq _ _ _ _ _ _

namespace Round

/-! ## What the computations and the told checks give -/

/-- **What everyone holds after the steps of a round, where each computation of everyone and each
told check gives its outcome**, in the order of the steps: nothing where one gives no value, or a
told check gives another value than true. -/
def after : List Local → List (Val I.carrier) → List (Val I.carrier) →
    List (Option (Val I.carrier)) → Option (List (Val I.carrier))
  | [], held, _, _ => some held
  | .hear _ :: rest, held, value :: entries, outcomes
  | .hearHandle _ _ :: rest, held, value :: entries, outcomes
  | .given _ :: rest, held, value :: entries, outcomes
  | .loop _ _ _ _ :: rest, held, value :: entries, outcomes =>
    after rest (value :: held) entries outcomes
  | .shared _ :: rest, held, entries, some value :: outcomes =>
    after rest (value :: held) entries outcomes
  | .check _ _ _ :: rest, held, entries, some (.bool true) :: outcomes =>
    after rest held entries outcomes
  | _, _, _, _ => none

/-- **What the computations of everyone and the told checks of a round give**, said of each where
it stands, in the order of the steps, with the queries answered by `known`: its value, or none
where it ends the run or asks what has no answer. A call is the meaning that fills its slot
(`called`). What is said of the steps after one that gives no value, or after a told check that
does not hold, is nothing. -/
def Outcomes (known : Known I) (bench : Bench I) : List Local → List (Val I.carrier) →
    List (Val I.carrier) → List (Option (Val I.carrier)) → Prop
  | [], _, _, _ => True
  | .hear _ :: rest, held, value :: entries, outcomes
  | .hearHandle _ _ :: rest, held, value :: entries, outcomes
  | .given _ :: rest, held, value :: entries, outcomes
  | .loop _ _ _ _ :: rest, held, value :: entries, outcomes =>
    Outcomes known bench rest (value :: held) entries outcomes
  | .shared action :: rest, held, entries, some value :: outcomes =>
    valueOf I known (acted bench held action) = some value ∧
      Outcomes known bench rest (value :: held) entries outcomes
  | .shared action :: _, held, _, none :: _ => valueOf I known (acted bench held action) = none
  | .check slot naturals arguments :: rest, held, entries, outcome :: outcomes =>
    valueOf I known (called bench.environment bench.naturals held slot naturals arguments) =
        outcome ∧
      (outcome = some (.bool true) → Outcomes known bench rest held entries outcomes)
  | _, _, _, _ => False

/-- What a process and then another give, with a rejection and an unanswered query taken as
one. -/
theorem join_bind {α β : Type} (first : OptionT Option α) (next : α → OptionT Option β) :
    (first >>= next).run.join = first.run.join.bind fun value => (next value).run.join := by
  rcases first with _ | _ | value <;> rfl

/-- What a told check makes of an outcome. -/
theorem valueOf_checked (known : Known I) (outcome : Val I.carrier) :
    valueOf I known (checked outcome) = none ∨ outcome = .bool true := by
  unfold checked
  split
  · exact .inr rfl
  · exact .inl (valueOf_exit known _)
  · exact .inl (valueOf_exit known _)

/-- **The fold of a decision, from what its computations and its told checks give.** -/
theorem settles_after {known : Known I} {bench : Bench I} (steps : List Local)
    (held entries : List (Val I.carrier)) (outcomes : List (Option (Val I.carrier)))
    (follows : Outcomes known bench steps held entries outcomes) :
    (settles known bench steps held entries).run.join = after steps held entries outcomes := by
  induction steps generalizing held entries outcomes with
  | nil => rfl
  | cons step rest next =>
    cases step with
    | hear type | hearHandle kind statics | given type | loop count carried over body =>
      cases entries with
      | nil => exact follows.elim
      | cons value entries => exact next _ _ _ follows
    | shared action =>
      have unfolded : settles known bench (.shared action :: rest) held entries =
          judgedBy I known (actionMeaning bench [] held action) >>= fun value =>
            settles known bench rest (value :: held) entries := by
        cases entries <;> rfl
      rw [unfolded, join_bind, actionMeaning_eq]
      cases outcomes with
      | nil => exact follows.elim
      | cons outcome outcomes =>
        cases outcome with
        | none => exact (congrArg (Option.bind · _) follows).trans rfl
        | some value =>
          exact (congrArg (Option.bind · _) follows.1).trans (next _ _ _ follows.2)
    | check slot naturals arguments =>
      have unfolded : settles known bench (.check slot naturals arguments :: rest) held entries =
          judgedBy I known (callMeaning bench.environment bench.naturals [] held slot naturals
            arguments >>= checked) >>= fun _ => settles known bench rest held entries := by
        cases entries <;> rfl
      rw [unfolded, join_bind, callMeaning_eq]
      cases outcomes with
      | nil => exact follows.elim
      | cons outcome outcomes =>
        refine (congrArg (Option.bind · _) ((valueOf_bind known _ _).trans
          (congrArg (Option.bind · _) follows.1))).trans ?_
        cases outcome with
        | none => rfl
        | some value =>
          by_cases passes : value = .bool true
          · subst passes
            exact (congrArg (Option.bind · _) (valueOf_pure known ())).trans
              (next _ _ _ (follows.2 rfl))
          · refine (congrArg (Option.bind · _)
              ((valueOf_checked known value).resolve_right passes)).trans ?_
            cases value <;> first
              | rfl
              | (rename_i flag; cases flag <;> first | rfl | exact absurd rfl passes)
    | _ => exact follows.elim

/-- **What the decision of a round gives, from what its computations of everyone and its told
checks give**: what everyone holds after the steps at these outcomes, the output claim among it,
read at its type. On the steps of a description this is a computation, so `result` holds by
computation where `output` is what the author says. -/
theorem gives_of_outcomes {At : OracleLabel → Type} (behind : Behind I At)
    {root : ResolvedDescription} {sizes : List Nat} {claim : El I.carrier (claimType root sizes)}
    {values : Values I At (wire root sizes)} (outcomes : List (Option (Val I.carrier)))
    {output : Option (El I.carrier (outputType root sizes))}
    (follows : Outcomes (behind.answers (committed _ [] values)) (benchOf I root sizes)
      (publicView root).body.steps [encode I.carrier _ claim] (fields behind.name _ [] values)
      outcomes)
    (result : ((after (publicView root).body.steps [encode I.carrier _ claim]
        (fields behind.name _ [] values) outcomes).bind fun held =>
          (publicView root).body.results.head?.bind (held[·]?)).bind
        (decode I.carrier (outputType root sizes)) = output) :
    gives behind root sizes claim values = output := by
  subst result
  unfold gives outputAt
  rw [join_bind, settles_after _ _ _ outcomes follows]
  refine congrArg (Option.bind · _) (congrArg (Option.bind _) (funext fun held => ?_))
  cases (publicView root).body.results <;> rfl

/-- **Where the decision read off the description gives an output claim, the round's output claim
is that claim, written**, in the universal form in which the code holds it. -/
theorem outputAt_of_gives {At : OracleLabel → Type} (behind : Behind I At)
    {root : ResolvedDescription} {sizes : List Nat} {claim : El I.carrier (claimType root sizes)}
    {values : Values I At (wire root sizes)} {output : El I.carrier (outputType root sizes)}
    (gave : gives behind root sizes claim values = some output) :
    outputAt I (behind.answers (committed _ [] values)) root sizes (encode I.carrier _ claim)
        (fields behind.name _ [] values) = pure (encode I.carrier _ output) := by
  unfold gives at gave
  rcases settled : outputAt I (behind.answers (committed _ [] values)) root sizes
    (encode I.carrier _ claim) (fields behind.name _ [] values) with _ | _ | raw
  · rw [settled] at gave
    cases gave
  · rw [settled] at gave
    cases gave
  · rw [settled] at gave
    have read : decode I.carrier (outputType root sizes) raw = some output := gave
    rw [encode_of_decode I.carrier _ raw output read]
    rfl

/-- A told check of another value than true ends the run. -/
theorem checked_of_ne {outcome : Val I.carrier} (fails : outcome ≠ .bool true) :
    ∃ which, checked outcome = (exit which : Process I Unit) := by
  unfold checked
  split
  · exact absurd rfl fails
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **The fold of a decision asks nothing without an answer where each of its computations of
everyone and each of its told checks gives a value.** -/
theorem settles_settled {known : Known I} {bench : Bench I} (steps : List Local)
    (held entries : List (Val I.carrier)) (outcomes : List (Option (Val I.carrier)))
    (follows : Outcomes known bench steps held entries outcomes)
    (answered : ∀ outcome ∈ outcomes, outcome ≠ none) :
    Settled (settles known bench steps held entries) := by
  induction steps generalizing held entries outcomes with
  | nil => exact Option.some_ne_none _
  | cons step rest next =>
    cases step with
    | hear type | hearHandle kind statics | given type | loop count carried over body =>
      cases entries with
      | nil => exact follows.elim
      | cons value entries => exact next _ _ _ follows answered
    | shared action =>
      have unfolded : settles known bench (.shared action :: rest) held entries =
          judgedBy I known (actionMeaning bench [] held action) >>= fun value =>
            settles known bench rest (value :: held) entries := by
        cases entries <;> rfl
      rw [unfolded, actionMeaning_eq]
      cases outcomes with
      | nil => exact follows.elim
      | cons outcome outcomes =>
        cases outcome with
        | none => exact absurd rfl (answered none (.head _))
        | some value =>
          rw [valueOf_eq_some.mp follows.1, pure_bind]
          exact next _ _ _ follows.2 fun outcome member => answered outcome (.tail _ member)
    | check slot naturals arguments =>
      have unfolded : settles known bench (.check slot naturals arguments :: rest) held entries =
          judgedBy I known (callMeaning bench.environment bench.naturals [] held slot naturals
            arguments >>= checked) >>= fun _ => settles known bench rest held entries := by
        cases entries <;> rfl
      rw [unfolded, callMeaning_eq, judgedBy_bind]
      cases outcomes with
      | nil => exact follows.elim
      | cons outcome outcomes =>
        cases outcome with
        | none => exact absurd rfl (answered none (.head _))
        | some value =>
          rw [valueOf_eq_some.mp follows.1, pure_bind]
          by_cases passes : value = .bool true
          · subst passes
            rw [show checked (.bool true : Val I.carrier) = (pure () : Process I Unit) from rfl,
              judgedBy_pure, pure_bind]
            exact next _ _ _ (follows.2 rfl) fun outcome member =>
              answered outcome (.tail _ member)
          · obtain ⟨which, ended⟩ := checked_of_ne passes
            rw [ended, judgedBy_exit]
            exact Option.some_ne_none _
    | _ => exact follows.elim

/-- **The decision of a round asks nothing that has no answer, where each of its computations of
everyone and each of its told checks gives a value.** It is what a caller asks of the decision of
a round that it calls (`Demonstrandum.Source.Round.Code.callableAt_keeping`). -/
theorem settled_of_outcomes {known : Known I} {root : ResolvedDescription} {sizes : List Nat}
    {claim : Val I.carrier} {entries : List (Val I.carrier)}
    (outcomes : List (Option (Val I.carrier)))
    (follows : Outcomes known (benchOf I root sizes) (publicView root).body.steps [claim] entries
      outcomes)
    (answered : ∀ outcome ∈ outcomes, outcome ≠ none) :
    Settled (outputAt I known root sizes claim entries) := by
  unfold outputAt
  have settled := settles_settled _ _ _ outcomes follows answered
  rcases found : settles known (benchOf I root sizes) (publicView root).body.steps [claim]
    entries with _ | _ | last
  · exact absurd found settled
  · exact Option.some_ne_none _
  · cases (publicView root).body.results <;> exact Option.some_ne_none _

/-- **A process that is a value gives it**, whatever answers the queries: what an author says of
a filler that performs nothing is an equation of its meaning. -/
theorem valueOf_of_pure {α : Type} {known : Known I} {process : Process I α} {value : α}
    (means : process = pure value) : valueOf I known process = some value :=
  (congrArg (valueOf I known) means).trans (valueOf_pure known value)

end Round

end

end Demonstrandum.Source
