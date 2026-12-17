module

public import Demonstrandum.Source.Ties
public import Demonstrandum.Source.Decision.Counted

/-!
# Code that decides as the fold

The decision's code binds values that the decision fold does not: the transcript of an arm and
of a round, the tuple that a branch or a loop gives, the outcome of a told check. The scope of
the code says which of the code's values each value of the fold is (`Tied`), and at which level
the code holds the transcript that the fold reads (`Reading`).

The statement that the induction over a local description proves of each step is `Decided`:
read as deciding, the code of the step with whatever follows it is the step of the fold with
whatever follows that, where what follows agrees at every values of the code and of the fold
that read the same transcript at the scope after the step. It is stated after the reading as
deciding, since the code and the fold end in different ways where neither decides: one may
stop where the other rejects.

`Benched` says how the environment of the decision's code stands to the bench of the fold: the
same families, the description's own slots, and at the slot of each call site a meaning that
decides as the decision of the linked child.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## The values of the code and of the fold -/

/-- The values of the decision's code and of the fold at a scope: tied by the scope, with
nothing on a wire, and the code holds the transcript that the fold reads at the level of the
scope's source. -/
structure Reading (scope : CodeScope) (values held : List (Val I.carrier))
    (transcript : Val I.carrier) : Prop where
  tied : Tied scope values held []
  source : atLevel values scope.source = some transcript

/-- Values tied at a scope are tied at a scope of the same context, depth and wire. -/
theorem Tied.same {scope other : CodeScope} {values held wired : List (Val I.carrier)}
    (tied : Tied scope values held wired) (context : other.context = scope.context)
    (depth : other.depth = scope.depth) (wire : other.wire = scope.wire) :
    Tied other values held wired :=
  ⟨by rw [depth]; exact tied.depth, by rw [context]; exact tied.held,
    by rw [wire]; exact tied.wire⟩

namespace Reading

variable {scope : CodeScope} {values held : List (Val I.carrier)} {transcript : Val I.carrier}

/-- The code holds the transcript at the position of the scope's source. -/
theorem position (reading : Reading scope values held transcript) :
    values[scope.at scope.source]? = some transcript := by
  rw [CodeScope.at, ← reading.tied.depth, atLevel_position (atLevel_some reading.source),
    reading.source]

/-- After a value of the code that is no value of the fold. -/
theorem extra (reading : Reading scope values held transcript) (value : Val I.carrier) :
    Reading scope.extra (value :: values) held transcript :=
  ⟨reading.tied.extra value,
    (atLevel_cons _ _ (atLevel_some reading.source)).trans reading.source⟩

/-- After a value of the code that is the next value of the fold. -/
theorem bind (reading : Reading scope values held transcript) (value : Val I.carrier) :
    Reading scope.bind (value :: values) (value :: held) transcript :=
  ⟨reading.tied.bind value,
    (atLevel_cons _ _ (atLevel_some reading.source)).trans reading.source⟩

/-- At a scope that differs in the entry and the call sites alone. -/
theorem same {other : CodeScope} (reading : Reading scope values held transcript)
    (context : other.context = scope.context) (depth : other.depth = scope.depth)
    (wire : other.wire = scope.wire) (source : other.source = scope.source) :
    Reading other values held transcript :=
  ⟨reading.tied.same context depth wire, by rw [source]; exact reading.source⟩

end Reading

/-! ## The environment of the code and the bench of the fold -/

/-- The place of a bench: its environment and naturals, with no role and no child. The decision
reads an action and a told check there as a group reads them at its place. -/
def Bench.place (bench : Bench I) : LocalPlace I :=
  ⟨bench.environment, fun _ _ => none, bench.naturals, []⟩

/-- **The environment of the decision's code against the bench of the fold.** The description
has the naturals of `source`; the families are the same; a slot of the description holds the
same filler; and the slot after them of each call site of `final` holds a meaning that decides
as the decision of the child at the site's protocol. -/
structure Benched (source : Place) (bench : Bench I) (environment : Environment I)
    (final : List CallSite) : Prop where
  naturals : bench.naturals.length = source.naturals
  families : environment.families = bench.environment.families
  slots : ∀ slot < source.slots.length,
    environment.slots[slot]? = bench.environment.slots[slot]?
  calls : ∀ index site, final[index]? = some site →
    ∃ callee decision, environment.slots[source.slots.length + index]? = some callee ∧
      bench.children[site.protocol]? = some decision ∧
      ∀ sizes claim transcript,
        decidingOf I (callee sizes [claim, transcript]) =
          decidingOf I (decision sizes claim transcript)

/-- The environment of the code is linked to the place of the bench, at no call site. -/
theorem Benched.linked {source : Place} {bench : Bench I} {environment : Environment I}
    {final : List CallSite} (benched : Benched source bench environment final) :
    Linked source bench.place environment [] :=
  ⟨benched.naturals, benched.families, benched.slots, fun index site found => by simp at found⟩

/-- The meaning of an action at a bench is its value at the place of the bench. -/
theorem actionMeaning_place (bench : Bench I) (indices : List Nat)
    (values : List (Val I.carrier)) (action : Action) :
    actionMeaning bench indices values action = bench.place.action indices values action := by
  cases action <;> rfl

/-! ## The statement -/

/-- **Code decides as a step of the fold**, reading a transcript: read as deciding, whatever
follows the code and whatever follows the step are one, where what follows agrees at every
values of the code and of the fold that read the transcript at the scope after, from the entry
of that scope. -/
def Decided (environment : Environment I) (naturals indices : List Nat)
    (transcript : Val I.carrier) (code : List Statement)
    (run : Process I (Nat × List (Val I.carrier))) (after : CodeScope)
    (values : List (Val I.carrier)) : Prop :=
  ∀ (rest : List Statement) (result : Nat)
    (next : Nat × List (Val I.carrier) → OptionT (OracleComp (Asks I)) (Val I.carrier)),
    (∀ later held, Reading after later held transcript →
      decidingOf I (evalStatements I environment naturals rest result indices later) =
        next (after.entry, held)) →
    decidingOf I (evalStatements I environment naturals (code ++ rest) result indices values) =
      decidingOf I run >>= next

variable {environment : Environment I} {naturals indices : List Nat}
  {transcript : Val I.carrier}

/-- No code decides as the step that does nothing. -/
theorem Decided.nil {scope : CodeScope} {values held : List (Val I.carrier)}
    (reading : Reading scope values held transcript) :
    Decided environment naturals indices transcript [] (pure (scope.entry, held)) scope
      values := by
  intro rest result next agree
  rw [List.nil_append, decidingOf_pure, pure_bind]
  exact agree values held reading

/-- Code and then code decides as a step and then what follows it. -/
theorem Decided.append {first second : List Statement}
    {run : Process I (Nat × List (Val I.carrier))}
    {then_ : Nat × List (Val I.carrier) → Process I (Nat × List (Val I.carrier))}
    {middle after : CodeScope} {values : List (Val I.carrier)}
    (one : Decided environment naturals indices transcript first run middle values)
    (two : ∀ later held, Reading middle later held transcript →
      Decided environment naturals indices transcript second (then_ (middle.entry, held)) after
        later) :
    Decided environment naturals indices transcript (first ++ second) (run >>= then_) after
      values := by
  intro rest result next agree
  rw [List.append_assoc, one (second ++ rest) result
    (fun out => decidingOf I (then_ out) >>= next), decidingOf_bind, bind_assoc]
  intro later held reading
  exact two later held reading rest result next agree

/-- A value that the fold gives and binds, read as deciding and then the rest. -/
theorem decidingOf_map_bind {α β γ : Type} (change : α → β) (process : Process I α)
    (next : β → OptionT (OracleComp (Asks I)) γ) :
    decidingOf I (change <$> process) >>= next =
      decidingOf I process >>= fun value => next (change value) := by
  rw [map_eq_bind_pure_comp, decidingOf_bind, bind_assoc]
  simp only [Function.comp_apply, decidingOf_pure, pure_bind]

/-! ## The values at positions -/

/-- Positions that have values give them. -/
theorem at?_found {values found : List (Val I.carrier)} {positions : List Nat}
    (here : valuesAt values positions = some found) :
    (at? values positions : Process I (List (Val I.carrier))) = pure found := by
  unfold at?
  rw [here]
  rfl

/-- What follows the values at positions is read at the values that the positions have. -/
theorem deciding_at?_congr {β : Type} (values : List (Val I.carrier)) (positions : List Nat)
    (first second : List (Val I.carrier) → OptionT (OracleComp (Asks I)) β)
    (same : ∀ found, valuesAt values positions = some found → first found = second found) :
    decidingOf I (at? values positions) >>= first =
      decidingOf I (at? values positions) >>= second := by
  unfold at?
  cases found : valuesAt values positions with
  | none => rfl
  | some yielded =>
    change first yielded = second yielded
    exact same yielded found

/-! ## The steps that read, compute and check -/

/-- **A read of the transcript**: the code that reads the next entry decides as the fold's
read of it, and binds the entry. -/
theorem read_decided {scope : CodeScope} {values held : List (Val I.carrier)}
    (reading : Reading scope values held transcript) (type : Ty) :
    Decided environment naturals indices transcript [scope.read type]
      ((fun value => (scope.entry + 1, value :: held)) <$> entryAt transcript scope.entry)
      scope.bind.taken values := by
  intro rest result next agree
  rw [List.singleton_append, evalStatements_cons, decidingOf_bind, CodeScope.read,
    evalStatement_compute, decides_entry environment naturals indices values _ _ transcript
      reading.position, decidingOf_map_bind]
  refine congrArg _ (funext fun value => ?_)
  exact agree (value :: values) (value :: held) ((reading.bind value).same rfl rfl rfl rfl)

/-- **A computation of every role**: the code of the action decides as the fold's action, and
binds its value. -/
theorem shared_decided {source : Place} {bench : Bench I} {final : List CallSite}
    (benched : Benched source bench environment final) {scope : CodeScope}
    {values held : List (Val I.carrier)} (reading : Reading scope values held transcript)
    {action : Action} {statement : Statement}
    (written : ActionScoped source indices.length action)
    (built : action.code scope = .ok statement) :
    Decided environment bench.naturals indices transcript [statement]
      ((fun value => (scope.entry, value :: held)) <$> actionMeaning bench indices held action)
      scope.bind values := by
  intro rest result next agree
  have same := benched.linked.action reading.tied indices action statement written built
  simp only [Bench.place, List.append_nil] at same
  rw [List.singleton_append, evalStatements_cons, decidingOf_bind, same, decidingOf_map_bind,
    actionMeaning_place]
  refine congrArg _ (funext fun value => ?_)
  exact agree (value :: values) (value :: held) (reading.bind value)

end

end Demonstrandum.Source
