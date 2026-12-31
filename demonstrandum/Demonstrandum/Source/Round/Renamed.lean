module

public import Demonstrandum.Source.Round.Aligned
public import Demonstrandum.Source.Round.Stands

/-!
# A computation in the positions of two groups

The projection writes a computation of everyone once for each group, in the positions of that
group (`Quod.Datum.Expression.rename`, `Quod.Datum.Action.local`). Whatever reads the values in
scope reads them at positions, one by one or as a list. So two renamings of one expression have
the same value at two lists of values, where a position that both have is of the same value
(`Round.evalExpression_renamed`, `Round.actionMeaning_renamed`); and they pass the same check at
two contexts, where such a position is of the same type (`Round.checkExpression_renamed`,
`Round.action_checked`).

With `Round.Aligned` the first says that the public verifiers compute what everyone computes,
and the second that what everyone computes is of the type that the check of the description gave
it, though the check read the joint environment and the computation reads what everyone holds.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- The statement that an action of a description is, where it is checked. -/
def statementOf : Action → Statement
  | .compute type value => .compute type value
  | .call type slot naturals arguments => .call type slot naturals arguments

end

public section

variable {v : Vocabulary} {I : Interpretation v}

/-! ## Positions renamed -/

theorem mapM_ok_cons {ε α β : Type} {rename : α → Except ε β} {item : α} {rest : List α}
    {found : List β} (mapped : (item :: rest).mapM rename = .ok found) :
    ∃ first others, rename item = .ok first ∧ rest.mapM rename = .ok others ∧
      found = first :: others := by
  rw [List.mapM_cons] at mapped
  obtain ⟨first, here, mapped⟩ := Check.of_bind mapped
  obtain ⟨others, later, mapped⟩ := Check.of_bind mapped
  exact ⟨first, others, here, later, (Except.ok.inj mapped).symm⟩

theorem mapM_ok_nil {ε α β : Type} {rename : α → Except ε β} {found : List β}
    (mapped : ([] : List α).mapM rename = .ok found) : found = [] := by
  rw [List.mapM_nil] at mapped
  exact (Except.ok.inj mapped).symm

/-- **The values at positions of two groups** are the same, where a position that both have is of
the same value. -/
theorem valuesAt_renamed {α ε₁ ε₂ : Type} {first : Nat → Except ε₁ Nat}
    {second : Nat → Except ε₂ Nat} {held shown : List α}
    (same : ∀ joint mine theirs, first joint = .ok mine → second joint = .ok theirs →
      held[mine]? = shown[theirs]?) :
    (joints : List Nat) → ∀ {mine theirs : List Nat}, joints.mapM first = .ok mine →
      joints.mapM second = .ok theirs → valuesAt held mine = valuesAt shown theirs
  | [], _, _, viewed, shownAs => by
    rw [mapM_ok_nil viewed, mapM_ok_nil shownAs]
    rfl
  | joint :: rest, _, _, viewed, shownAs => by
    obtain ⟨_, _, here, later, rfl⟩ := mapM_ok_cons viewed
    obtain ⟨_, _, there, after, rfl⟩ := mapM_ok_cons shownAs
    simp only [valuesAt]
    rw [same joint _ _ here there, valuesAt_renamed same rest later after]

/-- The types at positions are the values at them, of a list of types. -/
theorem typesAt_eq (context : List Ty) : (positions : List Nat) →
    typesAt context positions = valuesAt context positions
  | [] => rfl
  | position :: rest => by
    simp only [typesAt, valuesAt, typesAt_eq context rest]
    cases context[position]? <;> cases valuesAt context rest <;> rfl

/-- Positions that are not renamed. -/
theorem mapM_ok {ε : Type} : (positions : List Nat) →
    positions.mapM (fun position => (.ok position : Except ε Nat)) = .ok positions
  | [] => rfl
  | position :: rest => by
    rw [List.mapM_cons, mapM_ok rest]
    rfl

/-- An expression whose positions are not renamed is itself. -/
theorem rename_ok {ε : Type} : (expression : Expression) →
    expression.rename (fun position => (.ok position : Except ε Nat)) = .ok expression
  | .function _ _ arguments => by simp only [Expression.rename, mapM_ok arguments]; rfl
  | .natural _ | .boolean _ | .bytes _ => rfl
  | .tuple items | .sequence items => by simp only [Expression.rename, mapM_ok items]; rfl
  | .project _ _ | .inject _ _ | .handleName _ | .namedHandle _ _ _ => rfl

/-- **The value of an expression in the positions of two groups** is one, where a position that
both have is of the same value. -/
theorem evalExpression_renamed (environment : Environment I) (naturals indices : List Nat)
    {ε₁ ε₂ : Type} {first : Nat → Except ε₁ Nat} {second : Nat → Except ε₂ Nat}
    {held shown : List (Val I.carrier)}
    (same : ∀ joint mine theirs, first joint = .ok mine → second joint = .ok theirs →
      held[mine]? = shown[theirs]?) :
    (expression : Expression) → ∀ {mine theirs : Expression},
      expression.rename first = .ok mine → expression.rename second = .ok theirs →
      evalExpression I environment naturals indices held mine =
        evalExpression I environment naturals indices shown theirs
  | .function key statics arguments, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [evalExpression, valuesAt_renamed same arguments here there]
  | .natural _, _, _, viewed, shownAs | .boolean _, _, _, viewed, shownAs
  | .bytes _, _, _, viewed, shownAs => by
    cases viewed
    cases shownAs
    rfl
  | .tuple items, _, _, viewed, shownAs | .sequence items, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [evalExpression, valuesAt_renamed same items here there]
  | .project source position, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [evalExpression, same source _ _ here there]
  | .inject position payload, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [evalExpression, same payload _ _ here there]
  | .handleName handle, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [evalExpression, same handle _ _ here there]
  | .namedHandle kind statics name, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [evalExpression, same name _ _ here there]

/-- **The check of an expression in the positions of two groups** is one, where a position that
both have is of the same type. -/
theorem checkExpression_renamed (place : Place) (indices : Nat) (type : Ty)
    {ε₁ ε₂ : Type} {first : Nat → Except ε₁ Nat} {second : Nat → Except ε₂ Nat}
    {context types : List Ty}
    (same : ∀ joint mine theirs, first joint = .ok mine → second joint = .ok theirs →
      context[mine]? = types[theirs]?) :
    (expression : Expression) → ∀ {mine theirs : Expression},
      expression.rename first = .ok mine → expression.rename second = .ok theirs →
      place.checkExpression indices context type mine =
        place.checkExpression indices types type theirs
  | .function key statics arguments, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [Place.checkExpression, typesAt_eq, valuesAt_renamed same arguments here there]
  | .natural _, _, _, viewed, shownAs | .boolean _, _, _, viewed, shownAs
  | .bytes _, _, _, viewed, shownAs => by
    cases viewed
    cases shownAs
    rfl
  | .tuple items, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [Place.checkExpression, typesAt_eq, valuesAt_renamed same items here there]
  | .sequence items, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [Place.checkExpression, typesAt_eq, valuesAt_renamed same items here there,
      ← (List.mapM_eq_ok_iff_forall₂.mp here).length_eq,
      ← (List.mapM_eq_ok_iff_forall₂.mp there).length_eq]
  | .project source position, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [Place.checkExpression, same source _ _ here there]
  | .inject position payload, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [Place.checkExpression, same payload _ _ here there]
  | .handleName handle, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [Place.checkExpression, same handle _ _ here there]
  | .namedHandle kind statics name, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    simp only [Place.checkExpression, same name _ _ here there]


/-! ## An action in the positions of two groups -/

/-- A call in the positions of two groups. -/
theorem callMeaning_renamed (environment : Environment I) (naturals indices : List Nat)
    {ε₁ ε₂ : Type} {first : Nat → Except ε₁ Nat} {second : Nat → Except ε₂ Nat}
    {held shown : List (Val I.carrier)}
    (same : ∀ joint mine theirs, first joint = .ok mine → second joint = .ok theirs →
      held[mine]? = shown[theirs]?)
    (slot : Nat) (sizes : List Size) {joints mine theirs : List Nat}
    (viewed : joints.mapM first = .ok mine) (shownAs : joints.mapM second = .ok theirs) :
    callMeaning environment naturals indices held slot sizes mine =
      callMeaning environment naturals indices shown slot sizes theirs := by
  simp only [callMeaning, valuesAt_renamed same joints viewed shownAs]

/-- **A computation in the positions of two groups** has one meaning, where a position that both
have is of the same value. -/
theorem actionMeaning_renamed (bench : Bench I) (indices : List Nat)
    {first second : GroupLevels} {held shown : List (Val I.carrier)}
    (same : ∀ joint mine theirs, first.position joint = .ok mine →
      second.position joint = .ok theirs → held[mine]? = shown[theirs]?) :
    (task : Action) → ∀ {mine theirs : Action}, task.local first = .ok mine →
      task.local second = .ok theirs →
      actionMeaning bench indices held mine = actionMeaning bench indices shown theirs
  | .compute type value, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    exact congrArg orEnd (evalExpression_renamed _ _ _ same value here there)
  | .call type slot naturals arguments, _, _, viewed, shownAs => by
    obtain ⟨_, here, rfl⟩ := Except.map_eq_ok.mp viewed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp shownAs
    exact callMeaning_renamed _ _ _ same slot naturals here there

/-- The value of an action where a group runs is its value where the description is decided. -/
theorem action_bench {place : LocalPlace I} {bench : Bench I}
    (environment : place.environment = bench.environment)
    (naturals : place.naturals = bench.naturals) (indices : List Nat)
    (held : List (Val I.carrier)) (action : Action) :
    place.action indices held action = actionMeaning bench indices held action := by
  cases action <;> simp only [LocalPlace.action, actionMeaning, environment, naturals]

/-- The meaning of an action is that of its statement. -/
theorem evalStatement_statementOf (bench : Bench I) (indices : List Nat)
    (values : List (Val I.carrier)) (action : Action) :
    evalStatement I bench.environment bench.naturals (statementOf action) indices values =
      actionMeaning bench indices values action := by
  cases action <;> rfl

/-- **The check of an action holds in the positions of a group** that holds what the action
reads, at the types of what the group holds: the check of the description read the joint
environment. The action binds one value, of the type of its statement, for its readers. -/
theorem action_checked {d : Description} {indices : Nat} {context after : List Bound}
    {readers : Holders} {effects : Interface} {task : Action}
    (typed : Joint.action d indices context readers effects task = .ok after)
    {everyone : GroupLevels} {types : List Ty}
    (same : ∀ joint theirs, everyone.position joint = .ok theirs →
      (context.map (·.type))[joint]? = types[theirs]?)
    {shown : Action} (viewed : task.local everyone = .ok shown) :
    after = ⟨readers, (statementOf shown).type⟩ :: context ∧
      d.place.checkStatement effects indices types (statementOf shown) = .ok () := by
  have renamed (joint mine theirs : Nat)
      (first : (fun position => (.ok position : Except Unit Nat)) joint = .ok mine)
      (second : everyone.position joint = .ok theirs) :
      (context.map (·.type))[mine]? = types[theirs]? := by
    cases first
    exact same joint theirs second
  cases task with
  | compute type value =>
    simp only [Joint.action] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, checked, typed⟩ := Check.of_bind typed
    cases typed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp viewed
    refine ⟨rfl, ?_⟩
    change d.place.checkExpression indices types type _ = .ok ()
    rw [← checkExpression_renamed d.place indices type renamed value (rename_ok value) there]
    exact checked
  | call type slot naturals arguments =>
    simp only [Joint.action] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, checked, typed⟩ := Check.of_bind typed
    cases typed
    obtain ⟨_, there, rfl⟩ := Except.map_eq_ok.mp viewed
    refine ⟨rfl, ?_⟩
    simp only [statementOf, Place.checkStatement, typesAt_eq] at checked ⊢
    rw [← valuesAt_renamed renamed arguments (mapM_ok arguments) there]
    exact checked

end

end Demonstrandum.Source.Round
