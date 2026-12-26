module

public import Demonstrandum.Bridge.World.RandomOracle
public import Demonstrandum.Semantics.Spec.Answered

/-!
# The answers that a state of a world holds

A random function draws a value where it is asked first, and gives that value wherever it is asked
again. So its state holds each answer that it gave.

- **A state holds an answer** to an operation where the world gives it for certain and is then in
  the state as it was (`World.Holds`). It *agrees with a function* where each answer that it holds
  is the function's (`World.Agrees`).
- **A world remembers** (`World.Remembers`) where its first state holds nothing, the state after an
  answer holds that answer, and no operation takes away an answer that a state holds. A random
  function remembers (`Ideal.Port.remembers`), and so every service that can be installed does
  (`Ideal.Recipe.remembers`).
- **A world can follow any function** (`World.FollowsAny`) where, from each state that agrees with a
  function, it may answer an operation as the function does and come to a state that agrees too. A
  random function can, where no two operations ask it at one input (`Ideal.Port.followsAny`).

These say what may happen, and not how likely it is.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v} {keys : List OperationKey}

namespace World

/-- **A state holds an answer to an operation**: the world gives it for certain, and the state is as
it was. -/
@[expose] def Holds (world : World I keys)
    (operation : {operation : Operation I // within keys operation = true})
    (reply : El I.carrier operation.val.reply) (state : world.State) : Prop :=
  (world.handler operation).run state = pure (reply, state)

/-- **A state agrees with a function**: each answer that it holds is the function's. A state that
holds nothing agrees with every function. -/
@[expose] def Agrees (world : World I keys) (answer : AnswerFunction I) (state : world.State) :
    Prop :=
  ∀ operation reply, world.Holds operation reply state → answer operation.val = some reply

/-- **A world remembers**: its first state holds no answer, the state after an answer holds that
answer, and no operation takes away an answer that a state holds. -/
structure Remembers (world : World I keys) : Prop where
  fresh : ∀ operation reply, ¬ world.Holds operation reply world.initial
  after : ∀ {operation reply state next},
    (reply, next) ∈ support ((world.handler operation).run state) →
      world.Holds operation reply next
  kept : ∀ {operation reply state other answered next}, world.Holds operation reply state →
    (answered, next) ∈ support ((world.handler other).run state) → world.Holds operation reply next

/-- **A world can follow any function**: from each state that agrees with a function, it may answer
an operation as the function does, and come to a state that agrees with the function too. -/
@[expose] def FollowsAny (world : World I keys) : Prop :=
  ∀ (answer : AnswerFunction I) (operation) (reply) (state), answer operation.val = some reply →
    world.Agrees answer state → ∃ next,
      (reply, next) ∈ support ((world.handler operation).run state) ∧ world.Agrees answer next

end World

namespace Ideal

section Port

variable {X Y : Type} [DecidableEq X] [SampleableType Y] (port : Port I keys X Y)
  (operation : {operation : Operation I // within keys operation = true})
  (reply : El I.carrier operation.val.reply) (table next : (X →ₒ Y).QueryCache)

/-- **What a random function may answer**: the value that its table has at the input, and then the
table is as it was; or any value where the table has none, and then the table has that value. -/
theorem Port.possible_iff :
    (reply, next) ∈ support ((port.world.handler operation).run table) ↔
      ∃ value, cast (port.project operation).property value = reply ∧
        (table (port.project operation).val = some value ∧ next = table ∨
          table (port.project operation).val = none ∧
            next = table.cacheQuery (port.project operation).val value) := by
  rw [Port.answer]
  refine (Set.ext_iff.mp (support_map _ _) _).trans ?_
  cases held : table (port.project operation).val with
  | some there =>
    erw [QueryImpl.withCaching_run_some _ held, support_pure]
    constructor
    · rintro ⟨_, rfl, same⟩
      cases same
      exact ⟨there, rfl, .inl ⟨rfl, rfl⟩⟩
    · rintro ⟨value, rfl, ⟨is, rfl⟩ | ⟨none, -⟩⟩
      · cases is
        exact ⟨(there, next), rfl, rfl⟩
      · cases none
  | none =>
    erw [QueryImpl.withCaching_run_none _ held]
    constructor
    · rintro ⟨result, inside, same⟩
      obtain ⟨value, -, rfl⟩ := (Set.ext_iff.mp (support_map _ _) _).mp inside
      cases same
      exact ⟨value, rfl, .inr ⟨rfl, rfl⟩⟩
    · rintro ⟨value, rfl, ⟨some, -⟩ | ⟨-, rfl⟩⟩
      · cases some
      · refine ⟨(value, _), (Set.ext_iff.mp (support_map _ _) _).mpr ⟨value, ?_, rfl⟩, rfl⟩
        exact (Set.ext_iff.mp (support_uniformSample Y) value).mpr (Set.mem_univ value)

/-- A random function holds an answer where its table has that value at the input. -/
theorem Port.holds_iff : port.world.Holds operation reply table ↔
    ∃ value, table (port.project operation).val = some value ∧
      cast (port.project operation).property value = reply := by
  constructor
  · intro certain
    obtain ⟨value, is, ⟨has, -⟩ | ⟨-, same⟩⟩ :=
      (port.possible_iff operation reply table table).mp (by
        rw [certain]
        exact (Set.ext_iff.mp (support_pure _) _).mpr rfl)
    · exact ⟨value, has, is⟩
    · exact ⟨value, (congrArg (fun table : (X →ₒ Y).QueryCache =>
        table (port.project operation).val) same).trans (QueryCache.cacheQuery_self _ _ _), is⟩
  · rintro ⟨value, has, rfl⟩
    refine (Port.answer port operation table).trans ?_
    erw [QueryImpl.withCaching_run_some _ has]
    rfl

/-- **A random function remembers.** -/
theorem Port.remembers : port.world.Remembers where
  fresh operation reply holds := by
    obtain ⟨value, has, -⟩ := (port.holds_iff operation reply ∅).mp holds
    cases has
  after {operation reply table next} possible := by
    refine (port.holds_iff operation reply next).mpr ?_
    obtain ⟨value, is, ⟨has, rfl⟩ | ⟨-, rfl⟩⟩ := (port.possible_iff _ _ _ _).mp possible
    · exact ⟨value, has, is⟩
    · exact ⟨value, QueryCache.cacheQuery_self _ _ _, is⟩
  kept {operation reply table other answered next} holds possible := by
    obtain ⟨value, has, is⟩ := (port.holds_iff _ _ _).mp holds
    refine (port.holds_iff operation reply next).mpr ⟨value, ?_, is⟩
    obtain ⟨drawn, -, ⟨-, rfl⟩ | ⟨none, rfl⟩⟩ := (port.possible_iff _ _ _ _).mp possible
    · exact has
    · refine (QueryCache.cacheQuery_of_ne _ _ fun same => ?_).trans has
      rw [same, none] at has
      cases has

/-- **A random function whose operations have their inputs apart can follow any function.** -/
theorem Port.followsAny
    (apart : ∀ first second : {operation : Operation I // within keys operation = true},
      (port.project first).val = (port.project second).val → first = second) :
    port.world.FollowsAny := by
  intro answer operation reply (table : (X →ₒ Y).QueryCache) answered agrees
  cases held : table (port.project operation).val with
  | some value =>
    have here := agrees operation _ ((port.holds_iff _ _ _).mpr ⟨value, held, rfl⟩)
    exact ⟨table, (port.possible_iff _ _ _ _).mpr
      ⟨value, Option.some.inj (here.symm.trans answered), .inl ⟨held, rfl⟩⟩, agrees⟩
  | none =>
    have back (reply : El I.carrier operation.val.reply) :
        cast (port.project operation).property
          (cast (port.project operation).property.symm reply) = reply := by simp
    refine ⟨_, (port.possible_iff _ _ _ _).mpr
      ⟨cast (port.project operation).property.symm reply, back reply, .inr ⟨held, rfl⟩⟩, ?_⟩
    intro other given holds
    obtain ⟨value, has, rfl⟩ := (port.holds_iff _ _ _).mp holds
    by_cases same : (port.project other).val = (port.project operation).val
    · cases apart _ _ same
      cases (QueryCache.cacheQuery_self _ _ _).symm.trans has
      exact answered.trans (congrArg some (back reply).symm)
    · exact agrees other _ ((port.holds_iff _ _ _).mpr
        ⟨value, (QueryCache.cacheQuery_of_ne _ _ same).symm.trans has, rfl⟩)

end Port

/-- **Every service that can be installed remembers**, since each is a random function. -/
theorem Recipe.remembers (recipe : Recipe I) : recipe.install.world.Remembers := by
  cases recipe with
  | oracle _ _ _ projection => exact projection.remembers

end Ideal

end

end Demonstrandum
