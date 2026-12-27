module

public import Demonstrandum.Bridge.World.RandomOracle

/-!
# The answers that a state of a world holds

A random function draws a value where it is asked first, and gives that value wherever it is asked
again. So its state holds each answer that it gave.

**A state holds an answer** to an operation where the world gives it for certain and is then in the
state as it was (`World.Holds`).

**A world remembers** (`World.Remembers`) where

- its first state holds no answer;
- the state after an answer holds that answer and what the state before it held, and nothing else;
- it may give any answer to an operation to which its state holds no other.

The last part says what may happen, and not how likely it is.

A random function remembers where no two operations ask it at one input (`Ideal.Port.remembers`),
and nowhere else (`Ideal.Port.remembers_iff`): where two do, the state after an answer to one of
them holds it for the other too.

- The services of a unit in a catalogue remember, since it is asked of each unit that no two
  operations of one service ask its function at one input (`PlacedUnit.Lawful`). So do two hashes of
  the library that no catalogue has, that of a claim and a commitment and that of a group element
  and a message (`QuodLibraryTests.Hash.Remembers`).
- That of the assembly `QuodLibraryTests.Hash.Shared.shared` does not, since two operations ask it
  at one input. So there is no law that every service that can be installed (`Ideal.Recipe`)
  remembers, and a law that needs it of the services of an assembly has it as a premise.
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

/-- **A world remembers what it answered, and is free where it answered nothing.** -/
structure Remembers (world : World I keys) : Prop where
  /-- The first state holds no answer. -/
  fresh : ∀ operation reply, ¬ world.Holds operation reply world.initial
  /-- The state after an answer holds that answer and what the state before it held, and nothing
  else. -/
  after : ∀ {operation reply state next},
    (reply, next) ∈ support ((world.handler operation).run state) →
      ∀ other held, world.Holds other held next ↔ world.Holds other held state ∨
        (⟨other, held⟩ : (operation : {operation : Operation I // within keys operation = true}) ×
          El I.carrier operation.val.reply) = ⟨operation, reply⟩
  /-- To an operation to which a state holds no other answer, the world may give any. -/
  free : ∀ {operation reply state}, (∀ held, world.Holds operation held state → held = reply) →
    ∃ next, (reply, next) ∈ support ((world.handler operation).run state)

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

/-- **A random function whose operations have their inputs apart remembers.** -/
theorem Port.remembers
    (apart : ∀ first second : {operation : Operation I // within keys operation = true},
      (port.project first).val = (port.project second).val → first = second) :
    port.world.Remembers where
  fresh operation reply holds := by
    obtain ⟨value, has, -⟩ := (port.holds_iff operation reply ∅).mp holds
    cases has
  after {operation reply table next} possible other given := by
    refine (port.holds_iff other given next).trans (Iff.trans ?_
      (or_congr_left (port.holds_iff other given table).symm))
    obtain ⟨drawn, is, ⟨has, rfl⟩ | ⟨none, rfl⟩⟩ := (port.possible_iff _ _ _ _).mp possible
    · refine ⟨.inl, fun either => either.elim id fun same => ?_⟩
      cases same
      exact ⟨drawn, has, is⟩
    · by_cases same : (port.project other).val = (port.project operation).val
      · cases apart _ _ same
        constructor
        · rintro ⟨value, has, rfl⟩
          cases (QueryCache.cacheQuery_self _ _ _).symm.trans has
          exact .inr (by rw [is])
        · rintro (⟨value, has, -⟩ | same)
          · cases none.symm.trans has
          · cases same
            exact ⟨drawn, QueryCache.cacheQuery_self _ _ _, is⟩
      · have kept := QueryCache.cacheQuery_of_ne table drawn same
        constructor
        · rintro ⟨value, has, is⟩
          exact .inl ⟨value, kept.symm.trans has, is⟩
        · rintro (⟨value, has, is⟩ | one)
          · exact ⟨value, kept.trans has, is⟩
          · cases one
            exact absurd rfl same
  free {operation reply table} free := by
    cases held : (show (X →ₒ Y).QueryCache from table) (port.project operation).val with
    | some value =>
      exact ⟨table, (port.possible_iff _ _ _ _).mpr
        ⟨value, free _ ((port.holds_iff _ _ _).mpr ⟨value, held, rfl⟩), .inl ⟨held, rfl⟩⟩⟩
    | none =>
      exact ⟨_, (port.possible_iff _ _ _ _).mpr
        ⟨cast (port.project operation).property.symm reply, by simp, .inr ⟨held, rfl⟩⟩⟩

/-- **No other random function remembers**: where two operations ask one at one input, the state
after an answer to one of them holds it for the other too. -/
theorem Port.remembers_iff : port.world.Remembers ↔
    ∀ first second : {operation : Operation I // within keys operation = true},
      (port.project first).val = (port.project second).val → first = second := by
  refine ⟨fun remembers first second same => ?_, port.remembers⟩
  obtain ⟨value⟩ : Nonempty Y := inferInstance
  obtain ⟨next, answers⟩ := remembers.free (operation := first)
    (reply := cast (port.project first).property value) (state := port.world.initial)
    fun _ holds => absurd holds (remembers.fresh _ _)
  obtain ⟨given, has, -⟩ :=
    (port.holds_iff _ _ _).mp ((remembers.after answers first _).mpr (.inr rfl))
  rcases (remembers.after answers second _).mp
    ((port.holds_iff second _ next).mpr ⟨given, same ▸ has, rfl⟩) with before | one
  · exact absurd before (remembers.fresh _ _)
  · exact (congrArg (·.1) one).symm

end Port

end Ideal

end

end Demonstrandum
