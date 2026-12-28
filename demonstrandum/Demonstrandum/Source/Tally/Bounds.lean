module

public import Demonstrandum.Source.Tally.Counts
public import Demonstrandum.Source.Tally.Total

/-!
# The bounds of a stage's hearing, each from a tally of its description

For a checked stage and the hearer that projection gives of it (`StageHears`), at sizes at which a
tally is some: the coins of its blocks (`StageHears.permits`), its blocks (`StageHears.blocks`),
the values that it hears (`StageHears.heard`), and that what it hears on the way to an end reads
back (`StageHears.readable`). The tallies of the blocks and of the values heard refuse nothing, so
a stage has each of them at its sizes (`StageHears.tally_isSome`), and so does the demand of
coins, of which a width and a test of its types are asked. That of the types heard refuses what is
outside its test, so that it is some is asked.

At given sizes a tally is computed, and its value is the bound. At a symbolic count of rounds the
author states the value in closed form, and proves it from what one round does to the tally
(`foldlM_along`).
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

/-! ## Tallies that refuse nothing -/

/-- The tally of the blocks refuses nothing. -/
theorem blockTally_refusesNothing : RefusesNothing blockTally :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The tally of the values heard refuses nothing. -/
theorem heardTally_refusesNothing : RefusesNothing heardTally :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The demand of coins refuses nothing. -/
theorem demandTally_refusesNothing : RefusesNothing demandTally :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## A stage at its sizes -/

/-- **A stage as projection reads it**: checked, with this hearer, at as many sizes as it has
naturals. Each is a fact of data that does not read the sizes. Of the statements below only
`StageHears.tally_isSome` reads the last, for a bound starts from a tally that is some, and at
another number of sizes a tally is none. -/
structure StageHears (v : Vocabulary) (stage : ResolvedDescription) (hearer : Resolved)
    (sizes : List Nat) : Prop where
  checked : stage.checked v = true
  found : stage.hearer? v = some hearer
  sized : sizes.length = naturalsOf stage

namespace StageHears

variable {stage : ResolvedDescription} {hearer : Resolved} {sizes : List Nat}

/-- **A stage has every tally that refuses nothing**: that its description is walked by the fold
is a fact of the check. -/
theorem tally_isSome {S : Type} {t : Tally S} (hears : StageHears v stage hearer sizes)
    (total : RefusesNothing t) (s : S) : (stage.tally t sizes s).isSome :=
  ResolvedDescription.tally_isSome total stage hears.checked
    (ResolvedDescription.hearer_spec hears.found).1 sizes hears.sized s

/-- **The coins**: where the widest run of the stage's demand is within a width and each of its
types is ok, no block has more coins than the width, each of a type that is ok. -/
theorem permits (hears : StageHears v stage hearer sizes) (read : Reader I Message)
    {ok : GroundTy → Bool} {width : Nat} {demand : Demand}
    (folded : stage.tally demandTally sizes {} = some demand) (wide : demand.widest ≤ width)
    (each : ∀ type ∈ demand.types, ok type = true) (claim : Val I.carrier) :
    (hearingOfBy I read (meaning I hearer sizes [claim])).permits
      (fun type => ok type.val = true) width :=
  (hearer_tells (demandTally_tells read ok width) hears.checked hears.found claim {} demand
    folded ⟨⟨wide, each⟩, trivial⟩ fun _ => ⟨⟨wide, each⟩, trivial⟩).2

/-- **The blocks**: at most as many as the tally has. -/
theorem blocks (hears : StageHears v stage hearer sizes) (read : Reader I Message)
    {last : Nat × Bool} (folded : stage.tally blockTally sizes (0, false) = some last)
    (claim : Val I.carrier) :
    (hearingOfBy I read (meaning I hearer sizes [claim])).blocksAtMost (blocksOf last) := by
  have within : ∀ hearing : Hearing Message (CoinTypeOf v) (CoinOf I) (Val I.carrier),
      (∃ ended, hearing = .done ended) ∨ hearing = .reject →
      BlocksWithin (blocksOf last) last hearing := by
    intro hearing ends
    refine ⟨le_rfl, ?_⟩
    rcases ends with ⟨_, rfl⟩ | rfl <;> split <;> trivial
  have told := hearer_tells (blockTally_tells read (blocksOf last)) hears.checked hears.found
    claim (0, false) last folded (within _ (.inr rfl)) fun _ => within _ (.inl ⟨_, rfl⟩)
  exact told.2

/-- **The values heard**: at most as many as the tally has. -/
theorem heard (hears : StageHears v stage hearer sizes) (read : Reader I Message) {last : Nat}
    (folded : stage.tally heardTally sizes 0 = some last) (claim : Val I.carrier) :
    (hearingOfBy I read (meaning I hearer sizes [claim])).heardAtMost last :=
  (hearer_tells (heardTally_tells read last) hears.checked hears.found claim 0 last
    folded ⟨le_rfl, trivial⟩ fun _ => ⟨le_rfl, trivial⟩).2

/-- **What is heard reads back**, where each type heard does. -/
theorem readable (hears : StageHears v stage hearer sizes) (profile : Nat)
    (folded : (stage.tally (typeTally readsBackAlways) sizes ()).isSome) (claim : Val I.carrier) :
    (hearingOfBy I (decode I.carrier) (meaning I hearer sizes [claim])).HearsOnly
      (ReadsBack (I := I) profile) := by
  obtain ⟨last, folded⟩ := Option.isSome_iff_exists.mp folded
  refine hearer_tells (typeTally_tells _ fun _ always _ _ => decode_readsBack profile always)
    hears.checked hears.found claim () last folded ?_ ?_
  · intro path _ reached
    cases path <;> cases reached
  · exact fun _ => Hearing.HearsOnly.done _

end StageHears

/-! ## The rounds of a loop at a symbolic count -/

/-- **A tally over the rounds of a loop, in closed form**: what it is after each count of rounds,
from what a round does to it. -/
theorem foldlM_along {S : Type} {fold : S → Nat → Option S} (after : Nat → S)
    (each : ∀ round, fold (after round) round = some (after (round + 1))) :
    (count : Nat) → (List.range count).foldlM fold (after 0) = some (after count)
  | 0 => rfl
  | count + 1 => by
    rw [List.range_succ, List.foldlM_append, foldlM_along after each count]
    simp [each]

end

end Demonstrandum.Source
