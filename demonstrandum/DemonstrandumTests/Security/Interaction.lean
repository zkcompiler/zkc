module

import Demonstrandum.Security.StateRestoration

/-! A hearing process on a small interaction whose first coin selects whether a second coin
of another type is said: following it along a path, the coins of a block from one seed, the
replay of heard values from a table, the backward maps folded along a path. Then the middle
of the theory's chain as one term: a round-by-round record of an interaction gives a bound
of its game of state restoration, under a drawing. -/

namespace DemonstrandumTests.Security.Interaction

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-- The coin of a type: a natural up to the type. -/
abbrev Draw (bound : Nat) : Type := Fin (bound + 1)

/-- A value is heard, a bit is said, where the bit is one a coin up to three is said in the
same block, and a second value is heard. -/
def hearing : Hearing Nat Nat Draw (Nat × Nat) :=
  .hear fun first => .coin 1 fun bit =>
    if bit = 1 then .coin 3 fun _ => .hear fun second => .done (first, second)
    else .hear fun second => .done (first, second)

/-! ## A path -/

example : Path.messages ([.heard 5, .coin 1 0, .heard 7] : Path Nat Nat Draw) = [5, 7] := rfl

-- After the first value the process stands at a coin; after the bit zero it hears.
example : (hearing.advance [.heard 5]).map (·.atCoin) = some true := rfl
example : (hearing.advance [.heard 5, .coin 1 0]).map (·.atCoin) = some false := rfl
example : (hearing.advance [.heard 5, .coin 1 1]).map (·.atCoin) = some true := rfl

-- A coin of another type than the node's is no step of the process, nor a value where a
-- coin is said.
example : (hearing.advance [.heard 5, .coin 3 0]).isNone = true := rfl
example : (hearing.advance [.heard 5, .heard 6]).isNone = true := rfl

/-- No path has more than one block: the second coin is of the block of the first. -/
example : hearing.blocksAtMost 1 := by
  intro first bit
  by_cases one : bit = 1 <;> simp [one, Hearing.blocksInside, Hearing.blocksAtMost]

/-- The errors of the blocks of a path sum to the error of its one block, which starts after
the first value: a bound of the error at each first value is a bound of every path. -/
example (keyed : List Nat → ENNReal) (bound : ENNReal) (below : ∀ first, keyed [first] ≤ bound) :
    hearing.errorsAtMost keyed [] bound := by
  intro first
  refine ⟨0, by simpa using below first, fun bit => ?_⟩
  by_cases one : bit = 1 <;> simp [one, Hearing.errorsInside, Hearing.errorsAtMost]

/-! ## The coins of a block from one seed -/

/-- A seed holds a bit and a coin up to three; a coin of any other type has no draw. -/
def draw : Nat → (type : Nat) → Fin 2 × Fin 4 → Option (Draw type) := fun _ type seed =>
  if bit : type = 1 then some (bit ▸ seed.1)
  else if wide : type = 3 then some (wide ▸ seed.2)
  else none

/-- The hearing process after the first value. -/
def atBlock : Hearing Nat Nat Draw (Nat × Nat) :=
  .coin 1 fun bit =>
    if bit = 1 then .coin 3 fun _ => .hear fun second => .done (5, second)
    else .hear fun second => .done (5, second)

-- The first coin selects how many coins the block has.
example : ((atBlock.blockFrom draw 0 (0, 2)).map (·.1.length)) = some 1 := rfl
example : ((atBlock.blockFrom draw 0 (1, 2)).map (·.1.length)) = some 2 := rfl

/-! ## The replay of heard values from a table -/

/-- A table with one seed at every key. -/
def table (seed : Fin 2 × Fin 4) : List Nat → Id (Fin 2 × Fin 4) := fun _ => pure seed

-- A full path: the coins come from the cell at the first value, and the transcript is the
-- process's.
example : ((replay draw (table (1, 2)) hearing [] [5, 7]).run.map fun replayed =>
    (replayed.1.length, Path.messages replayed.1, replayed.2)) = some (4, [5, 7], (5, 7)) := by
  simp [replay, settle, hearing, table, Hearing.blockFrom, draw, Path.messages]

-- Values that are no full path of the process, too few or too many, give nothing.
example : (replay draw (table (1, 2)) hearing [] [5]).run.isNone = true := by
  simp [replay, settle, hearing, table, Hearing.blockFrom, draw]
example : (replay draw (table (1, 2)) hearing [] [5, 7, 9]).run.isNone = true := by
  simp [replay, settle, hearing, table, Hearing.blockFrom, draw]

/-! ## The middle of the chain, as one term -/

/-- An interaction that accepts only a claim that holds. -/
def honest : Interaction Nat Nat Draw Bool (Nat × Nat) Unit where
  hearing := fun _ => hearing
  accepts := fun claim _ _ => claim = true

/-- Backward maps that keep a candidate. -/
def keeps : Backward Nat Nat Draw Bool Unit Unit Unit Unit where
  step := fun _ _ _ candidate => some candidate
  first := fun _ candidate => some candidate
  last := fun _ _ _ witness => some witness

theorem keeps_along (claim : Bool) (segment before : Path Nat Nat Draw) (candidate : Unit) :
    keeps.along claim before segment candidate = some candidate := by
  induction segment generalizing before with
  | nil => rfl
  | cons step rest kept =>
    show (keeps.along claim (before ++ [step]) rest candidate).bind _ = _
    rw [kept]
    rfl

/-- The interaction is round by round sound with no error: the predicate is that the claim
holds, which no coin changes. -/
noncomputable def sound :
    RoundByRound honest (fun claim (_ : Unit) => claim = true) (fun _ (_ : Unit) => True) keeps
      (fun _ _ => 0) where
  holds := fun claim _ _ => claim = true
  start := fun _ candidate held => ⟨candidate, rfl, held⟩
  heard := fun _ _ _ candidate held => ⟨candidate, rfl, held⟩
  finish := fun _ _ _ _ witness _ accepted _ => ⟨witness, rfl, accepted⟩
  bound := fun claim path _ _ _ =>
    le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun drawn _ lost =>
      lost.choose_spec.2 ⟨lost.choose, keeps_along claim drawn.1 path _, lost.choose_spec.1⟩)

/-- A drawing whose seed gives no coin: every run rejects, so it is within the ratio zero.
The law is asked only where a block starts. -/
noncomputable def refuses : Drawing Nat Draw where
  Seed := Bool
  draw := fun _ _ _ => none
  ratio := 0
  within := fun block starts event => by
    cases block with
    | coin type next =>
      refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun seed _ drawn => ?_)
        (by simp)
      obtain ⟨coins, after, found, _⟩ := drawn
      simp [Hearing.blockFrom] at found
    | done _ | reject | hear _ => simp [Hearing.atCoin] at starts

/-- The chain from the protocol's lemma to a bound of its game, with no target left. -/
noncomputable example :
    Route (honest.stateRestoration refuses (fun claim (_ : Unit) => claim = true)
      (fun _ (_ : Unit) => True) keeps.extract) [] :=
  .ofBounded (sound.stateRestoration refuses 1
    (fun _ first bit => by
      by_cases one : bit = 1 <;> simp [one, Hearing.blocksInside, Hearing.blocksAtMost])
    0 fun _ _ => le_rfl)

end DemonstrandumTests.Security.Interaction
