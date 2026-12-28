module

public import Demonstrandum.Source.Tally.Tells
public import Quod.Description.Demand
public import Demonstrandum.Theory.Transport.Slots
public import Demonstrandum.Theory.Compose.Heard
public import Demonstrandum.Bridge.Line.Speaker
import Demonstrandum.Theory.Compose.Seq

/-!
# Tallies of coins, of blocks, of values heard and of their types

Four tallies, and what each says of a hearing, by the rules of `Demonstrandum.Source.Tells`:

- the demand of coins (`Quod.Datum.demandTally`): where its widest run is within a width and each
  of its types is in a test, no block has more coins than the width, each of a type in the test;
- the blocks (`blockTally`): no path has more than the tally counts;
- the values heard (`heardTally`): no path hears more than the tally counts;
- the types heard, refused outside a test (`typeTally`): where every type heard is known to read
  back from its chunk at all formats (`readsBackAlways`), all that is heard on the way to an end
  does.

A tally is a bound of every path, and need not be the least: it joins two arms part by part. Where
one arm closes a block and the other leaves one open, the join has a closed block and an open one,
two blocks where each path has one.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type}

/-! ## The coins of a block -/

/-- What the demand of coins says: where the widest run is within a width and each type is ok, the
rest of the hearing, with the coins of the open block counted, has no block of more coins than the
width, each of a type that is ok. -/
theorem demandTally_tells (read : Reader I Message) (ok : GroundTy → Bool) (width : Nat) :
    Tells demandTally read (α := Val I.carrier) fun demand hearing =>
      (demand.widest ≤ width ∧ ∀ type ∈ demand.types, ok type = true) ∧
        hearing.permitsWithin (fun type => ok type.val = true) width (width - demand.opened) where
  hearBack _ _ _ step kept := by cases step; exact ⟨kept.1, trivial⟩
  drawBack type s _ step kept := by
    cases step
    exact ⟨⟨(le_max_left _ _).trans kept.1.1, fun other member =>
      kept.1.2 other (Demand.mem_draw_of_mem member)⟩, trivial⟩
  hears type s _ after step kept follows := by
    cases step
    refine ⟨kept.1, fun message => ?_⟩
    dsimp only
    split
    · exact (follows _).2
    · trivial
  draws type s _ after step kept follows := by
    cases step
    have fits : s.opened + 1 ≤ width := (le_max_right _ _).trans kept.1.1
    refine ⟨⟨(le_max_left _ _).trans kept.1.1, fun other member =>
      kept.1.2 other (Demand.mem_draw_of_mem member)⟩, ?_⟩
    rw [show width - s.opened = width - (s.opened + 1) + 1 by omega]
    exact ⟨kept.1.2 type.val (Demand.mem_draw s type.val), fun value => (follows value).2⟩
  joins {first second _} hearing step held := by
    cases step
    obtain ⟨⟨most, each⟩, permitted⟩ := held
    exact ⟨⟨⟨(le_max_left _ _).trans most, fun type member =>
          each type (List.mem_append_left _ member)⟩,
        Hearing.permitsWithin_mono (fun _ same => same) _ permitted le_rfl
          (Nat.sub_le_sub_left (le_max_left _ _) _)⟩,
      ⟨(le_max_right _ _).trans most, fun type member =>
          each type (Demand.mem_join_of_mem_right first member)⟩,
        Hearing.permitsWithin_mono (fun _ same => same) _ permitted le_rfl
          (Nat.sub_le_sub_left (le_max_right _ _) _)⟩

/-! ## The blocks -/

/-- The blocks closed so far, and whether one is open. -/
def blockTally : Tally (Nat × Bool) where
  hear _ | (closed, opened) => some (if opened then closed + 1 else closed, false)
  draw _ | (closed, _) => some (closed, true)
  join | (closed, opened), (closed', opened') => some (max closed closed', opened || opened')

/-- The blocks of a tally: those closed, and the open one. -/
def blocksOf : Nat × Bool → Nat
  | (closed, opened) => if opened then closed + 1 else closed

/-- What the tally of the blocks says: within a bound, what follows has at most the rest. -/
def BlocksWithin {α : Type} (bound : Nat) (s : Nat × Bool)
    (hearing : Hearing Message (CoinTypeOf v) (CoinOf I) α) : Prop :=
  blocksOf s ≤ bound ∧ if s.2 then hearing.blocksInside (bound - blocksOf s)
    else hearing.blocksAtMost (bound - blocksOf s)

/-- What is inside a block that is counted already is at most one block more. -/
theorem blocksInside_succ {α : Type} (hearing : Hearing Message (CoinTypeOf v) (CoinOf I) α)
    {count : Nat} (inside : hearing.blocksInside count) : hearing.blocksAtMost (count + 1) := by
  cases hearing with
  | done _ => trivial
  | reject => trivial
  | hear next => exact fun message => Hearing.blocksAtMost_mono _ (inside message) (Nat.le_succ _)
  | coin _ next => exact inside

/-- What the tally of the blocks says of a hearing (`BlocksWithin`). -/
theorem blockTally_tells (read : Reader I Message) (bound : Nat) :
    Tells blockTally read (α := Val I.carrier) (BlocksWithin bound) where
  hearBack _ s later step held := by
    obtain ⟨closed, opened⟩ := s
    cases step
    cases opened <;> exact ⟨held.1, trivial⟩
  drawBack _ s later step held := by
    obtain ⟨closed, opened⟩ := s
    cases step
    have := held.1
    cases opened <;> refine ⟨?_, trivial⟩ <;> simp [blocksOf] at this ⊢ <;> omega
  hears type s later after step good follows := by
    obtain ⟨closed, opened⟩ := s
    cases step
    have here := good.1
    refine ⟨by cases opened <;> exact here, ?_⟩
    have all : ∀ message, (match read type message with
        | some value => after value
        | none => .reject).blocksAtMost (bound - blocksOf (closed, opened)) := by
      intro message
      split
      · have next := (follows ‹_›).2
        cases opened <;> exact next
      · trivial
    cases opened <;> exact all
  draws type s later after step good follows := by
    obtain ⟨closed, opened⟩ := s
    cases step
    have here := good.1
    cases opened with
    | true => exact ⟨here, fun value => (follows value).2⟩
    | false =>
      simp only [blocksOf, ↓reduceIte] at here
      refine ⟨by simp only [blocksOf, Bool.false_eq_true, ↓reduceIte]; omega, ?_⟩
      simp only [blocksOf, Bool.false_eq_true, ↓reduceIte]
      rw [show bound - closed = bound - (closed + 1) + 1 by omega]
      exact fun value => (follows value).2
  joins {first second joined} hearing step held := by
    obtain ⟨closed, opened⟩ := first
    obtain ⟨closed', opened'⟩ := second
    cases step
    obtain ⟨within, rest⟩ := held
    have each : ∀ (own : Nat) (mine : Bool), own ≤ max closed closed' →
        (mine = true → (opened || opened') = true) → BlocksWithin bound (own, mine) hearing := by
      intro own mine below implied
      cases mine with
      | true =>
        rw [implied rfl] at within rest
        simp only [blocksOf, ↓reduceIte] at within rest
        exact ⟨by simp only [blocksOf, ↓reduceIte]; omega, by
          simp only [blocksOf, ↓reduceIte]
          exact Hearing.blocksInside_mono _ rest (by omega)⟩
      | false =>
        refine ⟨?_, ?_⟩
        · cases both : opened || opened' <;> simp only [both, blocksOf, Bool.false_eq_true,
            ↓reduceIte] at within ⊢ <;> omega
        · simp only [blocksOf, Bool.false_eq_true, ↓reduceIte]
          cases both : opened || opened' with
          | true =>
            simp only [both, blocksOf, ↓reduceIte] at within rest
            exact Hearing.blocksAtMost_mono _ (blocksInside_succ _ rest) (by omega)
          | false =>
            simp only [both, blocksOf, Bool.false_eq_true, ↓reduceIte] at within rest
            exact Hearing.blocksAtMost_mono _ rest (by omega)
    exact ⟨each _ _ (le_max_left _ _) (by simp +contextual),
      each _ _ (le_max_right _ _) (by simp +contextual)⟩

/-! ## The values heard -/

/-- The values heard so far. -/
def heardTally : Tally Nat where
  hear _ heard := some (heard + 1)
  draw _ heard := some heard
  join first second := some (max first second)

/-- What the tally of the values heard says: within a bound, at most the rest is heard. -/
theorem heardTally_tells (read : Reader I Message) (bound : Nat) :
    Tells heardTally read (α := Val I.carrier) fun heard hearing =>
      heard ≤ bound ∧ hearing.heardAtMost (bound - heard) where
  hearBack _ _ _ step held := by
    cases step
    have := held.1
    exact ⟨by omega, trivial⟩
  drawBack _ _ _ step held := by cases step; exact held
  hears type s later after step good follows := by
    cases step
    have here := good.1
    refine ⟨by omega, ?_⟩
    rw [show bound - s = bound - (s + 1) + 1 by omega]
    intro message
    dsimp only
    split
    · exact (follows _).2
    · trivial
  draws type s later after step good follows := by
    cases step
    exact ⟨good.1, fun value => (follows value).2⟩
  joins {first second _} hearing step held := by
    cases step
    exact ⟨⟨(le_max_left _ _).trans held.1, Hearing.heardAtMost_mono _ _ _ held.2 (by omega)⟩,
      ⟨(le_max_right _ _).trans held.1, Hearing.heardAtMost_mono _ _ _ held.2 (by omega)⟩⟩

/-! ## What is heard reads back -/

/-- Types known to read back: the core's formats read back every value of them, whatever the
formats of the primitive types. It holds of the types of a single value and of the empty tuple.
Of a primitive type it cannot; of a sequence, a variant and a tuple of parts it does not say. -/
def readsBackAlways : GroundTy → Bool
  | .bool | .nat | .bounded _ | .bytes | .tuple [] => true
  | _ => false

/-- A test of the types heard. -/
def typeTally (test : GroundTy → Bool) : Tally Unit where
  hear type _ := if test type then some () else none
  draw _ _ := some ()
  join _ _ := some ()

/-- A value that decodes at such a type reads back from its chunk. -/
theorem decode_readsBack (profile : Nat) {type : GroundTy} (always : readsBackAlways type = true)
    {message : Val I.carrier} {value : El I.carrier type}
    (reads : decode I.carrier type message = some value) : ReadsBack profile message := by
  unfold readsBackAlways at always
  split at always
  · cases message <;> first | exact readsBack_bool profile _ | cases reads
  · cases message <;> first | exact readsBack_bounded profile _ | cases reads
  · cases message <;> first | exact readsBack_bounded profile _ | cases reads
  · cases message <;> first | exact readsBack_bytes profile _ | cases reads
  · cases message with
    | tuple items =>
      cases items with
      | nil => exact readsBack_unit profile
      | cons _ _ => cases reads
    | _ => cases reads
  · cases always

/-- What the tally of the types heard says: where every message that reads at a type of the test is
allowed, all that is heard on the way to an end is. -/
theorem typeTally_tells (read : Reader I Message) {test : GroundTy → Bool}
    {allowed : Message → Prop}
    (reads : ∀ type, test type = true → ∀ message value, read type message = some value →
      allowed message) :
    Tells (typeTally test) read (α := Val I.carrier) fun _ hearing =>
      hearing.HearsOnly allowed where
  hearBack _ _ _ _ _ := by
    intro path _ reached
    cases path <;> cases reached
  drawBack _ _ _ _ _ := by
    intro path _ reached
    cases path <;> cases reached
  hears type _ _ after step _ follows := by
    simp only [typeTally] at step
    split at step
    · rename_i passes
      intro path ended reached message inside
      rcases path with _ | ⟨_ | ⟨_, _⟩, rest⟩
      · cases reached
      · rename_i heard
        simp only [Hearing.advance] at reached
        split at reached
        · rename_i value found
          rcases List.mem_cons.mp inside with rfl | inside
          · exact reads type passes _ value found
          · exact follows value rest ended reached message inside
        · rcases rest with _ | ⟨_, _⟩ <;> cases reached
      · cases reached
    · cases step
  draws type _ _ after _ _ follows := by
    intro path ended reached message inside
    rcases path with _ | ⟨_ | ⟨said, value⟩, rest⟩
    · cases reached
    · cases reached
    · simp only [Hearing.advance] at reached
      split at reached
      · rename_i same
        subst same
        exact follows _ rest ended reached message inside
      · cases reached
  joins _ _ held := ⟨held, held⟩

end

end Demonstrandum.Source
