module

public import Demonstrandum.Source.Unsized.Site
public import Demonstrandum.Source.Unsized.Speaking.Wire

/-!
# A loop, at the types that its values are written at

What a loop carries has a type at each round, written in the rounds that are done and those that
are left. A round reads what it is given at its type where one more round is left
(`Ty.atCarried`), and gives its values at the type of the next round (`Ty.atNext`). What holds
between the rounds is said of typed values where everyone holds them, at a type in the rounds that
are done, and of values without lengths where a role has them alone (`Between`). So a round finds
and leaves its values written at the types that its own nodes have there, and no length is
compared.

A sequence that a loop reads is known without its length (`Reading`), and a round finds its item at
the type of the round.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum Demonstrandum.Unsized OracleSpec OracleComp

@[expose] public section

section Types

variable (naturals indices : List Nat) (families : List (List Nat → GroundTy))

theorem evalAll_atRound (done left : Size) (types : List Ty) :
    Ty.evalAll naturals families indices (types.map (·.atRound done left)) =
      Ty.evalAll naturals families
        (done.eval naturals indices :: left.eval naturals indices :: indices) types := by
  rw [Ty.evalAll_eq_map, Ty.evalAll_eq_map, List.map_map]
  exact List.map_congr_left fun type _ => Ty.eval_atRound done left type naturals families indices

theorem evalAll_atCarried (round left : Nat) (types : List Ty) :
    Ty.evalAll naturals families (round :: left :: indices) (types.map (·.atCarried)) =
      Ty.evalAll naturals families (round :: (left + 1) :: indices) types := by
  rw [Ty.evalAll_eq_map, Ty.evalAll_eq_map, List.map_map]
  exact List.map_congr_left fun type _ =>
    Ty.eval_atCarried type naturals families round left indices

theorem evalAll_atNext (round : Nat) (types : List Ty) :
    Ty.evalAll naturals families (round :: indices) (types.map (·.atNext)) =
      Ty.evalAll naturals families ((round + 1) :: indices) types := by
  rw [Ty.evalAll_eq_map, Ty.evalAll_eq_map, List.map_map]
  exact List.map_congr_left fun type _ => Ty.eval_atNext type naturals families round indices

end Types

/-- How a value that a loop carries is known between the rounds: a typed value, at a type in the
rounds that are done, or a value without lengths. -/
inductive Between where
  | typed (type : Nat → GroundTy)
  | loose (shape : Shape)

/-- What is known of values after some rounds. -/
def Between.Values (carrier : Carriers) (round : Nat) : List Between → Type
  | [] => Unit
  | .typed type :: rest => El carrier (type round) × Between.Values carrier round rest
  | .loose shape :: rest => shape.Value carrier × Between.Values carrier round rest

/-- The values that are known so, where the types of the loop are these. -/
def Between.write {carrier : Carriers} (round : Nat) : (ways : List Between) → List GroundTy →
    Between.Values carrier round ways → List (Val carrier)
  | .typed type :: rest, _ :: types, known =>
    encode carrier (type round) known.1 :: Between.write round rest types known.2
  | .loose shape :: rest, type :: types, known =>
    shape.write type known.1 :: Between.write round rest types known.2
  | _, _, _ => []

/-- A sequence that a loop reads: the shape of its items, the type of each by its place, and the
items. -/
structure Reading (carrier : Carriers) where
  shape : Shape
  type : Nat → GroundTy
  items : Nat → shape.Value carrier

/-- The sequence as it stands in scope, of as many items as there are rounds. -/
def Reading.whole {carrier : Carriers} (one : Reading carrier) (count : Nat) : Val carrier :=
  (Shape.sequence one.shape).write (.sequence count fun place => one.type place) one.items

/-- What a round finds of it. -/
def Reading.item {carrier : Carriers} (one : Reading carrier) (round : Nat) : Val carrier :=
  one.shape.write (one.type round) (one.items round)

variable {v : Vocabulary} {I : Interpretation v} [∀ type, SampleableType (CoinOf I type)]
  {talk : Talk I} {indices : List Nat} {node : LayoutNode} {rest : List LayoutNode}
  {joint : List (Val I.carrier)} {after : List (Val I.carrier) → Prop}
  {binds : List Bound} {wire : List Ty}

omit [∀ type, SampleableType (CoinOf I type)] in
/-- Sequences that stand in scope have an item at every round, which is what a round finds. -/
theorem itemsOf_reads {count : Nat} : ∀ {over : List Nat} {reads : List (Reading I.carrier)},
    valuesAt joint over = some (reads.map (·.whole count)) →
    (∀ position ∈ over, ∃ fields, joint[position]? = some (.sequence fields) ∧
      count ≤ fields.size) ∧
    ∀ round, round < count → itemsOf joint over round = reads.map (·.item round)
  | [], [], _ => ⟨fun _ member => (nomatch member), fun _ _ => rfl⟩
  | [], _ :: _, found => nomatch found
  | position :: rest, reads, found => by
    simp only [valuesAt] at found
    split at found
    · rename_i value others here later
      cases reads with
      | nil => cases found
      | cons one reads =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj found)
        obtain ⟨wide, items⟩ := itemsOf_reads later
        refine ⟨fun other member => ?_, fun round below => ?_⟩
        · rcases List.mem_cons.mp member with rfl | member
          · exact ⟨_, here, (Array.size_ofFn ..).ge⟩
          · exact wide other member
        · refine congrArg₂ List.cons ?_ (items round below)
          simp only [here, Reading.whole, Shape.write, Reading.item]
          rw [Array.getElem?_eq_getElem (by simpa using below), Option.getD_some,
            Array.getElem_ofFn]
    · cases found

/-- **A loop**, from what holds of the values that it carries after some rounds. Each round finds
them at the types that it reads them at, and leaves the next ones at the types that the check asks
of it; behind them it finds the items of the sequences that the loop reads. -/
theorem Talk.Speaks.rounds {size : Size} {carried : List Carried} {over : List Nat}
    {inner : Protocol} {nodes : List LayoutNode} {positions : List Nat} {count : Nat}
    (shape : node = .node (.loop size carried over inner) binds wire [.mk nodes positions])
    (binding : bindsLoop talk.has carried binds = true)
    (readerBinding : bindsLoop (fun _ => false) carried binds = true)
    (within : size.wellScoped talk.site.bench.naturals.length indices.length = true)
    (counted : size.tidy talk.site.bench.naturals indices = count) (ways : List Between)
    (reads : List (Reading I.carrier))
    (stood : valuesAt joint over = some (reads.map (·.whole count)))
    (state : (round : Nat) → Between.Values I.carrier round ways → Prop)
    (initial : Between.Values I.carrier 0 ways)
    (found : valuesAt joint (carried.map (·.initial)) = some (Between.write 0 ways
      (Ty.tidyAll talk.site.bench.naturals [] indices
        ((carried.map (·.type)).map (·.atRound (.literal 0) size))) initial))
    (starts : state 0 initial)
    (each : ∀ round, round < count → ∀ current, state round current →
      talk.Speaks (round :: (count - round - 1) :: indices) nodes ((Between.write round ways
        (Ty.tidyAll talk.site.bench.naturals [] (round :: (count - round - 1) :: indices)
          ((carried.map (·.type)).map (·.atCarried))) current).reverse ++
            ((reads.map (·.item round)).reverse ++ joint))
        fun last => ∃ next, valuesAt last positions = some (Between.write (round + 1) ways
          (Ty.tidyAll talk.site.bench.naturals [] (round :: (count - round - 1) :: indices)
            ((carried.map (·.type)).map (·.atNext))) next) ∧ state (round + 1) next)
    (later : ∀ fields finals, state count finals → talk.Speaks indices rest
      (.sequence fields :: (Between.write count ways (Ty.tidyAll talk.site.bench.naturals [] indices
        ((carried.map (·.type)).map (·.atRound size (.literal 0)))) finals).reverse ++ joint)
      after) :
    talk.Speaks indices (node :: rest) joint after := by
  have zero : (Size.literal 0).eval talk.site.bench.naturals indices = 0 := Size.eval_literal _ _ 0
  have bound : size.eval talk.site.bench.naturals indices = count := by rw [← Size.tidy_eq, counted]
  refine .loop shape binding readerBinding ((sized_tidy within).trans (by rw [counted]))
    (fun round current => ∃ known, current = Between.write round ways (Ty.evalAll
      talk.site.bench.naturals [] (round :: (count - round) :: indices) (carried.map (·.type)))
        known ∧ state round known) found
    ⟨initial, by rw [Ty.tidyAll_eq, evalAll_atRound, zero, bound, Nat.sub_zero], starts⟩
    (itemsOf_reads stood).1 (fun round current below known => ?_) (fun fields finals known => ?_)
  · obtain ⟨current, rfl, known⟩ := known
    have left : count - round = count - round - 1 + 1 := by omega
    have here := each round below current known
    simp only [Ty.tidyAll_eq, evalAll_atCarried, evalAll_atNext] at here
    rw [left, Nat.sub_add_eq, Nat.add_sub_cancel, (itemsOf_reads stood).2 round below]
    exact Talk.Speaks.mono here fun _ ⟨next, gave, holds⟩ => ⟨_, gave, next, rfl, holds⟩
  · obtain ⟨finals, rfl, known⟩ := known
    have here := later fields finals known
    rw [Ty.tidyAll_eq, evalAll_atRound, zero, bound] at here
    rwa [Nat.sub_self]

end

end Demonstrandum.Source.Law
