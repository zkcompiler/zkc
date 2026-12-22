module

import Demonstrandum.Semantics.Binders.Adequate
import Demonstrandum.Semantics.Binders.Rules
import Quod.Datum.Equality

/-!
Code with binders at each construct: the body that it gives at levels, against the body written
at positions by hand, and the interpreter at that body against the run of the code at values.
The types of the code are not read here.

Code that binds a variable for each item of a list is read at a list of any length: its body at
a fixed list, the relation of its two readings and its run at every list, and the interpreter at
its body by the two together.
-/

namespace DemonstrandumTests.Semantics.Binders

open Demonstrandum Quod.Datum

/-- Code over two values in scope that uses a call of a slot, a branch on a natural, a branch on
a variant whose second arm exits, a search over two sequences, and code under a package. Each
binder is used later at a distance of its own. -/
def sample {V : Type} (first second : V) : Binders.Code V :=
  .call .nat 0 [.literal 2] [first] fun called =>
  .natural .nat called [.compute .nat (.natural (.literal 0)) .ret, .ret second] fun chosen =>
  .cases .nat second [
      fun payload => .compute .nat (.tuple [payload, chosen]) .ret,
      fun _ => .exit .reject .ret] fun cased =>
  .search .nat (.literal 3) .nat cased [first, second] .bool
      (fun carried => .item fun one => .item fun two =>
        .code (.compute .nat (.tuple [carried, one, two, chosen]) .ret)) fun found =>
  .under .nat (.compute .nat (.tuple [found, first]) .ret) 0 [] [called] cased .ret

-- Where two values are in scope, the first at level 0. In a round of the search the carried
-- value is the latest, then the items from the last sequence back; an arm of the branch on a
-- variant has its payload as the latest; the code under the package is in the scope of its
-- statement.
example : (sample (V := Nat) 0 1).body 2 = .mk [
    .call .nat 0 [.literal 2] [1],
    .branch .nat .natural 0 [
      .mk [.compute .nat (.natural (.literal 0))] 0,
      .mk [] 1],
    .branch .nat .variant 2 [
      .mk [.compute .nat (.tuple [0, 1])] 0,
      .mk [.exit .reject] 0],
    .search .nat (.literal 3) .nat 0 [4, 3] .bool
      (.mk [.compute .nat (.tuple [0, 2, 1, 4])] 0),
    .run .nat (.mk [.compute .nat (.tuple [0, 5])] 0) 0 [] [3] 1] 0 := rfl

-- A use of the other variable is another body.
example : (sample (V := Nat) 1 0).body 2 ≠ (sample (V := Nat) 0 1).body 2 := by decide

-- The interpreter at the body is the run of the code at the two values, at every
-- interpretation and environment.
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (environment : Environment I)
    (naturals indices : List Nat) (first second : Val I.carrier) :
    evalBody I environment naturals ((sample (V := Nat) 0 1).body 2) indices [second, first] =
      (sample first second).run I environment naturals indices :=
  Binders.Code.adequate_body I environment naturals (values := [second, first])
    (by repeat (first | intro _ | exact rfl | constructor)) indices

-- The relation is of a scope: the same code is not read at values in another order.
example : ¬ Binders.Names [true, false] 0 true := by
  simp [Binders.Names, Binders.distance]

/-! ## A statement for each item of a list -/

/-- The type of a flag held. -/
def held : Ty := .variant [Core.unit, .bool]

/-- A statement for each item of a list, then a statement for each variable bound, and then the
sequence of the variables of the second list. -/
def listed (items : List Bool) {V : Type} : Binders.Code V :=
  Binders.Code.each (fun item => .compute .bool (.boolean item)) items fun flags =>
  Binders.Code.each (fun flag => .compute held (.inject 1 flag)) flags fun slots =>
  .compute (.sequence held (.literal items.length)) (.sequence slots) .ret

-- At two items: the two flags, a slot of each flag in their order, and the sequence of the two
-- slots in that order.
example : (listed [true, false] (V := Nat)).body 0 = .mk [
    .compute .bool (.boolean true), .compute .bool (.boolean false),
    .compute held (.inject 1 1), .compute held (.inject 1 1),
    .compute (.sequence held (.literal 2)) (.sequence [1, 0])] 0 := by decide

-- A slot of each flag in the other order is another body.
example : (listed [true, false] (V := Nat)).body 0 ≠ .mk [
    .compute .bool (.boolean true), .compute .bool (.boolean false),
    .compute held (.inject 1 0), .compute held (.inject 1 2),
    .compute (.sequence held (.literal 2)) (.sequence [1, 0])] 0 := by decide

/-- The two readings are related at every list and in every scope: the first list is paired with
itself, the second is the variables bound by the first against their levels. -/
theorem listed_related {α : Type} (items : List Bool) (values : List α) :
    Binders.Code.Related values (listed items) (listed items) := by
  refine Binders.Code.Related.each (paired := Eq)
    (fun _ _ same _ _ _ rests => same ▸ .compute .boolean rests) (Binders.paired_self items)
    fun flags counted => ?_
  refine Binders.Code.Related.each
    (fun _ _ named extra _ _ rests => .compute (.inject (named.2.extend named.1 extra)) rests)
    (counted ▸ Binders.bound_named values flags) fun slots counted => ?_
  refine .compute (.sequence ?_) fun _ => .ret (Binders.Names.latest _ _)
  rw [← counted]
  exact Binders.NamesAll.of_paired [] (Binders.bound_named _ slots)

/-- The run at every list: the slots of the items. -/
theorem listed_run {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (environment : Environment I) (naturals indices : List Nat) (items : List Bool) :
    (listed items).run I environment naturals indices =
      pure (.sequence (items.map fun item => Val.inject 1 (.bool item)).toArray) := by
  unfold listed
  rw [Binders.Code.run_each environment naturals (fun item => .compute .bool (.boolean item))
      (fun item => pure (.bool item)) indices (fun _ _ => rfl), List.mapM_pure, pure_bind,
    Binders.Code.run_each environment naturals (fun flag => .compute held (.inject 1 flag))
      (fun flag => pure (.inject 1 flag)) indices (fun _ _ => rfl), List.mapM_pure, pure_bind]
  simp [Binders.Code.run_compute, Binders.Code.run_ret, Binders.Expression.value, orEnd]

-- The interpreter at the body, at every list.
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (environment : Environment I)
    (naturals indices : List Nat) (items : List Bool) :
    evalBody I environment naturals ((listed items (V := Nat)).body 0) indices [] =
      pure (.sequence (items.map fun item => Val.inject 1 (.bool item)).toArray) :=
  (Binders.Code.adequate_body I environment naturals (listed_related items []) indices).trans
    (listed_run I environment naturals indices items)

end DemonstrandumTests.Semantics.Binders
