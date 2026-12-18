module

import Demonstrandum.Semantics.Binders.Adequate
import Quod.Datum.Equality

/-!
Code with binders at each construct: the body that it gives at levels, against the body written
at positions by hand, and the interpreter at that body against the run of the code at values.
The types of the code are not read here.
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

end DemonstrandumTests.Semantics.Binders
