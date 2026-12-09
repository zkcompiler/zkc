module

public meta import Quod.Datum.Bytes

/-!
# What a test expects of a reading
-/

public meta section

namespace QuodTests.Datum

open Quod.Datum.Bytes

/-- Whether `result` is the value `expected`. -/
def gives {α : Type} [BEq α] (result : Except ReadError α) (expected : α) : Bool :=
  match result with
  | .ok value => value == expected
  | .error _ => false

/-- Whether `result` is the error `expected`. -/
def refuses {α : Type} (result : Except ReadError α) (expected : ReadError) : Bool :=
  match result with
  | .ok _ => false
  | .error error => error == expected

end QuodTests.Datum
