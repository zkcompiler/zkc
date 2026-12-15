module

public import Demonstrandum.Semantics.Checked.Safe
public import Quod.Datum.Check.Total

/-!
# Code that cannot stop never stops

A process of code ends with a stop only where the code asks for one: an exit `stop`, a guarded
function outside its domain, a natural with no strict value. Code that the check of totality
admits (`Quod.Datum.Resolved.stopFree`) asks for none, in itself or in what fills its slots and
packages, so no path of its meaning ends with a stop, whatever replies what it performs gets
(`meaning_neverStops`). A run under a world is one way of replying, so no run of such code ends
with a stop either (`Model.runs_no_stop`, `Demonstrandum.Bridge.Total`).

SKELETON: owed is the law itself (`meaning_neverStops`).
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-- Whether no path of a process ends with a stop, at every reply of what it performs. -/
def NeverStops {I : Interpretation vocabulary} {α : Type} : Process I α → Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    fun asked _ after =>
      match asked with
      | .inl _ => ∀ reply, after reply
      | .inr which => which ≠ .stop

end

public section

variable {vocabulary : Vocabulary}

set_option warn.sorry false in
/-- No path of the meaning of checked code that cannot stop, at as many naturals as its
signature has and at values that read at its parameters, ends with a stop, whatever replies
what it performs gets.

HOLE(total.stopFree): by induction on the code, on the pattern of the law of checked code
(`Demonstrandum.meaning_safe`): the meaning of an exit is its end, which the check refuses
where it is a stop; a function stops only where it is guarded, and an unguarded function at
values that read has a value; a natural stops only where it has a subtraction or a division;
and an operation, a branch, a loop, a search, a call and the run of a package stop only where
the code that they reach does, which the check reads in what fills each slot and package. -/
theorem meaning_neverStops (I : Interpretation vocabulary) (statement : Bool) (code : Resolved)
    (checked : code.checked vocabulary statement = true) (free : code.stopFree = true)
    (given : List Nat) (values : List (Val I.carrier))
    (counted : given.length = code.signature.naturals)
    (reads : ReadsAll I (groundAll given [] [] code.signature.parameters) values) :
    NeverStops (meaning I code given values) := by
  sorry

end

end Demonstrandum
