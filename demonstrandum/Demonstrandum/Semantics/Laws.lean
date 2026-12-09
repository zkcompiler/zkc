module

public import Demonstrandum.Semantics.Spec.Run

/-!
# The laws of the meaning

Each is stated once, for all code.

SKELETON: the statements are real except where a hole is named. Every proof is a hole.
-/

namespace Demonstrandum

open Quod.Datum

public section

set_option warn.sorry false in
/-- HOLE(semantics.laws.readings): where the strict run of a body returns a value, the total
run returns the same value with the verdict true. The exact form (an equality of computations
after a map, or a relation) is set by the probe of the two handlers. -/
theorem strict_refines_total (I : Interpretation) {α : Type}
    (body : Process I α) :
    (fun (outcome : Except Exit α) => outcome.toOption) <$> (simulateQ (strict I) body).run =
      (fun (result : α × Bool) => if result.2 then some result.1 else none) <$>
        (simulateQ (total I) body).run true := sorry

set_option warn.sorry false in
/-- HOLE(semantics.laws.joint): the programs of the roles of a description, run together, are
the program of all its roles. -/
theorem interact_project (I : Interpretation) (environment : Environment I)
    (description : Description) (naturals : List Nat) (inputs : List (Val I.carrier)) :
    interact I ((List.range description.signature.roles.length).map fun role =>
        eval I environment (project description [role]) naturals inputs) =
      (fun result => [result]) <$>
        eval I environment (project description (List.range description.signature.roles.length))
          naturals inputs := sorry

end

end Demonstrandum
