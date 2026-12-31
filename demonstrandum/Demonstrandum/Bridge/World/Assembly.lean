module

public import Demonstrandum.Statement.Assembly

/-!
# What a valid assembly fixes

The services of a valid assembly are routed (`Assembly.routes`), so no two of them answer one
operation (`Assembly.disjoint`). This does not depend on whether a player asks them anything.
-/

namespace Demonstrandum

public section

variable {v : Quod.Datum.Vocabulary} {a : Assembly v}

namespace Assembly

theorem routes (valid : a.valid = true) :
    Ownership.routes a.library.declarations (a.model.ideals.map (·.service)) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2

theorem disjoint (valid : a.valid = true) :
    (a.model.ideals.flatMap (·.provides)).Nodup := by
  have holds := routes valid
  simp only [Ownership.routes, Bool.and_eq_true, decide_eq_true_eq] at holds
  simpa only [List.flatMap_map, Function.comp_def, Ideal.provides] using holds.1.2

end Assembly

end

end Demonstrandum
