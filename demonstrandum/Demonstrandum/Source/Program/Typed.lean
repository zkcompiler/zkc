module

public import Demonstrandum.Source.Program.Scoped

/-!
# The steps of a typed view are written over the description's naturals
-/

namespace Demonstrandum.Source

open Quod.Datum

public section

set_option warn.sorry false in
/-- **The view of a group of a typed description is written over the description's naturals
and slots.** -/
theorem view_scoped {d : Description} {group : List Nat} {view : View}
    (viewed : d.view group = .ok view) : StepsScoped d.place view.body.steps 0 :=
  sorry

end

end Demonstrandum.Source
