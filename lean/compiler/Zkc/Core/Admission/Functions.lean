module

public import Zkc.Core.Admission.Admission
import Zkc.Core.Meaning.Stops

@[expose] public section

/-!
What every admitted program carries, said of one function of its table.

A function of an admitted program never stops `undefined` on valid inputs that satisfy the
requirements of its header's summary (`Admitted.fn_defined`), returns valid values on valid
inputs (`Admitted.fn_valid`), and, where its header says that it cannot stop, does not stop on
such inputs (`Admitted.fn_returns`): it stops only `undefined`
(`Defs.fnTable_stops_undefined`), and never that. They are read off `Admitted.assured`; the
statements about admission (`Admission/Theorems.lean`) and what a scheme computes through a
reference to a function (`Scheme/FunctionStops.lean`) are both from these.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- A function of an admitted program never stops `undefined`, on valid inputs that satisfy
the requirements of its header's summary. -/
theorem Admitted.fn_defined (a : Admitted V) (M : Model V) {hdr : FnHeader V}
    (f : Member a.program.headers.fns hdr) (ins : HList M.Val hdr.ins) (valid : ins.All M.Valid)
    (required : FnHeader.Required M (Defs.fnTable M a.program.defs) hdr ins) :
    (Defs.fnTable M a.program.defs hdr f ins).Stops (· ≠ .undefined) :=
  Process.every_mono _ _ (fun _ _ => trivial) (fun _ stop => stop)
    ((a.assured M).1 _ f ins
      (((localSem M _ (Defs.fnTable M a.program.defs)).dyns_valid_iff ins).mpr valid) required)

/-- A function of an admitted program returns valid values on valid inputs. -/
theorem Admitted.fn_valid (a : Admitted V) (M : Model V) {hdr : FnHeader V}
    (f : Member a.program.headers.fns hdr) (ins : HList M.Val hdr.ins)
    (outs : HList M.Val hdr.outs) (valid : ins.All M.Valid)
    (ran : Defs.fnTable M a.program.defs hdr f ins = .done outs) : outs.All M.Valid :=
  (a.assured M).2.1 _ f ins outs valid ran

/-- A function of an admitted program whose header says that it cannot stop does not stop, on
valid inputs that satisfy the requirements of its header's summary. -/
theorem Admitted.fn_returns (a : Admitted V) (M : Model V) {hdr : FnHeader V}
    (f : Member a.program.headers.fns hdr) (ins : HList M.Val hdr.ins) (valid : ins.All M.Valid)
    (required : FnHeader.Required M (Defs.fnTable M a.program.defs) hdr ins)
    (quiet : hdr.canStop = false) :
    (Defs.fnTable M a.program.defs hdr f ins).Stops fun _ => False :=
  Process.every_mono _ _ (fun _ _ => trivial) (fun _ both => both.1 both.2)
    (Process.every_and _ _ (a.fn_defined M f ins valid required)
      (Defs.fnTable_stops_undefined M a.program.defs hdr f ins quiet))

end

end Zkc.Core
