import Zkc.Tests.Core.Deployment.LineIdeal
import Zkc.Tests.Core.Deployment.FunctionTerms
import Zkc.Core.Scheme.LinesCarry
import Zkc.Kernel.Normal

/-!
The fixtures' layout meets the layout's law, and a scheme's transport carries its wires.

The law of a layout (`Lines.LayoutLawful`) quantifies over values, so its instance is a proof
and not an evaluation. For the fixtures' layout over the fixtures' program it is made of three
things: the record holds that its tables are members of the layout's module
(`Lines.ofLayout`); each member of that module is, for every argument, the term typed by hand
(`FunctionTerms.lean`), which the kernel finds by evaluating the admitted program on a
symbolic argument; and what those terms give is known for every buffer and place.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core LayerBuild

set_option maxRecDepth 16000

/-- Two members of a list of headers with distinct keys, of headers with one key, are one. -/
theorem member_of_key {fns : List (FnHeader deployVocab)} (distinct : (fns.map (·.key)).Nodup)
    {h₁ h₂ : FnHeader deployVocab} (m₁ : Member fns h₁) (m₂ : Member fns h₂)
    (same : h₁.key = h₂.key) :
    (⟨h₁, m₁⟩ : (h : FnHeader deployVocab) × Member fns h) = ⟨h₂, m₂⟩ := by
  have one := Member.withKey_key (fun h : FnHeader deployVocab => h.key) m₁ distinct
  have two := Member.withKey_key (fun h : FnHeader deployVocab => h.key) m₂ distinct
  rw [same] at one
  exact (List.cons.inj (one.symm.trans two)).1

/-- The keys of the fixture program's functions are distinct. -/
theorem suite_functions_distinct :
    (admittedSuite.program.headers.fns.map (·.key)).Nodup :=
  (List.nodup_append.mp admittedSuite.program.distinct).1

/-! ## The members of the fixtures' layout, in the admitted program -/

theorem scalarWrite_found :
    (findTypedFnRef admittedSuite ⟨102⟩ [dScalar] [dBytes]).isSome = true := by decide +kernel
theorem pointWrite_found :
    (findTypedFnRef admittedSuite ⟨103⟩ [dPoint] [dBytes]).isSome = true := by decide +kernel
theorem scalarRead_found :
    (findSafeFnRef admittedSuite ⟨105⟩ [dBytes, .nat] [dScalar, .nat]).isSome = true := by
  decide +kernel
theorem pointRead_found :
    (findSafeFnRef admittedSuite ⟨106⟩ [dBytes, .nat] [dPoint, .nat]).isSome = true := by
  decide +kernel

noncomputable def scalarWrite :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dScalar] [dBytes] :=
  (findTypedFnRef admittedSuite ⟨102⟩ [dScalar] [dBytes]).get scalarWrite_found
noncomputable def pointWrite :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dPoint] [dBytes] :=
  (findTypedFnRef admittedSuite ⟨103⟩ [dPoint] [dBytes]).get pointWrite_found
noncomputable def scalarRead :
    SafeFnRef deployVocab admittedSuite.program.headers.fns [dBytes, .nat] [dScalar, .nat] :=
  (findSafeFnRef admittedSuite ⟨105⟩ [dBytes, .nat] [dScalar, .nat]).get scalarRead_found
noncomputable def pointRead :
    SafeFnRef deployVocab admittedSuite.program.headers.fns [dBytes, .nat] [dPoint, .nat] :=
  (findSafeFnRef admittedSuite ⟨106⟩ [dBytes, .nat] [dPoint, .nat]).get pointRead_found

theorem scalarWrite_key : scalarWrite.hdr.key = ⟨102⟩ := by kernel_rfl
theorem pointWrite_key : pointWrite.hdr.key = ⟨103⟩ := by kernel_rfl
theorem scalarRead_key : scalarRead.hdr.key = ⟨105⟩ := by kernel_rfl
theorem pointRead_key : pointRead.hdr.key = ⟨106⟩ := by kernel_rfl

/-- **The admitted program's write of a scalar, for every value.** -/
theorem scalarWrite_gives (v : Nat) :
    scalarWrite.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons (v : Nat) .nil) = .done (.cons ([v % 256] : List Nat) .nil) := by
  kernel_rfl

theorem pointWrite_gives (v : Nat) :
    pointWrite.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons (v : Nat) .nil) = .done (.cons ([v % 256] : List Nat) .nil) := by
  kernel_rfl

/-- **The admitted program's read of a scalar is the term typed by hand**, for every buffer and
place. -/
theorem scalarRead_term (buf : List Nat) (off : Nat) :
    scalarRead.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons (buf : List Nat) (.cons (off : Nat) .nil)) =
      wFnReadScalar.denote
        (localSem deployModel _ (Defs.fnTable deployModel admittedSuite.program.defs)) []
        (Env.empty.extend (Names.counting 0 [dBytes, .nat])
          (.cons (buf : List Nat) (.cons (off : Nat) .nil))) := by
  kernel_rfl

theorem pointRead_term (buf : List Nat) (off : Nat) :
    pointRead.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons (buf : List Nat) (.cons (off : Nat) .nil)) =
      wFnReadPoint.denote
        (localSem deployModel _ (Defs.fnTable deployModel admittedSuite.program.defs)) []
        (Env.empty.extend (Names.counting 0 [dBytes, .nat])
          (.cons (buf : List Nat) (.cons (off : Nat) .nil))) := by
  kernel_rfl

/-- **What is written for a valid scalar is read back at its place**, among any units. -/
theorem scalar_reads_back (v : Nat) (valid : v < 11) (pre post : List Nat) :
    Local.result (scalarRead.eval deployModel
      (Defs.fnTable deployModel admittedSuite.program.defs)
      (.cons (pre ++ [v % 256] ++ post : List Nat) (.cons (pre.length : Nat) .nil))) =
      .ok (.cons (v : Nat) (.cons (pre.length + 1 : Nat) .nil)) := by
  have small : v % 256 = v := Nat.mod_eq_of_lt (by omega)
  have inside : pre.length < (pre ++ [v % 256] ++ post).length := by simp
  have here : (pre ++ [v % 256] ++ post)[pre.length]'inside = v := by
    simp [List.append_assoc, small]
  rw [scalarRead_term, wFnReadScalar_deploy_eval, dite_eq_left inside]
  dsimp only
  rw [here, ite_eq_left valid]
  have same := Nat.mod_eq_of_lt valid
  erw [same]
  rfl

theorem point_reads_back (v : Nat) (valid : v < 23) (pre post : List Nat) :
    Local.result (pointRead.eval deployModel
      (Defs.fnTable deployModel admittedSuite.program.defs)
      (.cons (pre ++ [v % 256] ++ post : List Nat) (.cons (pre.length : Nat) .nil))) =
      .ok (.cons (v : Nat) (.cons (pre.length + 1 : Nat) .nil)) := by
  have small : v % 256 = v := Nat.mod_eq_of_lt (by omega)
  have inside : pre.length < (pre ++ [v % 256] ++ post).length := by simp
  have here : (pre ++ [v % 256] ++ post)[pre.length]'inside = v := by
    simp [List.append_assoc, small]
  rw [pointRead_term, wFnReadPoint_deploy_eval, dite_eq_left inside]
  dsimp only
  rw [here, ite_eq_left valid]
  have same := Nat.mod_eq_of_lt valid
  erw [same]
  rfl

end Zkc.Core.Tests.Deployment
