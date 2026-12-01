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

Applied at the Schnorr scheme's record: its layout is lawful, and its transport read as it
comes carries every wire of valid values (`schnorr_transport_carries`). Not here: a layout
whose read gives another value, as a control of the law (no fixture has one); and the
transport that is read whole at a fixture, whose three conditions on a wire come with the wire
of a run.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core LayerBuild

set_option maxRecDepth 16000

/- The fixtures' program is a value that the kernel computes; the elaborator is not to unfold
it while it matches types. -/
attribute [local irreducible] admittedSuite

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

@[irreducible] noncomputable def scalarWrite :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dScalar] [dBytes] :=
  (findTypedFnRef admittedSuite ⟨102⟩ [dScalar] [dBytes]).get scalarWrite_found
@[irreducible] noncomputable def pointWrite :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dPoint] [dBytes] :=
  (findTypedFnRef admittedSuite ⟨103⟩ [dPoint] [dBytes]).get pointWrite_found
@[irreducible] noncomputable def scalarRead :
    SafeFnRef deployVocab admittedSuite.program.headers.fns [dBytes, .nat] [dScalar, .nat] :=
  (findSafeFnRef admittedSuite ⟨105⟩ [dBytes, .nat] [dScalar, .nat]).get scalarRead_found
@[irreducible] noncomputable def pointRead :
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

theorem scalarEqual_found :
    (findTypedFnRef admittedSuite ⟨107⟩ [dScalar, dScalar] [.bool]).isSome = true := by
  decide +kernel

@[irreducible] noncomputable def scalarEqual :
    TypedFnRef deployVocab admittedSuite.program.headers.fns [dScalar, dScalar] [.bool] :=
  (findTypedFnRef admittedSuite ⟨107⟩ [dScalar, dScalar] [.bool]).get scalarEqual_found

theorem scalarEqual_key : scalarEqual.hdr.key = ⟨107⟩ := by kernel_rfl

/-- **The admitted program's equality of two scalars, for every two.** -/
theorem scalarEqual_gives (a b : Nat) :
    scalarEqual.eval deployModel (Defs.fnTable deployModel admittedSuite.program.defs)
        (.cons (a : Nat) (.cons (b : Nat) .nil)) = .done (.cons (decide (a = b)) .nil) := by
  kernel_rfl

/-! ## The law, for every record over the fixtures' program and layout -/

/-- The law of a write and a read that the fixtures' layout names, in a program that is the
fixtures'. -/
theorem toy_reads (a : Admitted deployVocab) (same : a = admittedSuite)
    (unitTy τ : deployVocab.Ty)
    (write : TypedFnRef deployVocab a.program.headers.fns [τ] [.seq unitTy none])
    (read : SafeFnRef deployVocab a.program.headers.fns [.seq unitTy none, .nat] [τ, .nat])
    (wkey : write.hdr.key = ⟨102⟩ ∨ write.hdr.key = ⟨103⟩)
    (rkey : read.hdr.key = ⟨105⟩ ∨ read.hdr.key = ⟨106⟩)
    (x : deployModel.Val τ) (units pre post : List (deployModel.Val unitTy))
    (valid : deployModel.Valid τ x)
    (gives : Local.result (write.eval deployModel (Defs.fnTable deployModel a.program.defs)
      (.cons x .nil)) = .ok (.cons units .nil)) :
    Local.result (read.eval deployModel (Defs.fnTable deployModel a.program.defs)
        (.cons (pre ++ units ++ post : List (deployModel.Val unitTy))
          (.cons (pre.length : Nat) .nil))) =
      .ok (.cons x (.cons (pre.length + units.length : Nat) .nil)) := by
  subst same
  obtain ⟨wHdr, wMember, wIns, wOuts, wU, wS⟩ := write
  obtain ⟨rHdr, rMember, rIns, rOuts, rU⟩ := read
  dsimp only at wkey rkey
  rcases wkey with wkey | wkey <;> rcases rkey with rkey | rkey
  · have w := member_of_key suite_functions_distinct wMember scalarWrite.member
      (wkey.trans scalarWrite_key.symm)
    have r := member_of_key suite_functions_distinct rMember scalarRead.member
      (rkey.trans scalarRead_key.symm)
    cases w
    cases r
    have ofType : τ = dScalar := (List.cons.inj (wIns.symm.trans scalarWrite.insEq)).1
    subst ofType
    have ofUnit : unitTy = dByte := by
      have h := (List.cons.inj (wOuts.symm.trans scalarWrite.outsEq)).1
      injection h
    subst ofUnit
    change Nat at x
    change List Nat at units pre post
    have wrote : Local.result (scalarWrite.eval deployModel
        (Defs.fnTable deployModel admittedSuite.program.defs) (.cons x .nil)) =
          .ok (.cons units .nil) := gives
    have chunk : ([(x : Nat) % 256] : List Nat) = units :=
      congrArg HList.single
        (Except.ok.inj ((congrArg Local.result (scalarWrite_gives x)).symm.trans wrote))
    subst chunk
    exact scalar_reads_back x valid pre post
  · have w := member_of_key suite_functions_distinct wMember scalarWrite.member
      (wkey.trans scalarWrite_key.symm)
    have r := member_of_key suite_functions_distinct rMember pointRead.member
      (rkey.trans pointRead_key.symm)
    cases w
    cases r
    have one : τ = dScalar := (List.cons.inj (wIns.symm.trans scalarWrite.insEq)).1
    have other : τ = dPoint := (List.cons.inj (rOuts.symm.trans pointRead.outsEq)).1
    cases one.symm.trans other
  · have w := member_of_key suite_functions_distinct wMember pointWrite.member
      (wkey.trans pointWrite_key.symm)
    have r := member_of_key suite_functions_distinct rMember scalarRead.member
      (rkey.trans scalarRead_key.symm)
    cases w
    cases r
    have one : τ = dPoint := (List.cons.inj (wIns.symm.trans pointWrite.insEq)).1
    have other : τ = dScalar := (List.cons.inj (rOuts.symm.trans scalarRead.outsEq)).1
    cases one.symm.trans other
  · have w := member_of_key suite_functions_distinct wMember pointWrite.member
      (wkey.trans pointWrite_key.symm)
    have r := member_of_key suite_functions_distinct rMember pointRead.member
      (rkey.trans pointRead_key.symm)
    cases w
    cases r
    have ofType : τ = dPoint := (List.cons.inj (wIns.symm.trans pointWrite.insEq)).1
    subst ofType
    have ofUnit : unitTy = dByte := by
      have h := (List.cons.inj (wOuts.symm.trans pointWrite.outsEq)).1
      injection h
    subst ofUnit
    change Nat at x
    change List Nat at units pre post
    have wrote : Local.result (pointWrite.eval deployModel
        (Defs.fnTable deployModel admittedSuite.program.defs) (.cons x .nil)) =
          .ok (.cons units .nil) := gives
    have chunk : ([(x : Nat) % 256] : List Nat) = units :=
      congrArg HList.single
        (Except.ok.inj ((congrArg Local.result (pointWrite_gives x)).symm.trans wrote))
    subst chunk
    exact point_reads_back x valid pre post

/-- The law of an equality that the fixtures' layout names, in a program that is the
fixtures'. -/
theorem toy_equal (a : Admitted deployVocab) (same : a = admittedSuite) (τ : deployVocab.Ty)
    (equal : TypedFnRef deployVocab a.program.headers.fns [τ, τ] [.bool])
    (key : equal.hdr.key = ⟨107⟩) (x : deployModel.Val τ) :
    Local.result (equal.eval deployModel (Defs.fnTable deployModel a.program.defs)
      (.cons x (.cons x .nil))) = .ok (.cons (true : Bool) .nil) := by
  subst same
  obtain ⟨hdr, member, ins, outs, u, s⟩ := equal
  dsimp only at key
  have e := member_of_key suite_functions_distinct member scalarEqual.member
    (key.trans scalarEqual_key.symm)
  cases e
  have ofType : τ = dScalar := (List.cons.inj (ins.symm.trans scalarEqual.insEq)).1
  subst ofType
  change Nat at x
  have gives := scalarEqual_gives x x
  show Local.result (scalarEqual.eval deployModel
    (Defs.fnTable deployModel admittedSuite.program.defs) (.cons x (.cons x .nil))) = _
  rw [gives]
  have holds : decide ((x : Nat) = x) = true := decide_eq_true rfl
  erw [holds]
  rfl

/-- **The fixtures' layout meets the layout's law**, for every record over the fixtures'
program whose layout is the fixtures' module: the instance of `Lines.LayoutLawful`. -/
theorem toyLayout_lawful (L : Lines deployVocab) (program : L.admitted = admittedSuite)
    (module : L.layout.module = toyLayoutModule) : L.LayoutLawful deployModel := by
  refine Lines.LayoutLawful.of_members deployModel L ?_ ?_
  · intro τ write read inWrite inRead x units pre post valid gives
    rw [module] at inWrite inRead
    have wkey : write.hdr.key = ⟨102⟩ ∨ write.hdr.key = ⟨103⟩ := by
      simp only [toyLayoutModule, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at inWrite
      rcases inWrite with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact .inl h
      · exact .inr h
      · cases h
      · cases h
      · cases h
    have rkey : read.hdr.key = ⟨105⟩ ∨ read.hdr.key = ⟨106⟩ := by
      simp only [toyLayoutModule, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at inRead
      rcases inRead with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · cases h
      · cases h
      · exact .inl h
      · exact .inr h
      · cases h
    exact toy_reads L.admitted program L.unitTy τ write read wkey rkey x units pre post valid
      gives
  · intro τ equal inEqual x _
    rw [module] at inEqual
    have key : equal.hdr.key = ⟨107⟩ := by
      simp only [toyLayoutModule, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at inEqual
      rcases inEqual with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · exact h
    exact toy_equal L.admitted program τ equal key x

/-! ## At the Schnorr scheme's record -/

/-- The Schnorr record is over the fixtures' program and the fixtures' layout. -/
theorem schnorr_over_the_fixtures :
    schnorrLines.admitted = admittedSuite ∧ schnorrLines.layout.module = toyLayoutModule :=
  ⟨by kernel_rfl, by kernel_rfl⟩

/-- **The Schnorr scheme's layout is lawful.** -/
theorem schnorr_layout_lawful : schnorrLines.LayoutLawful deployModel :=
  toyLayout_lawful schnorrLines schnorr_over_the_fixtures.1 schnorr_over_the_fixtures.2

/-- **The Schnorr scheme's transport, read as it comes, carries the prover's wire as the
verifier's**, for every two wires of valid values of one run: whatever the prover's lines hand
it, what it wrote opens, reads back value by value and leaves nothing. The hypothesis of
`Lines.streaming_carries` about the layout is met at this record. -/
theorem schnorr_transport_carries (sent received : Transport.Wire deployModel)
    (valid : Lines.ValidWire deployModel sent) (same : Lines.SameWire sent received) :
    (schnorrLines.streaming deployModel).Carries [] sent received :=
  Lines.streaming_carries schnorr_layout_lawful sent received valid same

end Zkc.Core.Tests.Deployment
