import Zkc.Tests.Core.Deployment.Fixtures

/-!
The fixtures' layout functions as terms typed by hand, with what the reads give for every
buffer and place.

The write and the read of a scalar and of a point, and the equality of two scalars, each
written as a typed term of the function dialect: the same terms that admission gives for the
fixtures' definitions, which the kernel finds equal to the admitted program's functions for a
symbolic argument. The reads' values are stated once for every buffer and place
(`wFnReadScalar_deploy_eval`, `wFnReadPoint_deploy_eval`); the witnesses of the old layers and
of a scheme's lines both use them.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

set_option maxRecDepth 16000

local macro "wvar " name:term:max : term => `(⟨$name, rfl⟩)

def wFnEncodeScalar {fns : List (FnHeader deployVocab)} :
    Term (localDialect deployVocab fns) (Ctx.positional [dScalar]) [dBytes] :=
  .op ⟨1⟩ (.row DeployRow.scalarToByte _ rfl) (.cons (wvar 0) .nil) (.cons 1 .nil) <|
  .op ⟨2⟩ (.owned (.seqFill dByte 1 rfl)) (.cons (wvar 1) .nil) (.cons 2 .nil) <|
  .op ⟨3⟩ (.owned (.seqUnsized dByte 1)) (.cons (wvar 2) .nil) (.cons 3 .nil) <|
  .ret (.cons (wvar 3) .nil)

def wFnEncodePoint {fns : List (FnHeader deployVocab)} :
    Term (localDialect deployVocab fns) (Ctx.positional [dPoint]) [dBytes] :=
  .op ⟨1⟩ (.row DeployRow.pointToByte _ rfl) (.cons (wvar 0) .nil) (.cons 1 .nil) <|
  .op ⟨2⟩ (.owned (.seqFill dByte 1 rfl)) (.cons (wvar 1) .nil) (.cons 2 .nil) <|
  .op ⟨3⟩ (.owned (.seqUnsized dByte 1)) (.cons (wvar 2) .nil) (.cons 3 .nil) <|
  .ret (.cons (wvar 3) .nil)

def wFnReadScalar {fns : List (FnHeader deployVocab)} :
    Term (localDialect deployVocab fns) (Ctx.positional [dBytes, .nat]) [dScalar, .nat] :=
  .op ⟨1⟩ (.owned (.seqLength dByte none rfl)) (.cons (wvar 0) .nil) (.cons 2 .nil) <|
  .op ⟨2⟩ (.owned .natLess) (.cons (wvar 1) (.cons (wvar 2) .nil)) (.cons 3 .nil) <|
  .guard ⟨3⟩ () (wvar 3) rfl .reject <|
  .op ⟨4⟩ (.owned (.seqAt dByte none rfl)) (.cons (wvar 0) (.cons (wvar 1) .nil)) (.cons 4 .nil) <|
  .op ⟨5⟩ (.owned (.finToNat 256)) (.cons (wvar 4) .nil) (.cons 5 .nil) <|
  .op ⟨6⟩ (.literal .nat [11] rfl) .nil (.cons 6 .nil) <|
  .op ⟨7⟩ (.owned .natLess) (.cons (wvar 5) (.cons (wvar 6) .nil)) (.cons 7 .nil) <|
  .guard ⟨8⟩ () (wvar 7) rfl .reject <|
  .op ⟨9⟩ (.row DeployRow.byteToScalar _ rfl) (.cons (wvar 4) .nil) (.cons 8 .nil) <|
  .op ⟨10⟩ (.literal .nat [1] rfl) .nil (.cons 9 .nil) <|
  .op ⟨11⟩ (.owned .natAdd) (.cons (wvar 1) (.cons (wvar 9) .nil)) (.cons 10 .nil) <|
  .ret (.cons (wvar 8) (.cons (wvar 10) .nil))

def wFnReadPoint {fns : List (FnHeader deployVocab)} :
    Term (localDialect deployVocab fns) (Ctx.positional [dBytes, .nat]) [dPoint, .nat] :=
  .op ⟨1⟩ (.owned (.seqLength dByte none rfl)) (.cons (wvar 0) .nil) (.cons 2 .nil) <|
  .op ⟨2⟩ (.owned .natLess) (.cons (wvar 1) (.cons (wvar 2) .nil)) (.cons 3 .nil) <|
  .guard ⟨3⟩ () (wvar 3) rfl .reject <|
  .op ⟨4⟩ (.owned (.seqAt dByte none rfl)) (.cons (wvar 0) (.cons (wvar 1) .nil)) (.cons 4 .nil) <|
  .op ⟨5⟩ (.owned (.finToNat 256)) (.cons (wvar 4) .nil) (.cons 5 .nil) <|
  .op ⟨6⟩ (.literal .nat [23] rfl) .nil (.cons 6 .nil) <|
  .op ⟨7⟩ (.owned .natLess) (.cons (wvar 5) (.cons (wvar 6) .nil)) (.cons 7 .nil) <|
  .guard ⟨8⟩ () (wvar 7) rfl .reject <|
  .op ⟨9⟩ (.row DeployRow.byteToPoint _ rfl) (.cons (wvar 4) .nil) (.cons 8 .nil) <|
  .op ⟨10⟩ (.literal .nat [1] rfl) .nil (.cons 9 .nil) <|
  .op ⟨11⟩ (.owned .natAdd) (.cons (wvar 1) (.cons (wvar 9) .nil)) (.cons 10 .nil) <|
  .ret (.cons (wvar 8) (.cons (wvar 10) .nil))

def wFnEqScalar {fns : List (FnHeader deployVocab)} :
    Term (localDialect deployVocab fns) (Ctx.positional [dScalar, dScalar]) [.bool] :=
  .op ⟨1⟩ (.row DeployRow.sameScalar _ rfl) (.cons (wvar 0) (.cons (wvar 1) .nil)) (.cons 2 .nil) <|
  .ret (.cons (wvar 2) .nil)

theorem ownedOp_seqAt_some {V : Vocabulary} (M : Model V) (item : V.Ty)
    (free : Ty.isLinear V item = false) (buf : List (M.Val item)) (off : Nat)
    (hlt : off < buf.length) :
    ownedOp M (.seqAt item none free) (.cons buf (.cons off .nil)) =
      Process.done (.cons (buf[off]'hlt) .nil) := by
  simp only [ownedOp, List.getElem?_eq_getElem hlt]

theorem wFnReadScalar_deploy_eval {fns : List (FnHeader deployVocab)}
    (fnTable : FnTable deployModel fns) (buf : List Nat) (off : Nat) :
    wFnReadScalar.denote (localSem deployModel fns fnTable) []
      (Env.empty.extend (Names.counting 0 [dBytes, .nat]) (.cons buf (.cons off .nil))) =
      if hlt : off < buf.length then
        let b := buf[off]'hlt
        if b < 11 then
          .done (.cons (b % 11) (.cons (off + 1) .nil))
        else .halt (.declared .reject ⟨[], ⟨8⟩⟩)
      else .halt (.declared .reject ⟨[], ⟨3⟩⟩) := by
  dsimp only [wFnReadScalar]
  erw [Term.denote_op]
  change (Process.done (HList.cons (V := deployModel.Val) (a := .nat) buf.length HList.nil)).bind _ = _
  dsimp only [Process.bind]
  erw [Term.denote_op]
  change (Process.done (HList.cons (V := deployModel.Val) (a := .bool) (Nat.blt off buf.length) HList.nil)).bind _ = _
  dsimp only [Process.bind]
  erw [Term.denote_guard]
  by_cases hlt : off < buf.length
  · rw [dite_eq_left hlt]
    change (bif Nat.blt off buf.length then _ else _) = _
    have hltB : Nat.blt off buf.length = true := Nat.blt_eq.mpr hlt
    rw [hltB]; dsimp only [cond]
    erw [Term.denote_op]
    change (ownedOp deployModel (.seqAt dByte none rfl) (.cons buf (.cons off .nil))).bind _ = _
    rw [ownedOp_seqAt_some deployModel dByte rfl buf off hlt]; dsimp only [Process.bind]
    erw [Term.denote_op]
    change (Process.done (HList.cons (V := deployModel.Val) (a := .nat) (buf[off]'hlt) HList.nil)).bind _ = _
    dsimp only [Process.bind]
    erw [Term.denote_op]
    change (Process.done (HList.cons (V := deployModel.Val) (a := .nat) 11 HList.nil)).bind _ = _
    dsimp only [Process.bind]
    erw [Term.denote_op]
    change (Process.done (HList.cons (V := deployModel.Val) (a := .bool) (Nat.blt (buf[off]'hlt) 11) HList.nil)).bind _ = _
    dsimp only [Process.bind]
    erw [Term.denote_guard]
    by_cases hb : buf[off]'hlt < 11
    · rw [ite_eq_left hb]
      change (bif Nat.blt (buf[off]'hlt) 11 then _ else _) = _
      have hbB : Nat.blt (buf[off]'hlt) 11 = true := Nat.blt_eq.mpr hb
      rw [hbB]; rfl
    · rw [ite_eq_right hb]
      change (bif Nat.blt (buf[off]'hlt) 11 then _ else _) = _
      have hbB : Nat.blt (buf[off]'hlt) 11 = false :=
        Bool.eq_false_iff.mpr (fun h => hb (Nat.blt_eq.mp h))
      rw [hbB]; rfl
  · rw [dite_eq_right hlt]
    change (bif Nat.blt off buf.length then _ else _) = _
    have hltB : Nat.blt off buf.length = false :=
      Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
    rw [hltB]; rfl

theorem wFnReadPoint_deploy_eval {fns : List (FnHeader deployVocab)}
    (fnTable : FnTable deployModel fns) (buf : List Nat) (off : Nat) :
    wFnReadPoint.denote (localSem deployModel fns fnTable) []
      (Env.empty.extend (Names.counting 0 [dBytes, .nat]) (.cons buf (.cons off .nil))) =
      if hlt : off < buf.length then
        let b := buf[off]'hlt
        if b < 23 then
          .done (.cons (b % 23) (.cons (off + 1) .nil))
        else .halt (.declared .reject ⟨[], ⟨8⟩⟩)
      else .halt (.declared .reject ⟨[], ⟨3⟩⟩) := by
  dsimp only [wFnReadPoint]
  erw [Term.denote_op]
  change (Process.done (HList.cons (V := deployModel.Val) (a := .nat) buf.length HList.nil)).bind _ = _
  dsimp only [Process.bind]
  erw [Term.denote_op]
  change (Process.done (HList.cons (V := deployModel.Val) (a := .bool) (Nat.blt off buf.length) HList.nil)).bind _ = _
  dsimp only [Process.bind]
  erw [Term.denote_guard]
  by_cases hlt : off < buf.length
  · rw [dite_eq_left hlt]
    change (bif Nat.blt off buf.length then _ else _) = _
    have hltB : Nat.blt off buf.length = true := Nat.blt_eq.mpr hlt
    rw [hltB]; dsimp only [cond]
    erw [Term.denote_op]
    change (ownedOp deployModel (.seqAt dByte none rfl) (.cons buf (.cons off .nil))).bind _ = _
    rw [ownedOp_seqAt_some deployModel dByte rfl buf off hlt]; dsimp only [Process.bind]
    erw [Term.denote_op]
    change (Process.done (HList.cons (V := deployModel.Val) (a := .nat) (buf[off]'hlt) HList.nil)).bind _ = _
    dsimp only [Process.bind]
    erw [Term.denote_op]
    change (Process.done (HList.cons (V := deployModel.Val) (a := .nat) 23 HList.nil)).bind _ = _
    dsimp only [Process.bind]
    erw [Term.denote_op]
    change (Process.done (HList.cons (V := deployModel.Val) (a := .bool) (Nat.blt (buf[off]'hlt) 23) HList.nil)).bind _ = _
    dsimp only [Process.bind]
    erw [Term.denote_guard]
    by_cases hb : buf[off]'hlt < 23
    · rw [ite_eq_left hb]
      change (bif Nat.blt (buf[off]'hlt) 23 then _ else _) = _
      have hbB : Nat.blt (buf[off]'hlt) 23 = true := Nat.blt_eq.mpr hb
      rw [hbB]; rfl
    · rw [ite_eq_right hb]
      change (bif Nat.blt (buf[off]'hlt) 23 then _ else _) = _
      have hbB : Nat.blt (buf[off]'hlt) 23 = false :=
        Bool.eq_false_iff.mpr (fun h => hb (Nat.blt_eq.mp h))
      rw [hbB]; rfl
  · rw [dite_eq_right hlt]
    change (bif Nat.blt off buf.length then _ else _) = _
    have hltB : Nat.blt off buf.length = false :=
      Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
    rw [hltB]; rfl

end Zkc.Core.Tests.Deployment
