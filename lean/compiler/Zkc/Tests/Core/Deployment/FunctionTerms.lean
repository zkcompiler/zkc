import Zkc.Tests.Core.Deployment.Fixtures

/-!
The layout's functions of the fixtures as terms typed by hand, with what the readers give for
every buffer.

The writer and the reader of a scalar and of a point and the equality of two scalars, each
written as a typed term of the function dialect; the witnesses of the layout's law find the
readers equal to the admitted program's functions (`scalarRead_term`, `pointRead_term`,
`Deployment/LineCarries.lean`). A reader takes the units and gives the value with the number of
units that it took, or nothing; what it gives is stated once for every buffer
(`wFnReadScalar_deploy_eval`, `wFnReadPoint_deploy_eval`).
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

/-- The reader of a scalar: a first byte below `11`, with the count `1`, or nothing. -/
def wFnReadScalar {fns : List (FnHeader deployVocab)} :
    Term (localDialect deployVocab fns) (Ctx.positional [dBytes]) [readOption dScalar] :=
  .op ⟨1⟩ (.literal .nat [0] rfl) .nil (.cons 1 .nil) <|
  .op ⟨2⟩ (.owned (.seqLength dByte none rfl)) (.cons (wvar 0) .nil) (.cons 2 .nil) <|
  .op ⟨3⟩ (.owned .natLess) (.cons (wvar 1) (.cons (wvar 2) .nil)) (.cons 3 .nil) <|
  .choose ⟨4⟩ () (wvar 3) rfl (fun _ _ => trivial)
    (.op ⟨5⟩ (.literal .nat [0] rfl) .nil (.cons 10 .nil) <|
     .op ⟨6⟩ (.owned (.seqAt dByte none rfl)) (.cons (wvar 0) (.cons (wvar 10) .nil))
       (.cons 11 .nil) <|
     .op ⟨7⟩ (.owned (.finToNat 256)) (.cons (wvar 11) .nil) (.cons 12 .nil) <|
     .op ⟨8⟩ (.literal .nat [11] rfl) .nil (.cons 13 .nil) <|
     .op ⟨9⟩ (.owned .natLess) (.cons (wvar 12) (.cons (wvar 13) .nil)) (.cons 14 .nil) <|
     .choose ⟨10⟩ () (wvar 14) rfl (fun _ _ => trivial)
       (.op ⟨11⟩ (.row DeployRow.byteToScalar _ rfl) (.cons (wvar 11) .nil) (.cons 20 .nil) <|
        .op ⟨12⟩ (.literal .nat [1] rfl) .nil (.cons 21 .nil) <|
        .op ⟨13⟩ (.owned (.makeTuple (.cons dScalar (.cons .nat .nil))))
          (.cons (wvar 20) (.cons (wvar 21) .nil)) (.cons 22 .nil) <|
        .op ⟨14⟩ (.owned (.variant optionKey (readAlternatives dScalar) .head))
          (.cons (wvar 22) .nil) (.cons 23 .nil) <|
        .ret (.cons (wvar 23) .nil))
       (.op ⟨15⟩ (.owned (.makeTuple .nil)) .nil (.cons 30 .nil) <|
        .op ⟨16⟩ (.owned (.variant optionKey (readAlternatives dScalar) (.tail .head)))
          (.cons (wvar 30) .nil) (.cons 31 .nil) <|
        .ret (.cons (wvar 31) .nil))
       (.cons 15 .nil) <|
     .ret (.cons (wvar 15) .nil))
    (.op ⟨17⟩ (.owned (.makeTuple .nil)) .nil (.cons 40 .nil) <|
     .op ⟨18⟩ (.owned (.variant optionKey (readAlternatives dScalar) (.tail .head)))
       (.cons (wvar 40) .nil) (.cons 41 .nil) <|
     .ret (.cons (wvar 41) .nil))
    (.cons 4 .nil) <|
  .ret (.cons (wvar 4) .nil)

/-- The reader of a point: a first byte below `23`, with the count `1`, or nothing. -/
def wFnReadPoint {fns : List (FnHeader deployVocab)} :
    Term (localDialect deployVocab fns) (Ctx.positional [dBytes]) [readOption dPoint] :=
  .op ⟨1⟩ (.literal .nat [0] rfl) .nil (.cons 1 .nil) <|
  .op ⟨2⟩ (.owned (.seqLength dByte none rfl)) (.cons (wvar 0) .nil) (.cons 2 .nil) <|
  .op ⟨3⟩ (.owned .natLess) (.cons (wvar 1) (.cons (wvar 2) .nil)) (.cons 3 .nil) <|
  .choose ⟨4⟩ () (wvar 3) rfl (fun _ _ => trivial)
    (.op ⟨5⟩ (.literal .nat [0] rfl) .nil (.cons 10 .nil) <|
     .op ⟨6⟩ (.owned (.seqAt dByte none rfl)) (.cons (wvar 0) (.cons (wvar 10) .nil))
       (.cons 11 .nil) <|
     .op ⟨7⟩ (.owned (.finToNat 256)) (.cons (wvar 11) .nil) (.cons 12 .nil) <|
     .op ⟨8⟩ (.literal .nat [23] rfl) .nil (.cons 13 .nil) <|
     .op ⟨9⟩ (.owned .natLess) (.cons (wvar 12) (.cons (wvar 13) .nil)) (.cons 14 .nil) <|
     .choose ⟨10⟩ () (wvar 14) rfl (fun _ _ => trivial)
       (.op ⟨11⟩ (.row DeployRow.byteToPoint _ rfl) (.cons (wvar 11) .nil) (.cons 20 .nil) <|
        .op ⟨12⟩ (.literal .nat [1] rfl) .nil (.cons 21 .nil) <|
        .op ⟨13⟩ (.owned (.makeTuple (.cons dPoint (.cons .nat .nil))))
          (.cons (wvar 20) (.cons (wvar 21) .nil)) (.cons 22 .nil) <|
        .op ⟨14⟩ (.owned (.variant optionKey (readAlternatives dPoint) .head))
          (.cons (wvar 22) .nil) (.cons 23 .nil) <|
        .ret (.cons (wvar 23) .nil))
       (.op ⟨15⟩ (.owned (.makeTuple .nil)) .nil (.cons 30 .nil) <|
        .op ⟨16⟩ (.owned (.variant optionKey (readAlternatives dPoint) (.tail .head)))
          (.cons (wvar 30) .nil) (.cons 31 .nil) <|
        .ret (.cons (wvar 31) .nil))
       (.cons 15 .nil) <|
     .ret (.cons (wvar 15) .nil))
    (.op ⟨17⟩ (.owned (.makeTuple .nil)) .nil (.cons 40 .nil) <|
     .op ⟨18⟩ (.owned (.variant optionKey (readAlternatives dPoint) (.tail .head)))
       (.cons (wvar 40) .nil) (.cons 41 .nil) <|
     .ret (.cons (wvar 41) .nil))
    (.cons 4 .nil) <|
  .ret (.cons (wvar 4) .nil)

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

/-- A process that is done with a value, then a process on it, is that process. -/
theorem done_bind {S : Sig} {H A B : Type} (a : A) (f : A → Process S H B) :
    (Process.done a).bind f = f a := rfl

/-- **What the reader of a scalar gives**, for every buffer: a first byte below `11`, with the
count `1`, or nothing. -/
theorem wFnReadScalar_deploy_eval {fns : List (FnHeader deployVocab)}
    (fnTable : FnTable deployModel fns) (buf : List Nat) :
    wFnReadScalar.denote (localSem deployModel fns fnTable) []
      (Env.empty.extend (Names.counting 0 [dBytes]) (.cons buf .nil)) =
      if hlt : 0 < buf.length then
        if buf[0]'hlt < 11 then
          .done (.cons (.inl (buf[0]'hlt % 11, (1, ()))) .nil)
        else .done (.cons (.inr (.inl ())) .nil)
      else .done (.cons (.inr (.inl ())) .nil) := by
  dsimp only [wFnReadScalar]
  erw [Term.denote_op]
  change (Process.done (HList.cons (V := deployModel.Val) (a := .nat) 0 HList.nil)).bind _ = _
  rw [done_bind]
  erw [Term.denote_op]
  change (Process.done (HList.cons (V := deployModel.Val) (a := .nat) buf.length HList.nil)).bind _ = _
  rw [done_bind]
  erw [Term.denote_op]
  change (Process.done (HList.cons (V := deployModel.Val) (a := .bool) (Nat.blt 0 buf.length) HList.nil)).bind _ = _
  rw [done_bind]
  erw [Term.denote_choose]
  by_cases hlt : 0 < buf.length
  · rw [dite_eq_left hlt]
    have hltB : Nat.blt 0 buf.length = true := Nat.blt_eq.mpr hlt
    change Process.bind (bif Nat.blt 0 buf.length then _ else _) _ = _
    rw [hltB]
    dsimp only [cond]
    erw [Term.denote_op]
    change ((Process.done (HList.cons (V := deployModel.Val) (a := .nat) 0 HList.nil)).bind _).bind _ = _
    rw [done_bind]
    erw [Term.denote_op]
    change ((ownedOp deployModel (.seqAt dByte none rfl) (.cons buf (.cons 0 .nil))).bind _).bind _ = _
    rw [ownedOp_seqAt_some deployModel dByte rfl buf 0 hlt]
    rw [done_bind]
    erw [Term.denote_op]
    change ((Process.done (HList.cons (V := deployModel.Val) (a := .nat) (buf[0]'hlt) HList.nil)).bind _).bind _ = _
    rw [done_bind]
    erw [Term.denote_op]
    change ((Process.done (HList.cons (V := deployModel.Val) (a := .nat) 11 HList.nil)).bind _).bind _ = _
    rw [done_bind]
    erw [Term.denote_op]
    change ((Process.done (HList.cons (V := deployModel.Val) (a := .bool) (Nat.blt (buf[0]'hlt) 11) HList.nil)).bind _).bind _ = _
    rw [done_bind]
    erw [Term.denote_choose]
    by_cases hb : buf[0]'hlt < 11
    · rw [ite_eq_left hb]
      have hbB : Nat.blt (buf[0]'hlt) 11 = true := Nat.blt_eq.mpr hb
      change Process.bind (Process.bind (bif Nat.blt (buf[0]'hlt) 11 then _ else _) _) _ = _
      rw [hbB]
      rfl
    · rw [ite_eq_right hb]
      have hbB : Nat.blt (buf[0]'hlt) 11 = false :=
        Bool.eq_false_iff.mpr (fun h => hb (Nat.blt_eq.mp h))
      change Process.bind (Process.bind (bif Nat.blt (buf[0]'hlt) 11 then _ else _) _) _ = _
      rw [hbB]
      rfl
  · rw [dite_eq_right hlt]
    have hltB : Nat.blt 0 buf.length = false :=
      Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
    change Process.bind (bif Nat.blt 0 buf.length then _ else _) _ = _
    rw [hltB]
    rfl

/-- **What the reader of a point gives**, for every buffer: a first byte below `23`, with the
count `1`, or nothing. -/
theorem wFnReadPoint_deploy_eval {fns : List (FnHeader deployVocab)}
    (fnTable : FnTable deployModel fns) (buf : List Nat) :
    wFnReadPoint.denote (localSem deployModel fns fnTable) []
      (Env.empty.extend (Names.counting 0 [dBytes]) (.cons buf .nil)) =
      if hlt : 0 < buf.length then
        if buf[0]'hlt < 23 then
          .done (.cons (.inl (buf[0]'hlt % 23, (1, ()))) .nil)
        else .done (.cons (.inr (.inl ())) .nil)
      else .done (.cons (.inr (.inl ())) .nil) := by
  dsimp only [wFnReadPoint]
  erw [Term.denote_op]
  change (Process.done (HList.cons (V := deployModel.Val) (a := .nat) 0 HList.nil)).bind _ = _
  rw [done_bind]
  erw [Term.denote_op]
  change (Process.done (HList.cons (V := deployModel.Val) (a := .nat) buf.length HList.nil)).bind _ = _
  rw [done_bind]
  erw [Term.denote_op]
  change (Process.done (HList.cons (V := deployModel.Val) (a := .bool) (Nat.blt 0 buf.length) HList.nil)).bind _ = _
  rw [done_bind]
  erw [Term.denote_choose]
  by_cases hlt : 0 < buf.length
  · rw [dite_eq_left hlt]
    have hltB : Nat.blt 0 buf.length = true := Nat.blt_eq.mpr hlt
    change Process.bind (bif Nat.blt 0 buf.length then _ else _) _ = _
    rw [hltB]
    dsimp only [cond]
    erw [Term.denote_op]
    change ((Process.done (HList.cons (V := deployModel.Val) (a := .nat) 0 HList.nil)).bind _).bind _ = _
    rw [done_bind]
    erw [Term.denote_op]
    change ((ownedOp deployModel (.seqAt dByte none rfl) (.cons buf (.cons 0 .nil))).bind _).bind _ = _
    rw [ownedOp_seqAt_some deployModel dByte rfl buf 0 hlt]
    rw [done_bind]
    erw [Term.denote_op]
    change ((Process.done (HList.cons (V := deployModel.Val) (a := .nat) (buf[0]'hlt) HList.nil)).bind _).bind _ = _
    rw [done_bind]
    erw [Term.denote_op]
    change ((Process.done (HList.cons (V := deployModel.Val) (a := .nat) 23 HList.nil)).bind _).bind _ = _
    rw [done_bind]
    erw [Term.denote_op]
    change ((Process.done (HList.cons (V := deployModel.Val) (a := .bool) (Nat.blt (buf[0]'hlt) 23) HList.nil)).bind _).bind _ = _
    rw [done_bind]
    erw [Term.denote_choose]
    by_cases hb : buf[0]'hlt < 23
    · rw [ite_eq_left hb]
      have hbB : Nat.blt (buf[0]'hlt) 23 = true := Nat.blt_eq.mpr hb
      change Process.bind (Process.bind (bif Nat.blt (buf[0]'hlt) 23 then _ else _) _) _ = _
      rw [hbB]
      rfl
    · rw [ite_eq_right hb]
      have hbB : Nat.blt (buf[0]'hlt) 23 = false :=
        Bool.eq_false_iff.mpr (fun h => hb (Nat.blt_eq.mp h))
      change Process.bind (Process.bind (bif Nat.blt (buf[0]'hlt) 23 then _ else _) _) _ = _
      rw [hbB]
      rfl
  · rw [dite_eq_right hlt]
    have hltB : Nat.blt 0 buf.length = false :=
      Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
    change Process.bind (bif Nat.blt 0 buf.length then _ else _) _ = _
    rw [hltB]
    rfl

end Zkc.Core.Tests.Deployment
