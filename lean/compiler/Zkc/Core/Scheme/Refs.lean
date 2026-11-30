module

public import Zkc.Core.Meaning.Local

@[expose] public section

/-!
References to definitions of a program, and byte literals.

A reference names a function of the program with the types of its inputs and outputs, that it
has no condition, and (`TypedFnRef`) that it cannot stop; `eval` is the function at a model's
values. A scheme's resolved declaration holds the suite's and the layout's members and the
definitions that recover a message or derive a sample as references. A sequence of bytes is a
literal of the type `[byte]` in every vocabulary: labels and the bytes of a session are given
to those functions as such values.
-/

namespace Zkc.Core

namespace LayerBuild

/-! ## Byte-sequence literals in every vocabulary -/

/-- A byte type (`fin 256`), available in every vocabulary. -/
abbrev byteTy {V : Vocabulary} : V.Ty := .fin 256

/-- An unsized sequence of bytes (`[byte]`), available in every vocabulary. -/
abbrev bytesTy {V : Vocabulary} : V.Ty := .seq (.fin 256) none

private theorem scanMany_byte {V : Vocabulary} :
    ∀ (bs : List Nat), (∀ b, b ∈ bs → b < 256) →
      scanMany (Ty.scan V byteTy) bs.length bs = some []
  | [], _ => rfl
  | b :: bs, h => by
      have hb : b < 256 := h b List.mem_cons_self
      have hbs : ∀ x, x ∈ bs → x < 256 := fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons, scanMany, Ty.scan, byteTy, hb, ↓reduceIte, Option.bind_some]
      exact scanMany_byte bs hbs

/-- Any list of bytes (`< 256`), length-prefixed, reads as a literal of `bytesTy`. -/
theorem bytesLiteral_reads {V : Vocabulary} (bs : List Nat) (h : ∀ b, b ∈ bs → b < 256) :
    V.Reads bytesTy (bs.length :: bs) :=
  scanMany_byte bs h

private theorem readMany_byte {V : Vocabulary} (M : Model V) :
    ∀ (bs : List Nat), (∀ b, b ∈ bs → b < 256) →
      readMany (Ty.read M byteTy) bs.length bs = some (bs, [])
  | [], _ => rfl
  | b :: bs, h => by
      have hb : b < 256 := h b List.mem_cons_self
      have hbs : ∀ x, x ∈ bs → x < 256 := fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons, readMany, Ty.read, byteTy, hb, ↓reduceIte, Option.bind_some,
        readMany_byte M bs hbs, Option.map_some]

/-- Evaluating a byte-sequence literal recovers the exact byte list `bs`. -/
theorem bytesLiteral_val {V : Vocabulary} (M : Model V) (bs : List Nat)
    (h : ∀ b, b ∈ bs → b < 256) :
    Ty.readLiteral M bytesTy (bs.length :: bs) (bytesLiteral_reads bs h) = bs := by
  have hr := Ty.read_readLiteral M bytesTy (bs.length :: bs) (bytesLiteral_reads bs h)
  have heq : Ty.read M bytesTy (bs.length :: bs) = some (bs, []) := readMany_byte M bs h
  rw [heq] at hr
  exact (Prod.mk.inj (Option.some.inj hr)).1.symm

/-! ## Typed function references -/

/-- Reference to a total unconditional function in `fns` with exact input and output types. -/
structure TypedFnRef (V : Vocabulary) (fns : List (FnHeader V)) (ins outs : List V.Ty) where
  hdr : FnHeader V
  member : Member fns hdr
  insEq : hdr.ins = ins
  outsEq : hdr.outs = outs
  uncond : hdr.summary.requires = []
  canStopFalse : hdr.canStop = false

/-- Reference to a potentially-rejecting unconditional function in `fns`
(e.g. `LayoutSlot.read`, `recover`). -/
structure SafeFnRef (V : Vocabulary) (fns : List (FnHeader V)) (ins outs : List V.Ty) where
  hdr : FnHeader V
  member : Member fns hdr
  insEq : hdr.ins = ins
  outsEq : hdr.outs = outs
  uncond : hdr.summary.requires = []

/-- Emit a call to a `TypedFnRef` in `localDialect`. -/
def callLocal {V : Vocabulary} {fns : List (FnHeader V)} {ins outs : List V.Ty}
    (ref : TypedFnRef V fns ins outs) : LocalOp V fns ins outs :=
  cast (by rw [ref.insEq, ref.outsEq]) (LocalOp.call ref.member)

/-- Emit a call to a `SafeFnRef` in `localDialect`. -/
def callLocalSafe {V : Vocabulary} {fns : List (FnHeader V)} {ins outs : List V.Ty}
    (ref : SafeFnRef V fns ins outs) : LocalOp V fns ins outs :=
  cast (by rw [ref.insEq, ref.outsEq]) (LocalOp.call ref.member)

/-- Evaluate a `TypedFnRef` directly in `fnTable`. -/
def TypedFnRef.eval {V : Vocabulary} (M : Model V) {fns : List (FnHeader V)} {ins outs : List V.Ty}
    (ref : TypedFnRef V fns ins outs) (fnTable : FnTable M fns) (args : HList M.Val ins) :
    Local (HList M.Val outs) :=
  localOp M fnTable (callLocal ref) args

/-- Evaluate a `SafeFnRef` directly in `fnTable`. -/
def SafeFnRef.eval {V : Vocabulary} (M : Model V) {fns : List (FnHeader V)} {ins outs : List V.Ty}
    (ref : SafeFnRef V fns ins outs) (fnTable : FnTable M fns) (args : HList M.Val ins) :
    Local (HList M.Val outs) :=
  localOp M fnTable (callLocalSafe ref) args

end LayerBuild

end Zkc.Core
