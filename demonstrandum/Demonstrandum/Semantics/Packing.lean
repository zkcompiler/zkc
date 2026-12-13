module

public import Quod.Datum.Check.Code
public import Quod.Description.Packing
public import Demonstrandum.Semantics.Steps
public import Demonstrandum.Semantics.Types.Size

/-!
# Packing the witnesses of a live program
-/

namespace Demonstrandum

open Quod.Datum

public section

private theorem gatherArguments {α : Type} (xs extra : List α) :
    valuesAt (xs.reverse ++ extra) (List.range xs.length).reverse = some xs := by
  induction xs generalizing extra with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range_succ, List.reverse_append, List.reverse_cons]
    simp only [List.reverse_singleton, List.singleton_append, List.append_assoc]
    rw [valuesAt, ih]
    simp

private theorem sizedFrom (xs before : List Nat) :
    ((List.range' before.length xs.length).map Size.parameter).mapM (sized (before ++ xs) []) =
      .ok xs := by
  induction xs generalizing before with
  | nil => rfl
  | cons x xs ih =>
    have e := ih (before ++ [x])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at e
    rw [List.length_cons, List.range'_succ, List.map_cons, List.mapM_cons, e]
    have h : sized (before ++ x :: xs) [] (.parameter before.length) = .ok x := by
      simp [sized, Size.wellScoped_parameter, Size.eval_parameter, List.getD_eq_getElem?_getD]
    rw [h]
    rfl

private theorem sizedParameters (xs : List Nat) :
    ((List.range xs.length).map Size.parameter).mapM (sized xs []) = .ok xs := by
  simpa [List.range_eq_range'] using sizedFrom xs []

private def openTuple (ws : List Ty) (i : Nat) :=
  (ws.zipIdx i).map fun (w, j) => Statement.compute w (.project j j)

variable {v : Vocabulary} (I : Interpretation v) (e : Environment I) (ns : List Nat)
  (c : Val I.carrier) (rest : List Statement) (result : Nat)

private theorem projectFields (ws : List Ty) (vs seen : List (Val I.carrier))
    (arity : vs.length = ws.length) :
    evalStatements I e ns (openTuple ws seen.length ++ rest) result []
        (seen.reverse ++ [.tuple (seen ++ vs), c]) =
      evalStatements I e ns rest result []
        ((seen ++ vs).reverse ++ [.tuple (seen ++ vs), c]) := by
  induction ws generalizing vs seen with
  | nil =>
    cases vs with
    | nil => simp [openTuple]
    | cons => simp at arity
  | cons w ws ih =>
    cases vs with
    | nil => simp at arity
    | cons x vs =>
      simp only [List.length_cons, Nat.succ.injEq] at arity
      have first : openTuple (w :: ws) seen.length =
          .compute w (.project seen.length seen.length) :: openTuple ws (seen.length + 1) := by
        simp [openTuple]
      rw [first, List.cons_append, evalStatements_cons, evalStatement_compute, evalExpression]
      have step := ih vs (seen ++ [x]) arity
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append, List.reverse_append, List.reverse_singleton] at step
      simp only [List.getElem?_append_right (by simp : seen.reverse.length ≤ seen.length),
        List.length_reverse, Nat.sub_self, List.getElem?_cons_zero, le_refl,
        List.getElem?_append_right, inScope, orEnd, pure_bind]
      simpa only [List.reverse_append, List.append_assoc, List.cons_append] using step

private theorem callUnpacked (live : Resolved) (out : Ty) (vs : List (Val I.carrier))
    (slot : e.slots = [meaning I live]) :
    evalStatements I e ns
      [.call out 0 ((List.range ns.length).map Size.parameter)
        ((vs.length + 1) :: (List.range vs.length).reverse)] 0 []
      (vs.reverse ++ [.tuple vs, c]) = meaning I live ns (c :: vs) := by
  have args : valuesAt (vs.reverse ++ [.tuple vs, c])
      ((vs.length + 1) :: (List.range vs.length).reverse) = some (c :: vs) := by
    rw [valuesAt, gatherArguments]
    simp
  rw [evalStatements_cons, evalStatement_call, callMeaning, slot, sizedParameters, args]
  simp [inScope, evalStatements_nil, orEnd, Except.bind, Bind.bind]
  rfl

private theorem packing (live adapter : Resolved) (ws : List Ty) (claim : Ty)
    (params : live.signature.parameters = claim :: ws)
    (built : live.packWitnesses v = some adapter)
    (vocab : v.holds v = true) (sizes : ns.length = live.signature.naturals)
    (vs : List (Val I.carrier)) (arity : vs.length = ws.length) :
    meaning I adapter ns [c, .tuple vs] = meaning I live ns (c :: vs) := by
  simp only [Resolved.packWitnesses, params] at built
  cases built
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, List.map_nil,
    meanings_cons, meanings_nil, packageMeanings_nil, List.mapM_nil]
  rw [eval]
  simp only [vocab, List.length_cons, List.length_nil, sizes, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, evalBody_mk]

  let e : Environment I := ⟨[], [meaning I live], []⟩
  let call := Statement.call live.signature.result 0 ((List.range ns.length).map Size.parameter)
    ((vs.length + 1) :: (List.range vs.length).reverse)
  have openIt := projectFields I e ns c [call] 0 ws vs [] arity
  rw [← sizes, ← arity]
  exact openIt.trans (callUnpacked I e ns c live live.signature.result vs rfl)

/-- Packing a checked call preserves the whole process, including any effects and exits.
The values need only have the indicated arity. -/
theorem meaning_packWitnesses (live adapter : Resolved) (ws : List Ty) (claim : Ty)
    (params : live.signature.parameters = claim :: ws)
    (built : live.packWitnesses v = some adapter)
    (valid : adapter.checked v = true) (sizes : ns.length = live.signature.naturals)
    (vs : List (Val I.carrier)) (arity : vs.length = ws.length) :
    meaning I adapter ns [c, .tuple vs] = meaning I live ns (c :: vs) := by
  apply packing I ns c live adapter ws claim params built _ sizes vs arity
  simp only [Resolved.packWitnesses, params] at built
  cases built
  simp only [Resolved.checked, Bool.and_eq_true] at valid
  exact valid.1.1.1.1

end

end Demonstrandum
