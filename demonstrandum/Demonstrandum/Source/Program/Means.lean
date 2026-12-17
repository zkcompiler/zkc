module

public import Demonstrandum.Source.Program.Scope

/-!
# Code that means a run

The statement that the induction over a local description proves of each step: the code of the
step, with whatever follows it, is the run of the step, with whatever follows that, where what
follows agrees at every values of the code and outcome of the run that are tied at the scope
after the step (`Means`). It composes along a list of steps, and the code that unpacks a tuple
has it at the parts of the tuple.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## The statement -/

/-- **Code means a run** at the code's values and a wire so far: whatever follows the code,
and whatever follows the run, the two give one process, where what follows agrees at every
values of the code and outcome of the run that are tied at the scope after. -/
def Means (environment : Environment I) (naturals indices : List Nat) (code : List Statement)
    (run : Process I (Held I)) (after : CodeScope) (values wired : List (Val I.carrier)) : Prop :=
  ∀ (rest : List Statement) (result : Nat) (next : Held I → Process I (Val I.carrier)),
    (∀ later out, Tied after later out.1 (wired ++ out.2) →
      evalStatements I environment naturals rest result indices later = next out) →
    evalStatements I environment naturals (code ++ rest) result indices values = run >>= next

/-- No code means the run that does nothing. -/
theorem Means.nil {environment : Environment I} {naturals indices : List Nat} {scope : CodeScope}
    {values held wired : List (Val I.carrier)} (tied : Tied scope values held wired) :
    Means environment naturals indices [] (pure (held, [])) scope values wired := by
  intro rest result next agree
  rw [List.nil_append, pure_bind]
  exact agree values (held, []) (by simpa using tied)

/-- Code and then code means a run and then a run, the wires in order. -/
theorem Means.append {environment : Environment I} {naturals indices : List Nat}
    {first second : List Statement} {run : Process I (Held I)}
    {then_ : Held I → Process I (Held I)} {middle after : CodeScope}
    {values wired : List (Val I.carrier)}
    (one : Means environment naturals indices first run middle values wired)
    (two : ∀ later out, Tied middle later out.1 (wired ++ out.2) →
      Means environment naturals indices second (then_ out) after later (wired ++ out.2)) :
    Means environment naturals indices (first ++ second)
      (run >>= fun out => (fun others => (others.1, out.2 ++ others.2)) <$> then_ out)
      after values wired := by
  intro rest result next agree
  rw [List.append_assoc, one (second ++ rest) result
    (fun out => then_ out >>= fun others => next (others.1, out.2 ++ others.2))]
  · simp only [bind_assoc, bind_map_left]
  · intro later out tied
    exact two later out tied rest result _ fun last others tiedLast =>
      agree last (others.1, out.2 ++ others.2) (by simpa [List.append_assoc] using tiedLast)

/-! ## The parts of a tuple -/

/-- As many parts of a tuple as asked, from a part on. Where no part is asked, any value gives
none; otherwise a value that is no tuple, or a tuple with no such part, is a fault. -/
def partsFrom (part : Nat) : Nat → Val I.carrier → Except Ending (List (Val I.carrier))
  | 0, _ => .ok []
  | count + 1, .tuple items =>
    match items[part]? with
    | some item => (item :: ·) <$> partsFrom (part + 1) count (.tuple items)
    | none => .error .fault
  | _ + 1, _ => .error .fault

theorem unpack_cons_code (level part : Nat) (type : Ty) (rest : List Ty) (scope : CodeScope) :
    (CodeScope.unpack level part (type :: rest) scope).1 =
      .compute type (.project (scope.at level) part) ::
        (CodeScope.unpack level (part + 1) rest scope.bind).1 := rfl

theorem unpack_cons_scope (level part : Nat) (type : Ty) (rest : List Ty) (scope : CodeScope) :
    (CodeScope.unpack level part (type :: rest) scope).2 =
      (CodeScope.unpack level (part + 1) rest scope.bind).2 := rfl

/-- **The code that unpacks a tuple means its parts.** -/
theorem unpack_means (environment : Environment I) (naturals indices : List Nat) (level : Nat)
    (source : Val I.carrier) :
    (types : List Ty) → (part : Nat) → (scope : CodeScope) →
    (values held wired : List (Val I.carrier)) →
    Tied scope values held wired → atLevel values level = some source →
    ∀ (rest : List Statement) (result : Nat)
      (next : List (Val I.carrier) → Process I (Val I.carrier)),
      (∀ parts, Tied (CodeScope.unpack level part types scope).2 (parts.reverse ++ values)
          (parts.reverse ++ held) wired →
        evalStatements I environment naturals rest result indices (parts.reverse ++ values) =
          next parts) →
      evalStatements I environment naturals ((CodeScope.unpack level part types scope).1 ++ rest)
          result indices values =
        orEnd (partsFrom part types.length source) >>= next
  | [], part, scope, values, held, wired, tied, _, rest, result, next, agree => by
    simp only [CodeScope.unpack, List.nil_append, List.length_nil, partsFrom, orEnd, pure_bind]
    exact agree [] (by simpa [CodeScope.unpack] using tied)
  | type :: more, part, scope, values, held, wired, tied, found, rest, result, next, agree => by
    have below := atLevel_some found
    have here : values[scope.at level]? = some source := by
      rw [CodeScope.at, ← tied.depth, atLevel_position below, found]
    rw [unpack_cons_code, List.cons_append, evalStatements_cons, evalStatement_compute,
      List.length_cons]
    simp only [evalExpression, here]
    cases source with
    | tuple items =>
      cases item : items[part]? with
      | none => simp [partsFrom, item, inScope, orEnd]
      | some first =>
        simp only [partsFrom, item, inScope, orEnd, pure_bind]
        rw [unpack_means environment naturals indices level (.tuple items) more (part + 1)
          scope.bind (first :: values) (first :: held) wired (tied.bind first)
          (by rw [atLevel_cons _ _ below]; exact found) rest result
          (fun parts => next (first :: parts))]
        · cases partsFrom (part + 1) more.length (Val.tuple items) <;> simp [orEnd]
        · intro parts tiedParts
          have last := agree (first :: parts)
            (by simpa [unpack_cons_scope, List.reverse_cons, List.append_assoc] using tiedParts)
          simpa [List.reverse_cons, List.append_assoc] using last
    | _ => simp [partsFrom, orEnd]

theorem partsFrom_none (part : Nat) (value : Val I.carrier) :
    partsFrom part 0 value = .ok [] := by
  cases value <;> rfl

theorem partsFrom_succ (part count : Nat) (items : List (Val I.carrier)) :
    partsFrom part (count + 1) (.tuple items) =
      match items[part]? with
      | some item => (item :: ·) <$> partsFrom (part + 1) count (.tuple items)
      | none => .error .fault := rfl

theorem partsFrom_segment (items : List (Val I.carrier)) {part : Nat}
    (within : part < items.length) (count : Nat) :
    (items.drop part).take (count + 1) = items[part] :: (items.drop (part + 1)).take count := by
  rw [List.drop_eq_getElem_cons within, List.take_succ_cons]

/-- The parts of a tuple from a part on are a segment of its items. -/
theorem partsFrom_tuple (items : List (Val I.carrier)) : (count part : Nat) →
    partsFrom part (count + 1) (.tuple items) =
      if part + count < items.length then .ok ((items.drop part).take (count + 1))
      else .error .fault
  | 0, part => by
    rw [partsFrom_succ, partsFrom_none]
    by_cases within : part < items.length
    · rw [List.getElem?_eq_getElem within, partsFrom_segment items within]
      simp [within]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt within)]
      simp [within]
  | count + 1, part => by
    rw [partsFrom_succ, partsFrom_tuple items count (part + 1)]
    by_cases within : part < items.length
    · rw [List.getElem?_eq_getElem within, partsFrom_segment items within (count + 1)]
      by_cases enough : part + 1 + count < items.length
      · have more : part + (count + 1) < items.length := by omega
        simp [enough, more]
      · have less : ¬ part + (count + 1) < items.length := by omega
        simp [enough, less]
    · have less : ¬ part + (count + 1) < items.length := by omega
      rw [List.getElem?_eq_none (Nat.le_of_not_lt within)]
      simp [less]

/-- The parts of a tuple from its first are its first parts. -/
theorem partsFrom_zero (count : Nat) (value : Val I.carrier) :
    partsFrom 0 count value = partsOf count value := by
  cases count with
  | zero => rfl
  | succ count =>
    cases value with
    | tuple items => rw [partsFrom_tuple]; simp [partsOf]
    | _ => rfl

/-! ## A value computed -/

/-- A part of a tuple at a level, computed. -/
theorem compute_project {environment : Environment I} {naturals indices : List Nat}
    {scope : CodeScope} {values held wired : List (Val I.carrier)}
    (tied : Tied scope values held wired) {level part : Nat} {items : List (Val I.carrier)}
    {value : Val I.carrier} (found : atLevel values level = some (.tuple items))
    (item : items[part]? = some value) (type : Ty) (rest : List Statement) (result : Nat) :
    evalStatements I environment naturals (.compute type (.project (scope.at level) part) :: rest)
        result indices values =
      evalStatements I environment naturals rest result indices (value :: values) := by
  have here : values[scope.at level]? = some (.tuple items) := by
    rw [CodeScope.at, ← tied.depth, atLevel_position (atLevel_some found), found]
  rw [evalStatements_cons, evalStatement_compute]
  simp only [evalExpression, here, item]
  rfl

/-- A tuple of the values at places, computed. -/
theorem compute_tuple {environment : Environment I} {naturals indices : List Nat}
    {values found : List (Val I.carrier)} {places : List Nat}
    (at_ : valuesAt values places = some found) (type : Ty) (rest : List Statement)
    (result : Nat) :
    evalStatements I environment naturals (.compute type (.tuple places) :: rest) result indices
        values =
      evalStatements I environment naturals rest result indices (.tuple found :: values) := by
  rw [evalStatements_cons, evalStatement_compute]
  simp only [evalExpression, at_]
  rfl

end

end Demonstrandum.Source
