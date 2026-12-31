module

public import Demonstrandum.Semantics.Spec.Eval
import Demonstrandum.Semantics.Types.Size

/-!
# One step of the interpreter

The interpreter is two recursions on the code: one over a statement, a body, statements in
order and an arm, and one over code in hand, a package in hand and what fills them. Each
equation here is one step of a recursion at one form of the code. The step of a statement
that holds code is the meaning of its construct (`callMeaning`, `branchMeaning`,
`loopMeaning`, `searchMeaning`, `runMeaning`) at the meanings of the code that it holds. Each
equation holds by `rfl`, since the interpreter's body is exposed.

A proof about the meaning of code rewrites by these equations and then, where it needs what a
construct does, unfolds the construct's meaning, which is a definition and no recursion. It
does not unfold a recursion of the interpreter (`unfold`, `rw` or `simp` with its name): that
makes Lean derive the equations of the whole recursion, with their proofs, in the module of
the proof. The test of what the libraries rest on checks that no module does.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary) (environment : Environment I)
  (naturals indices : List Nat) (values : List (Val I.carrier))

/-! ## Steps of `Except` -/

theorem except_bind_ok {ε α β : Type} (value : α) (next : α → Except ε β) :
    (Except.ok value >>= next) = next value := rfl

/-- The same at the function that the monad's bind is. -/
theorem exceptBind_ok {ε α β : Type} (value : α) (next : α → Except ε β) :
    (Except.ok value).bind next = next value := rfl

theorem except_pure_ok {ε α : Type} (value : α) : (pure value : Except ε α) = .ok value := rfl

theorem except_map_ok {ε α β : Type} (value : α) (change : α → β) :
    (change <$> (Except.ok value : Except ε α)) = .ok (change value) := rfl

/-! ## A statement -/

theorem evalStatement_compute (type : Ty) (value : Expression) :
    evalStatement I environment naturals (.compute type value) indices values =
      orEnd (evalExpression I environment naturals indices values value) := by
  rfl

theorem evalStatement_call (type : Ty) (slot : Nat) (given : List Size)
    (arguments : List Nat) :
    evalStatement I environment naturals (.call type slot given arguments) indices values =
      callMeaning environment naturals indices values slot given arguments := by
  rfl

theorem evalStatement_op (type : Ty) (key : OperationKey) (statics : StaticArgs)
    (arguments : List Nat) :
    evalStatement I environment naturals (.op type key statics arguments) indices values =
      evalOperation I environment naturals indices values key statics arguments := by
  rfl

theorem evalStatement_exit (which : Exit) :
    evalStatement I environment naturals (.exit which) indices values =
      exit (.ofExit which) := by
  rfl

theorem evalStatement_branch (type : Ty) (form : BranchForm) (subject : Nat)
    (arms : List Body) :
    evalStatement I environment naturals (.branch type form subject arms) indices values =
      branchMeaning form values[subject]? arms.length values fun position values =>
        evalArm I environment naturals arms position indices values := by
  rfl

theorem evalStatement_loop (type : Ty) (bound : Size) (carried : Ty) (initial : Nat)
    (over : List Nat) (item : Ty) (body : Body) :
    evalStatement I environment naturals (.loop type bound carried initial over item body)
        indices values =
      loopMeaning naturals indices values bound initial over fun done after carried items =>
        evalBody I environment naturals body (done :: after :: indices)
          (carried :: items.reverse ++ values) := by
  rfl

theorem evalStatement_search (type : Ty) (bound : Size) (carried : Ty) (initial : Nat)
    (over : List Nat) (result : Ty) (body : Body) :
    evalStatement I environment naturals (.search type bound carried initial over result body)
        indices values =
      searchMeaning naturals indices values bound initial over fun done after carried items =>
        evalBody I environment naturals body (done :: after :: indices)
          (carried :: items.reverse ++ values) := by
  rfl

theorem evalStatement_run (type : Ty) (body : Body) (package : Nat)
    (given : List Size) (arguments : List Nat) (state : Nat) :
    evalStatement I environment naturals (.run type body package given arguments state) indices
        values =
      runMeaning environment naturals indices values package given arguments state
        (evalBody I environment naturals body indices values) := by
  rfl

/-! ## A body, statements in order, an arm -/

theorem evalBody_mk (statements : List Statement) (result : Nat) :
    evalBody I environment naturals (.mk statements result) indices values =
      evalStatements I environment naturals statements result indices values := by
  rfl

theorem evalStatements_nil (result : Nat) :
    evalStatements I environment naturals [] result indices values =
      orEnd (inScope values[result]?) := by
  rfl

theorem evalStatements_cons (statement : Statement) (rest : List Statement) (result : Nat) :
    evalStatements I environment naturals (statement :: rest) result indices values =
      evalStatement I environment naturals statement indices values >>= fun value =>
        evalStatements I environment naturals rest result indices (value :: values) := by
  rfl

theorem evalArm_nil (position : Nat) :
    evalArm I environment naturals [] position indices values = exit .fault := by
  rfl

theorem evalArm_zero (arm : Body) (rest : List Body) :
    evalArm I environment naturals (arm :: rest) 0 indices values =
      evalBody I environment naturals arm indices values := by
  rfl

theorem evalArm_succ (arm : Body) (rest : List Body) (position : Nat) :
    evalArm I environment naturals (arm :: rest) (position + 1) indices values =
      evalArm I environment naturals rest position indices values := by
  rfl

/-! ## Code in hand and what fills it -/

theorem meaning_mk (code : Def) (own : Nat) (families : List Ty)
    (interfaces : List (List OperationKey)) (slots : List (Resolved × List Size))
    (packages : List (ResolvedPackage × List Size)) (given : List Nat) :
    meaning I (.mk code own families interfaces slots packages) given values =
      if own ≤ given.length then
        eval I
          ⟨families.map (Ty.family (given.take own) [] []),
            meanings I (given.take own) slots,
            packageMeanings I (given.take own) packages⟩
          code (given.drop own) values
      else exit .fault := by
  rfl

/-- **Code that is given other than its naturals faults.** -/
theorem meaning_miscounted (program : Resolved) {given : List Nat}
    (wrong : given.length ≠ program.signature.naturals) :
    meaning I program given values = exit .fault := by
  obtain ⟨code, own, families, interfaces, slots, packages⟩ := program
  have counted : given.length ≠ own + code.signature.naturals := wrong
  rw [meaning_mk]
  split
  · have dropped : ((given.drop own).length == code.signature.naturals) = false := by
      rw [beq_eq_false_iff_ne, List.length_drop]
      omega
    simp only [eval, dropped, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · rfl

theorem packageMeaning_mk (code : Package) (own : Nat) (families : List Ty)
    (interfaces : List (List OperationKey)) (slots : List (Resolved × List Size))
    (packages : List (ResolvedPackage × List Size)) (given : List Nat) :
    packageMeaning I (.mk code own families interfaces slots packages) given values =
      if own ≤ given.length then
        evalPackage I
          ⟨families.map (Ty.family (given.take own) [] []),
            meanings I (given.take own) slots,
            packageMeanings I (given.take own) packages⟩
          code (given.drop own) values
      else .error .fault := by
  rfl

theorem meanings_nil (own : List Nat) : meanings I own [] = [] := by
  rfl

theorem meanings_cons (own : List Nat) (filler : Resolved) (leading : List Size)
    (rest : List (Resolved × List Size)) :
    meanings I own ((filler, leading) :: rest) =
      (fun given values =>
        match leading.mapM (sized own []) with
        | .ok sizes => meaning I filler (sizes ++ given) values
        | .error which => exit which) :: meanings I own rest := by
  rfl

theorem packageMeanings_nil (own : List Nat) : packageMeanings I own [] = [] := by
  rfl

theorem packageMeanings_cons (own : List Nat) (filler : ResolvedPackage)
    (leading : List Size) (rest : List (ResolvedPackage × List Size)) :
    packageMeanings I own ((filler, leading) :: rest) =
      (fun given values =>
        (leading.mapM (sized own [])).bind fun sizes =>
          packageMeaning I filler (sizes ++ given) values) ::
        packageMeanings I own rest := by
  rfl

/-- Fillers with no leading natural mean what they mean. -/
theorem meanings_unled (own : List Nat) : (fillers : List Resolved) →
    meanings I own (fillers.map (·, [])) = fillers.map (meaning I)
  | [] => rfl
  | filler :: rest => by
    rw [List.map_cons, meanings_cons, meanings_unled own rest, List.map_cons]
    rfl

/-- Packages with no leading natural mean what they mean. -/
theorem packageMeanings_unled (own : List Nat) : (fillers : List ResolvedPackage) →
    packageMeanings I own (fillers.map (·, [])) = fillers.map (packageMeaning I)
  | [] => rfl
  | filler :: rest => by
    rw [List.map_cons, packageMeanings_cons, packageMeanings_unled own rest, List.map_cons]
    rfl

/-- The value of a size that code gives, as a condition on its scope. -/
theorem sized_eq (naturals indices : List Nat) (size : Size) :
    sized naturals indices size =
      if size.wellScoped naturals.length indices.length then .ok (size.eval naturals indices)
      else .error .fault := by
  unfold sized Size.at?
  by_cases within : size.wellScoped naturals.length indices.length = true <;> simp [within]

/-- A literal size has its value at every natural. -/
theorem sized_literal (naturals indices : List Nat) (value : Nat) :
    sized naturals indices (.literal value) = .ok value := by
  simp [sized_eq, Size.wellScoped_literal, Size.eval_literal]

/-- The sizes that are written as literals are their values. -/
theorem sized_literals (naturals indices : List Nat) : (values : List Nat) →
    (values.map Size.literal).mapM (sized naturals indices) = .ok values
  | [] => rfl
  | value :: rest => by
    rw [List.map_cons, List.mapM_cons, sized_literal, sized_literals naturals indices rest]
    rfl

/-- The parameters from a position on, at naturals that hold others before them, are the
naturals after the others. -/
theorem sized_parametersFrom (naturals before : List Nat) :
    ((List.range' before.length naturals.length).map Size.parameter).mapM
        (sized (before ++ naturals) []) = .ok naturals := by
  induction naturals generalizing before with
  | nil => rfl
  | cons natural naturals ih =>
    have rest := ih (before ++ [natural])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at rest
    rw [List.length_cons, List.range'_succ, List.map_cons, List.mapM_cons, rest]
    have first : sized (before ++ natural :: naturals) [] (.parameter before.length) =
        .ok natural := by
      simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter, List.getD_eq_getElem?_getD]
    rw [first]
    rfl

/-- The parameters of an instance at its own naturals are those naturals. -/
theorem sized_parameters (naturals : List Nat) :
    ((List.range naturals.length).map Size.parameter).mapM (sized naturals []) =
      .ok naturals := by
  simpa [List.range_eq_range'] using sized_parametersFrom naturals []

end

end Demonstrandum
