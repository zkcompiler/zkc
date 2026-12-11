module

public import Demonstrandum.Semantics.Spec.Eval

/-!
# One step of the interpreter

The interpreter is a recursion on the code. Each equation here is one step of it at one
construct: the meaning of a statement of that form, of a body, of statements in order, of an
arm, of code in hand and of what fills a slot. Each holds by `rfl`, since the interpreter's
body is exposed.

A proof about the meaning of code rewrites by these equations. It does not unfold the
interpreter (`unfold`, or `simp` and `rw` with the name of an interpreter's function): that
makes Lean derive the equations of the whole recursion again, with their proofs, and writes
them into the published part of the module that asked. The test of what the libraries rest
on lists the modules that still do, and that list only gets shorter.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary) (environment : Environment I)
  (naturals indices : List Nat) (values : List (Val I.carrier))

/-! ## A statement -/

theorem evalStatement_compute (type : Ty) (value : Expression) :
    evalStatement I environment naturals (.compute type value) indices values =
      orEnd (evalExpression I environment naturals indices values type value) := by
  rfl

theorem evalStatement_call (type : Ty) (slot : Nat) (given : List NatExpr)
    (arguments : List Nat) :
    evalStatement I environment naturals (.call type slot given arguments) indices values =
      match (do
          let callee ← inScope environment.slots[slot]?
          let sizes ← given.mapM (strict naturals indices)
          let found ← inScope (valuesAt values arguments)
          pure (callee, sizes, found) : Except Ending _) with
      | .ok (callee, sizes, found) => callee sizes found
      | .error which => exit which := by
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
      match form, values[subject]? with
      | .boolean, some (.bool false) => evalArm I environment naturals arms 0 indices values
      | .boolean, some (.bool true) => evalArm I environment naturals arms 1 indices values
      | .natural, some (.nat chosen) =>
        evalArm I environment naturals arms (min chosen (arms.length - 1)) indices values
      | .variant, some (.inject position payload) =>
        evalArm I environment naturals arms position indices (payload :: values)
      | _, _ => exit .fault := by
  rfl

theorem evalStatement_loop (type : Ty) (bound : NatExpr) (carried : Ty) (initial : Nat)
    (item : Ty) (body : Body) :
    evalStatement I environment naturals (.loop type bound carried initial item body) indices
        values =
      match (do
          let start ← inScope values[initial]?
          let count ← strict naturals indices bound
          pure (start, count) : Except Ending _) with
      | .ok (start, count) =>
        (fun result => Val.tuple [result.1, .sequence (Array.ofFn result.2)]) <$>
          rounds count (fun index carried =>
            evalBody I environment naturals body (index.val :: indices) (carried :: values) >>= fun
              | .tuple [next, item] => pure (next, item)
              | _ => exit .fault) start
      | .error which => exit which := by
  rfl

theorem evalStatement_search (type : Ty) (bound : NatExpr) (carried : Ty) (initial : Nat)
    (result : Ty) (body : Body) :
    evalStatement I environment naturals (.search type bound carried initial result body)
        indices values =
      match (do
          let start ← inScope values[initial]?
          let count ← strict naturals indices bound
          pure (start, count) : Except Ending _) with
      | .ok (start, count) =>
        (fun
          | .inl last => Val.inject 0 last
          | .inr result => Val.inject 1 result) <$>
          search count (fun index carried =>
            evalBody I environment naturals body (index :: indices) (carried :: values) >>= fun
              | .inject 0 next => pure (.inl next)
              | .inject 1 result => pure (.inr result)
              | _ => exit .fault) start
      | .error which => exit which := by
  rfl

theorem evalStatement_run (type : Ty) (body : Body) (package : Nat)
    (given : List NatExpr) (arguments : List Nat) (state : Nat) :
    evalStatement I environment naturals (.run type body package given arguments state) indices
        values =
      match (do
          let install ← inScope environment.packages[package]?
          let sizes ← given.mapM (strict naturals indices)
          let found ← inScope (valuesAt values arguments)
          let start ← inScope values[state]?
          let handler ← install sizes found
          pure (handler, start) : Except Ending _) with
      | .ok (handler, start) =>
        (fun result => Val.tuple [result.1, result.2]) <$>
          (simulateQ (underPackage I handler)
            (evalBody I environment naturals body indices values)).run start
      | .error which => exit which := by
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
    (interfaces : List (List OperationKey)) (slots : List (Resolved × List NatExpr))
    (packages : List (ResolvedPackage × List NatExpr)) (given : List Nat) :
    meaning I (.mk code own families interfaces slots packages) given values =
      if own ≤ given.length then
        eval I
          ⟨families.map (Ty.family (given.take own) [] []),
            meanings I (given.take own) slots,
            packageMeanings I (given.take own) packages⟩
          code (given.drop own) values
      else exit .fault := by
  rfl

theorem packageMeaning_mk (code : Package) (own : Nat) (families : List Ty)
    (interfaces : List (List OperationKey)) (slots : List (Resolved × List NatExpr))
    (packages : List (ResolvedPackage × List NatExpr)) (given : List Nat) :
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

theorem meanings_cons (own : List Nat) (filler : Resolved) (leading : List NatExpr)
    (rest : List (Resolved × List NatExpr)) :
    meanings I own ((filler, leading) :: rest) =
      (fun given values =>
        match leading.mapM (strict own []) with
        | .ok sizes => meaning I filler (sizes ++ given) values
        | .error which => exit which) :: meanings I own rest := by
  rfl

theorem packageMeanings_nil (own : List Nat) : packageMeanings I own [] = [] := by
  rfl

theorem packageMeanings_cons (own : List Nat) (filler : ResolvedPackage)
    (leading : List NatExpr) (rest : List (ResolvedPackage × List NatExpr)) :
    packageMeanings I own ((filler, leading) :: rest) =
      (fun given values =>
        (leading.mapM (strict own [])).bind fun sizes =>
          packageMeaning I filler (sizes ++ given) values) ::
        packageMeanings I own rest := by
  rfl

end

end Demonstrandum
