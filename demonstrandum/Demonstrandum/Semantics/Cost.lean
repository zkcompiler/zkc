module

public import Demonstrandum.Semantics.Spec.Cost

/-!
# One step of the cost of code

The cost of code is two recursions on the code, as the interpreter is: one over a statement, a
body, statements in order and the arms of a branch, and one over code in hand, a package in
hand and what fills them. Each equation here is one step of a recursion at one form of the
code, and holds by `rfl`.

A proof about the cost of code rewrites by these equations and does not unfold a recursion of
the cost (`unfold`, `rw`, `simp` or `dsimp` with its name): that makes Lean derive the
equations of the whole recursion, with their proofs, in the module of the proof. The test of
what the libraries rest on checks that no module does.
-/

namespace Demonstrandum

open Quod.Datum

public section

variable (slots : List SlotCost) (packages : List PackageCost) (naturals : List Nat)
  (performing : Performing) (indices : List Nat)

/-! ## A statement -/

theorem costStatement_function (type : Ty) (key : Key) (statics : StaticArgs)
    (arguments : List Nat) :
    costStatement slots packages naturals (.compute type (.function key statics arguments))
        performing indices =
      .one (.function key) := by
  rfl

theorem costStatement_call (type : Ty) (slot : Nat) (written : List Size)
    (arguments : List Nat) :
    costStatement slots packages naturals (.call type slot written arguments) performing
        indices =
      match slots[slot]?, sizesAt naturals indices written with
      | some callee, some sizes => callee performing sizes
      | _, _ => fun _ => 0 := by
  rfl

theorem costStatement_op (type : Ty) (key : OperationKey) (statics : StaticArgs)
    (arguments : List Nat) :
    costStatement slots packages naturals (.op type key statics arguments) performing indices =
      match sizesAt naturals indices statics.naturals with
      | some sizes => performing key sizes
      | none => fun _ => 0 := by
  rfl

theorem costStatement_exit (which : Exit) :
    costStatement slots packages naturals (.exit which) performing indices = fun _ => 0 := by
  rfl

theorem costStatement_branch (type : Ty) (form : BranchForm) (subject : Nat)
    (arms : List Body) :
    costStatement slots packages naturals (.branch type form subject arms) performing indices =
      costArms slots packages naturals arms performing indices := by
  rfl

theorem costStatement_loop (type : Ty) (bound : Size) (carried : Ty) (initial : Nat)
    (over : List Nat) (item : Ty) (body : Body) :
    costStatement slots packages naturals (.loop type bound carried initial over item body)
        performing indices =
      fun counted =>
        if bound.wellScoped naturals.length indices.length then
          overRounds
            (fun round =>
              costBody slots packages naturals body performing
                (round :: (bound.eval naturals indices - round - 1) :: indices) counted)
            (bound.eval naturals indices)
        else 0 := by
  rfl

theorem costStatement_search (type : Ty) (bound : Size) (carried : Ty) (initial : Nat)
    (over : List Nat) (result : Ty) (body : Body) :
    costStatement slots packages naturals (.search type bound carried initial over result body)
        performing indices =
      fun counted =>
        if bound.wellScoped naturals.length indices.length then
          overRounds
            (fun round =>
              costBody slots packages naturals body performing
                (round :: (bound.eval naturals indices - round - 1) :: indices) counted)
            (bound.eval naturals indices)
        else 0 := by
  rfl

theorem costStatement_run (type : Ty) (body : Body) (package : Nat) (written : List Size)
    (arguments : List Nat) (state : Nat) :
    costStatement slots packages naturals (.run type body package written arguments state)
        performing indices =
      match packages[package]?, sizesAt naturals indices written with
      | some installed, some sizes =>
        costBody slots packages naturals body
          (fun key own => (installed performing sizes key own).getD (performing key own))
          indices
      | _, _ => fun _ => 0 := by
  rfl

/-! ## A body, statements in order and the arms of a branch -/

theorem costBody_mk (statements : List Statement) (result : Nat) :
    costBody slots packages naturals (.mk statements result) performing indices =
      costStatements slots packages naturals statements performing indices := by
  rfl

theorem costStatements_nil :
    costStatements slots packages naturals [] performing indices = fun _ => 0 := by
  rfl

theorem costStatements_cons (statement : Statement) (rest : List Statement) :
    costStatements slots packages naturals (statement :: rest) performing indices =
      fun counted =>
        costStatement slots packages naturals statement performing indices counted +
          costStatements slots packages naturals rest performing indices counted := by
  rfl

theorem costArms_nil :
    costArms slots packages naturals [] performing indices = fun _ => 0 := by
  rfl

theorem costArms_cons (arm : Body) (rest : List Body) :
    costArms slots packages naturals (arm :: rest) performing indices =
      fun counted =>
        max (costBody slots packages naturals arm performing indices counted)
          (costArms slots packages naturals rest performing indices counted) := by
  rfl

end

public section

/-! ## Code in hand, a package in hand and what fills them -/

theorem costIn_mk (code : Def) (naturals : Nat) (families : List Ty)
    (interfaces : List (List OperationKey)) (slots : List (Resolved × List Size))
    (packages : List (ResolvedPackage × List Size)) (performing : Performing)
    (given : List Nat) :
    costIn (.mk code naturals families interfaces slots packages) performing given =
      costBody (costsOf (given.take naturals) slots)
        (packageCostsOf (given.take naturals) packages) (given.drop naturals) code.body
        performing [] := by
  rfl

theorem packageCostIn_mk (code : Package) (naturals : Nat) (families : List Ty)
    (interfaces : List (List OperationKey)) (slots : List (Resolved × List Size))
    (packages : List (ResolvedPackage × List Size)) (performing : Performing)
    (given : List Nat) (key : OperationKey) (own : List Nat) :
    packageCostIn (.mk code naturals families interfaces slots packages) performing given key
        own =
      (code.body? key).map fun body =>
        costBody (costsOf (given.take naturals) slots)
          (packageCostsOf (given.take naturals) packages) (given.drop naturals ++ own) body
          performing [] := by
  rfl

end

end Demonstrandum
