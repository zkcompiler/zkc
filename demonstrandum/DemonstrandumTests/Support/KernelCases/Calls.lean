module

public import Demonstrandum.Semantics.Loops
public import DemonstrandumTests.Support.KernelCases.Computed
public meta import DemonstrandumTests.Support.KernelCases.Computed

/-!
Two functions that are not known and do the same (`Alike`), the law of a call of each, and what is
given of such functions.

A computation that calls such a function stops there. Where another one stops at the other
function, at the same numbers and values, the two go on after one process, and what follows is
compared at each thing that this process can give.
-/

namespace DemonstrandumTests.KernelCases

open Demonstrandum
open Quod.Datum (GroundTy Vocabulary)

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- **Two functions do the same**: at `count` numbers and at values that are written at the `types`
which these numbers give, both are made of what one process gives there. -/
structure Alike {α : Type} (count : Nat) (types : List Nat → List GroundTy)
    {answer : List Nat → Type}
    (process : (numbers : List Nat) → ElAll I.carrier (types numbers) → Process I (answer numbers))
    (one : List Nat → List (Val I.carrier) → Process I α)
    (made : (numbers : List Nat) → answer numbers → α)
    (other : List Nat → List (Val I.carrier) → Process I (Val I.carrier))
    (made' : (numbers : List Nat) → answer numbers → Val I.carrier) : Prop where
  left : ∀ numbers values, numbers.length = count →
    one numbers (encodeAll I.carrier _ values) = made numbers <$> process numbers values
  right : ∀ numbers values, numbers.length = count →
    other numbers (encodeAll I.carrier _ values) = made' numbers <$> process numbers values

/-- A process, where it is what a function gives at these numbers and values. A computation that
meets it stops there. -/
@[expose] def calledAt {α : Type} (_ : List Nat) (_ : List (Val I.carrier))
    (process : Process I α) : Process I α :=
  process

/-- **Two calls of functions that do the same go on alike**, where what follows them agrees at each
thing that the one process can give. Each call stands in what goes on with it (`around`,
`around'`), which leaves every node of the call in front. -/
theorem Alike.calls {α β : Type} {count : Nat} {types : List Nat → List GroundTy}
    {answer : List Nat → Type}
    {process : (numbers : List Nat) → ElAll I.carrier (types numbers) → Process I (answer numbers)}
    {one : List Nat → List (Val I.carrier) → Process I α}
    {made : (numbers : List Nat) → answer numbers → α}
    {other : List Nat → List (Val I.carrier) → Process I (Val I.carrier)}
    {made' : (numbers : List Nat) → answer numbers → Val I.carrier}
    (alike : Alike count types process one made other made')
    (around : Process I α → Process I β) (around' : Process I (Val I.carrier) → Process I β)
    (leaves : ∀ (node : _) (next : (signature I).Range node → Process I _),
      around (PFunctor.FreeM.liftBind node next) =
        PFunctor.FreeM.liftBind node fun reply => around (next reply))
    (leaves' : ∀ (node : _) (next : (signature I).Range node → Process I _),
      around' (PFunctor.FreeM.liftBind node next) =
        PFunctor.FreeM.liftBind node fun reply => around' (next reply))
    {numbers first second : List Nat} (counted : numbers.length = count)
    (isFirst : first = numbers) (isSecond : second = numbers)
    {values values' : List (Val I.carrier)} {read : ElAll I.carrier (types numbers)}
    (isRead : values = encodeAll I.carrier _ read) (same : values' = values)
    {call : Process I α} (isCall : call = one first values)
    (agree : ∀ value : answer numbers,
      around (pure (made numbers value)) = around' (pure (made' numbers value))) :
    around call = around' (other second values') := by
  subst isCall isFirst isSecond same isRead
  rw [alike.left _ _ counted, alike.right _ _ counted, around_process around leaves,
    around_process around' leaves', bind_map_left, bind_map_left]
  exact congrArg _ (funext agree)

end

public meta section

open Lean Meta

/-- A proof that two functions do the same (`Alike`), with the statement. And what the other
function is, with the proof, where that is given too. -/
structure Same where
  proof : Expr
  statement : Expr
  whole? : Option (Expr × Expr)

/-- One of the arguments of the statement that two functions do the same. -/
def Same.of (same : Same) (place : Nat) : Expr := same.statement.getArg! place

/-- The two functions that do the same. -/
def Same.one (same : Same) : Expr := same.of 7
def Same.other (same : Same) : Expr := same.of 9

/-- The proofs that are given, that two functions do the same, each with what is given of the other
one. -/
def samesGiven : MetaM (Array Same) := do
  let given ← (← getLCtx).foldlM (init := #[]) fun given one => do
    if one.isImplementationDetail then return given
    return given.push (one.toExpr, ← instantiateMVars one.type)
  return given.filterMap fun (proof, statement) => do
    guard (statement.isAppOfArity ``Alike 11)
    let other := statement.getArg! 9
    let whole? := given.findSome? fun (proof, statement) => do
      let (_, one, whole) ← statement.eq?
      guard (one == other)
      return (whole, proof)
    return { proof, statement, whole? }

/-- The numbers and the values of a call, and the process that it is. -/
def callOf (term : Expr) : KernelM (Expr × Expr × Expr) :=
  match term.getAppFnArgs, term with
  | (``calledAt, #[_, _, _, numbers, values, process]), _ => return (numbers, values, process)
  | _, .app (.app _ numbers) values => return (numbers, values, term)
  | _, _ => throwError "this is no call: {term}"

end

end DemonstrandumTests.KernelCases
