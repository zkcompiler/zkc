module

public import Demonstrandum.Bridge.World.Simulates
public import Demonstrandum.Semantics.Spec.Eval
import Demonstrandum.Semantics.Signature

/-!
# The law of a package of code, from the laws of its bodies

A package of code answers an operation that it declares by the body of that operation, run at
the package's values, the state and the operation's arguments, and passes every other operation
on with the state as it was (`evalPackage`). This module names that step (`packageStep`) and
gives its two readings: at an operation with no body it is the operation performed
(`packageStep_absent`), and at an operation with a body it is the body's run, whose value must
be the next state and a reply that reads at the operation's reply type (`packageStep_body`).

A theory's handler on states of its own simulates an installed package through a projection of
states where it passes the ends on as they are and each of its operations, answered and then
projected, is the package's step from the projected state (`Simulates.ofPackage`). So the law of
a package of code is one equation for each body, at any state, and the rest is the same for
every package. An installed package's vocabulary is held by the interpretation's
(`evalPackage_holds`), and a package is installed where its vocabulary is held and its naturals
and values are counted (`evalPackage_installed`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v)

/-- The step of a package of code at an operation, from a state: the operation performed and
the state kept where the package has no body for it; otherwise the body run at the package's
values, the state and the arguments, giving the next state and a reply that reads at the
operation's reply type, and a fault where the body gives anything else. -/
def packageStep (environment : Environment I) (package : Package) (naturals : List Nat)
    (values : List (Val I.carrier)) (operation : Operation I) (state : Val I.carrier) :
    Process I (El I.carrier operation.reply × Val I.carrier) :=
  match package.body? operation.declaration.key with
  | none => (·, state) <$> perform operation
  | some body =>
    evalBody I { environment with
        families := environment.families ++ operation.statics.families }
      (naturals ++ operation.naturals) body []
      (values ++ state :: encodeAll I.carrier _ operation.arguments).reverse >>= fun
      | .tuple [next, reply] =>
        (·, next) <$> orEnd (inScope (decode I.carrier operation.reply reply))
      | _ => exit .fault

end

public section

variable {v : Vocabulary} {I : Interpretation v}

/-- At an operation that the package has no body for, the step is the operation performed. -/
theorem packageStep_absent {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)} {operation : Operation I}
    (absent : package.body? operation.declaration.key = none) (state : Val I.carrier) :
    packageStep I environment package naturals values operation state =
      (·, state) <$> perform operation := by
  simp only [packageStep, absent]

/-- At an operation that the package has a body for, the step is the body's run. -/
theorem packageStep_body {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)} {operation : Operation I} {body : Body}
    (found : package.body? operation.declaration.key = some body) (state : Val I.carrier) :
    packageStep I environment package naturals values operation state =
      evalBody I { environment with
          families := environment.families ++ operation.statics.families }
        (naturals ++ operation.naturals) body []
        (values ++ state :: encodeAll I.carrier _ operation.arguments).reverse >>= fun
        | .tuple [next, reply] =>
          (·, next) <$> orEnd (inScope (decode I.carrier operation.reply reply))
        | _ => exit .fault := by
  simp only [packageStep, found]

/-- The interpretation's vocabulary holds the vocabulary of a package that is installed. -/
theorem evalPackage_holds {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)}
    (installed : evalPackage I environment package naturals values = .ok handler) :
    v.holds package.vocabulary = true := by
  unfold evalPackage at installed
  split at installed
  · rename_i held
    simp only [Bool.and_eq_true] at held
    exact held.1.1
  · cases installed

/-- A package is installed where the interpretation's vocabulary holds its vocabulary and the
naturals and the values are as many as it declares. -/
theorem evalPackage_installed (environment : Environment I) {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    (held : v.holds package.vocabulary = true) (counted : naturals.length = package.naturals)
    (valued : values.length = package.parameters.length) :
    ∃ handler, evalPackage I environment package naturals values = .ok handler := by
  unfold evalPackage
  simp only [held, counted, valued, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- **A theory simulates an installed package of code where each of its operations is the
package's step**: the theory passes every end on, and each operation answered by the theory and
then projected is the step of the package from the projected state. -/
theorem Simulates.ofPackage {τ : Type} {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    {handler : QueryImpl.Stateful (signature I) (operations I) (Val I.carrier)}
    (installed : evalPackage I environment package naturals values = .ok handler)
    {theory : QueryImpl (signature I) (StateT τ (Process I))} {project : τ → Val I.carrier}
    (ends : ∀ which, theory (.inr which) =
      liftM (liftM ((signature I).query (.inr which)) : Process I (control.Range which)))
    (step : ∀ operation state,
      Prod.map id project <$> (theory (.inl operation)).run state =
        packageStep I environment package naturals values operation (project state)) :
    Simulates (underPackage I handler) theory project where
  step query state := by
    rcases query with operation | which
    · unfold evalPackage at installed
      split at installed
      · cases installed
        exact step operation state
      · cases installed
    · rw [ends]
      simp only [underPackage, StateT.run_monadLift, map_bind, map_pure]
      rfl

end

end Demonstrandum
