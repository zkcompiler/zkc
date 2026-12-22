module

public import Demonstrandum.Bridge.World.Simulates
public import Demonstrandum.Semantics.PackageStep

/-!
# The law of a package of code, from the laws of its bodies

A package of code answers an operation that it provides by the body of that operation, run at
the package's values, the state and the operation's arguments, and passes every other operation
on with the state as it was. For a package that holds no kind of oracle message that is the whole of
its step, and the table that the interpreter keeps beside the state stays empty
(`packageStep`, `evalPackage_none`).

A theory's handler on states of its own simulates such a package, installed, through a projection
of states where it passes the ends on as they are and each of its operations, answered and then
projected, is the package's step from the projected state (`Simulates.ofPackage`). So the law of
a package of code is one equation for each body, at any state, and the rest is the same for
every package. The projection gives the package's state, and the simulation is through that state
with an empty table, which is what a run under the package starts from.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v}

/-- **A theory simulates an installed package of code that holds nothing where each of its
operations is the package's step**: the theory passes every end on, and each operation answered by
the theory and then projected is the step of the package from the projected state. The package's
table is empty all along. -/
theorem Simulates.ofPackage {τ : Type} {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    {handler : QueryImpl.Stateful (signature I) (operations I) (PackageState I)}
    (installed : evalPackage I environment package naturals values = .ok handler)
    (none : package.holds = [])
    {theory : QueryImpl (signature I) (StateT τ (Process I))} {project : τ → Val I.carrier}
    (ends : ∀ which, theory (.inr which) =
      liftM (liftM ((signature I).query (.inr which)) : Process I (control.Range which)))
    (step : ∀ operation state,
      Prod.map id project <$> (theory (.inl operation)).run state =
        packageStep I environment package naturals values operation (project state)) :
    Simulates (underPackage I handler) theory (fun state => (project state, [])) where
  step query state := by
    rcases query with operation | which
    · refine Eq.trans ?_ (evalPackage_none installed none operation (project state, [])).symm
      refine Eq.trans ?_ (congrArg (fun answered : Process I (El I.carrier operation.reply ×
        Val I.carrier) => (fun result => (result.1, (result.2, ([] : HeldTable I)))) <$> answered)
        (step operation state))
      exact (Functor.map_map (f := Process I) (Prod.map id project)
        (fun result : El I.carrier operation.reply × Val I.carrier =>
          (result.1, (result.2, ([] : HeldTable I)))) _).symm
    · rw [ends]
      simp only [underPackage, StateT.run_monadLift, map_bind, map_pure]
      rfl

end

end Demonstrandum
