module

public import Demonstrandum.Bridge.World.Simulates
public import Demonstrandum.Semantics.PackageStep

/-!
# The law of a package of code, from the laws of its bodies

A package of code answers an operation that it provides by the body of that operation, run at
the package's values, the state and the operation's arguments, and passes every other operation
on with the state as it was. Beside the state the interpreter keeps a table, with a value for each
handle of the kinds that the package holds; at a query of such a kind the body has the value held in
place of the handle. One function gives the package's step at an operation from a state and a
table, whatever the package holds (`packageTableStep`).

A theory's handler on states of its own simulates such a package, installed, through a projection
of states to the package's state and its table, where it passes the ends on as they are and each of
its operations, answered and then projected, is the package's step from the projected state and
table (`Simulates.ofInstalled`). So the law of a package of code is one equation for each body, at
any state, and the rest is the same for every package. The equation of a body is read off the
cases of the step: a query of a kind that is held (`packageTableStep_query`), a `receive` or a
`send` of one (`packageTableStep_maker`), any other operation with a body
(`packageTableStep_unheld`), and an operation with none (`packageTableStep_absent`).

For a package that holds no kind of oracle message the step is of the state alone and the table
stays empty (`packageStep`, `packageTableStep_none`). There the projection gives the package's
state, each operation is to be the step of the state, and the simulation is through that state with
an empty table (`Simulates.ofPackage`).

A run under a package starts from a state and an empty table, so the law speaks of it at a state of
the theory that projects to these.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v}

/-- **A theory simulates an installed package of code, whatever the package holds, where each of its
operations is the package's step from a state and a table**: the theory passes every end on, and
each operation answered by the theory and then projected is the step of the package from the
projected state and table. -/
theorem Simulates.ofInstalled {τ : Type} {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    {handler : QueryImpl.Stateful (signature I) (operations I) (PackageState I)}
    (installed : evalPackage I environment package naturals values = .ok handler)
    {theory : QueryImpl (signature I) (StateT τ (Process I))} {project : τ → PackageState I}
    (ends : ∀ which, theory (.inr which) =
      liftM (liftM ((signature I).query (.inr which)) : Process I (control.Range which)))
    (step : ∀ operation state,
      Prod.map id project <$> (theory (.inl operation)).run state =
        packageTableStep I environment package naturals values operation (project state)) :
    Simulates (underPackage I handler) theory project where
  step query state := by
    rcases query with operation | which
    · exact (step operation state).trans (evalPackage_tableStep installed operation _).symm
    · rw [ends]
      simp only [underPackage, StateT.run_monadLift, map_bind, map_pure]
      rfl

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
    Simulates (underPackage I handler) theory (fun state => (project state, [])) :=
  Simulates.ofInstalled installed ends fun operation state => by
    rw [packageTableStep_none none, ← step operation state]
    exact (Functor.map_map (f := Process I) (Prod.map id project)
      (fun result : El I.carrier operation.reply × Val I.carrier =>
        (result.1, (result.2, ([] : HeldTable I)))) _).symm

end

end Demonstrandum
