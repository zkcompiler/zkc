module

public import Demonstrandum.Security.Spec.World
public import Quod.Datum.Scheme

/-!
# The statement of a goal

One function gives the proposition that a goal claims of a scheme. It takes the code in hand.
The meanings in the proposition are the interpreter's on that code, and a cost is the code's;
so a statement cannot be about a verifier other than the one it is given. What is chosen
beside the code, the world and the bound, is an argument that the claim names.

A bound has a form. Its error is a function of the adversary's budget and of the advantages
against the problems that the claim is reduced to; a claim with no assumption has none of
them. Each advantage is that of the solver which the goal's reduction, code in hand, builds
from the adversary: the claim names the problem, and the reduction is not a Lean function, so
it cannot choose a solution that no algorithm finds.

A claim is a declaration, in a module of a scheme that holds its statements and no proof: the
interpretation, the world, the bound, and the proposition as this function at them and at the
code that the loader declared for the scheme's digests. The gate checks that the declaration
is this function at that code and compares the type of the goal's theorem with it; a reader of
a release reads that module, this function and the games it names, and nothing of a proof.

SKELETON: the types are real. HOLE(security.goal): the games and the body of `GoalStatement`.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- A problem that a claim is reduced to: an instance is drawn, and a solution wins or not. A
decisional problem is one whose instance hides a bit. -/
structure Problem where
  Instance : Type
  Solution : Type
  generate : ProbComp Instance
  wins : Instance → Solution → Bool

/-- The advantage of a solver of a problem. -/
noncomputable def Problem.advantage (problem : Problem)
    (solver : problem.Instance → ProbComp problem.Solution) : ENNReal :=
  Pr{let drawn ← problem.generate; let solution ← solver drawn}[problem.wins drawn solution = true]

/-- The bound of a claim. -/
structure Bound where
  /-- The problems that the claim is reduced to, in the order of the goal's reductions. -/
  problems : List Problem
  /-- How often a reduction may run the adversary again. -/
  reruns : Nat
  /-- The error at the adversary's budget and at the advantages of the reductions' solvers,
  in the same order. With no problem it is the statistical error. -/
  error : Budget → List ENNReal → ENNReal

set_option warn.sorry false in
/-- The proposition that `goal` claims of `scheme`, in the world `world`, with the bound
`bound`: for every adversary within a budget, the probability that it wins the game of the
goal's property is at most the bound's error at that budget and at the advantages of the
solvers that the goal's reductions build from it.

HOLE(security.goal): the games and the body. -/
@[no_expose] def GoalStatement (I : Interpretation) {handled : Operation I → Prop} (world : World I handled)
    (scheme : Scheme Resolved) (goal : Goal Resolved) (bound : Bound) : Prop :=
  sorry

end

end Demonstrandum
