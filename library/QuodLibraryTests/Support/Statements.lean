module

public import Quod.Datum.Def

/-! The number of statements of a body, nested ones included: the measure of the size of code that
the tests of the units count.

A statement counts itself and the statements of the bodies that it holds: the arms of a branch,
the body of a loop, of a search and of a run. -/

namespace QuodLibraryTests

open Quod.Datum

@[expose] public section

mutual

/-- The statements of a statement: itself and those of the bodies that it holds. -/
def statementCount : Statement → Nat
  | .compute _ _ | .call _ _ _ _ | .op _ _ _ _ | .exit _ => 1
  | .branch _ _ _ arms => 1 + bodiesCount arms
  | .loop _ _ _ _ _ _ body => 1 + bodyCount body
  | .search _ _ _ _ _ _ body => 1 + bodyCount body
  | .run _ body _ _ _ _ => 1 + bodyCount body
termination_by structural statement => statement

/-- The statements of a body, nested ones included. -/
def bodyCount : Body → Nat
  | .mk statements _ => statementsCount statements
termination_by structural body => body

/-- The statements of a list of statements, nested ones included. -/
def statementsCount : List Statement → Nat
  | [] => 0
  | statement :: rest => statementCount statement + statementsCount rest
termination_by structural statements => statements

/-- The statements of a list of bodies, nested ones included. -/
def bodiesCount : List Body → Nat
  | [] => 0
  | body :: rest => bodyCount body + bodiesCount rest
termination_by structural bodies => bodies

end

end

end QuodLibraryTests
