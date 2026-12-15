module

public import Quod.Datum.Check.Code

/-!
# The check that code cannot stop

A run of code ends with a stop at three places, all read off the code (the meaning of code,
`Demonstrandum.Ending`): an exit `stop` that the code writes, a guarded function outside its
domain, and a natural with no strict value (a subtraction below zero, a division by zero). An
operation that the world answers, a loop and a search end with a value or a fault, never with a
stop. So code in which none of the three is written, nor in the code that it calls or runs
under, never stops; with the law of checked code (it never ends with a fault, where its
operations are answered), every run of a checked verifier that passes this check ends with a
verdict.

The check (`Resolved.stopFree`) admits no partial operation at all: a verifier that needs one
computes a total test of the domain instead and rejects outside it. A guard written as code
(compare, branch, reject, then the operation in its domain) is not yet recognized: a guarded
function in the arm of such a branch is refused as any other.
-/

namespace Quod.Datum

@[expose] public section

/-- A natural expression that has a strict value wherever its positions are in scope: no
subtraction and no division. -/
def NatExpr.total : NatExpr → Bool
  | .literal _ | .parameter _ | .index _ => true
  | .add left right | .mul left right | .pow left right => left.total && right.total
  | .bitLength value => value.total
  | .sub _ _ | .div _ _ => false

/-- An expression that cannot stop, where `guarded` says which functions have a domain: no
guarded function and no natural that may have no strict value. -/
def Expression.stopFree (guarded : Key → Bool) : Expression → Bool
  | .function key _ _ => !guarded key
  | .natural value => value.total
  | _ => true

mutual

/-- A statement that cannot stop: no exit `stop`, and no expression, arm or body that can. A
call, an operation and the run of a package stop only where the code that they reach does,
which the check of code in hand reads separately. -/
def Statement.stopFree (guarded : Key → Bool) : Statement → Bool
  | .compute _ value => value.stopFree guarded
  | .call .. | .op .. => true
  | .exit .stop => false
  | .exit .reject => true
  | .branch _ _ _ arms => Body.stopFreeAll guarded arms
  | .loop _ _ _ _ _ _ body => body.stopFree guarded
  | .search _ _ _ _ _ _ body => body.stopFree guarded
  | .run _ body _ _ _ _ => body.stopFree guarded

/-- A body that cannot stop. -/
def Body.stopFree (guarded : Key → Bool) : Body → Bool
  | .mk statements _ => Statement.stopFreeAll guarded statements

/-- Statements that cannot stop. -/
def Statement.stopFreeAll (guarded : Key → Bool) : List Statement → Bool
  | [] => true
  | statement :: rest => statement.stopFree guarded && Statement.stopFreeAll guarded rest

/-- Bodies that cannot stop. -/
def Body.stopFreeAll (guarded : Key → Bool) : List Body → Bool
  | [] => true
  | body :: rest => body.stopFree guarded && Body.stopFreeAll guarded rest

end

/-- The functions of a vocabulary that have a domain: those declared guarded, and every key
that the vocabulary does not declare. -/
def Vocabulary.guarded (vocabulary : Vocabulary) (key : Key) : Bool :=
  ((vocabulary.functionInScope? key).map (·.guarded)).getD true

mutual

/-- **Code in hand that cannot stop**: its body, the bodies of its packages' operations, and
the code of everything that fills its slots and packages, each read with the functions of its
own vocabulary. -/
def Resolved.stopFree : Resolved → Bool
  | .mk code _ _ _ slots packages =>
    code.body.stopFree code.vocabulary.guarded && stopFreeSlots slots &&
      stopFreePackages packages

/-- A package in hand that cannot stop. -/
def ResolvedPackage.stopFree : ResolvedPackage → Bool
  | .mk code _ _ _ slots packages =>
    Body.stopFreeAll code.vocabulary.guarded (code.operations.map (·.2)) &&
      stopFreeSlots slots && stopFreePackages packages

/-- Fillers of slots that cannot stop. -/
def stopFreeSlots : List (Resolved × List Size) → Bool
  | [] => true
  | (filler, _) :: rest => filler.stopFree && stopFreeSlots rest

/-- Fillers of packages that cannot stop. -/
def stopFreePackages : List (ResolvedPackage × List Size) → Bool
  | [] => true
  | (filler, _) :: rest => filler.stopFree && stopFreePackages rest

end

end

end Quod.Datum
