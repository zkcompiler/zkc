module

public import Quod.Cli.Rules.Code

/-!
# What has no typed code

Typed code has truth values, naturals, bytes and the values of one unit, their tuples and sequences,
the functions of truth values and those of the unit, calls, loops, and in a decision checks.
`codeOutside` says of other code what in it is something else: a string that is written out is one,
and a branch is. Of the operations of the language `if`, `and`, `or` and `not` are branches, and the
functions `bool::and`, `bool::or` and `bool::not` are none. What has such code is not printed.
-/

namespace Quod.Cli.Rules

open Quod.Datum

public section

variable [algebra : Algebra]

/-- A name of the language, of a unit or of a text, to be read. -/
def shown (key : Key) : String :=
  key.name?.getD "a name that is no text"

mutual

/-- Why a size is not written with sums, products and powers of two. -/
def sizeOutside : Size → Option String
  | .mk terms => termsOutside terms
termination_by structural size => size

def termsOutside : List Term → Option String
  | [] => none
  | term :: rest => termOutside term <|> termsOutside rest
termination_by structural terms => terms

def termOutside : Term → Option String
  | .mk _ atoms exponent =>
    (atoms.findSome? fun
      | .select _ _ => some "a size that is read from a table"
      | .sum _ _ => some "a size that is a sum over places"
      | .parameter _ | .index _ => none) <|> sizeOutside exponent
termination_by structural term => term

end

mutual

/-- Why a type has no shape. -/
def typeOutside : Ty → Option String
  | .bool | .nat | .bytes => none
  | .primitive key =>
    if algebra.types.any (·.key = key) then none else some s!"the type `{shown key}`"
  | .bounded bound => sizeOutside bound
  | .sequence item length => typeOutside item <|> sizeOutside length
  | .tuple items => typesOutside items
  | .variant _ => some "a variant"
  | .handle kind _ _ => some s!"a handle of `{shown kind}`"
  | .parameter _ _ => some "a type that is a parameter"
termination_by structural type => type

def typesOutside : List Ty → Option String
  | [] => none
  | type :: rest => typeOutside type <|> typesOutside rest
termination_by structural types => types

end

/-- The operations on sequences that typed code has. -/
def sequenceFunctions : List Key :=
  [Core.sequenceGet.key, Core.sequenceAppend.key, Core.sequenceChunks.key]

/-- Why an expression has no typed code. -/
def expressionOutside : Expression → Option String
  | .function called statics _ =>
    statics.naturals.findSome? sizeOutside <|>
      if called = Core.dataEq.key then
        if statics.families.any hasSequence then some "an equality of sequences"
        else statics.families.findSome? typeOutside
      else if sequenceFunctions.contains called then statics.families.findSome? typeOutside
      else if truthFunctions.contains called || (Algebra.find? called).isSome then none
      else some s!"the function `{shown called}`"
  | .natural (.literal _) => none
  | .natural _ => some "a natural that is computed"
  | .boolean _ | .tuple _ | .project _ _ => none
  | .bytes _ => some "a string"
  | .inject _ _ => some "a case of a variant"
  | .sequence [] => some "a sequence of no item"
  | .sequence _ => none
  | .handleName _ | .namedHandle _ _ _ => some "a handle"

/-- Whether a statement is a check: a branch on a truth value whose first arm rejects. -/
def isCheck : Statement → Bool
  | .branch _ .boolean _ [.mk (.exit .reject :: _) _, .mk [.compute _ (.tuple [])] 0] => true
  | _ => false

/-- Why statements have no typed code. A check stands in a decision alone. -/
def statementsOutside (decides : Bool) : List Statement → Option String
  | [] => none
  | statement :: rest =>
    let outside : Option String := match statement with
      | .compute type value => expressionOutside value <|> typeOutside type
      | .call _ _ sizes _ => sizes.findSome? sizeOutside
      | .loop _ bound state _ _ item (.mk inner _) =>
        sizeOutside bound <|> typeOutside state <|> typeOutside item <|>
          statementsOutside decides inner
      | .op _ (.declared key) _ _ => some s!"the operation `{shown key}`"
      | .op _ (.ofKind kind _) _ _ => some s!"an operation of the kind `{shown kind}`"
      | .exit _ => some "an exit"
      | .search _ _ _ _ _ _ _ => some "a search"
      | .run _ _ _ _ _ _ => some "a package"
      | .branch _ _ _ _ =>
        if decides && isCheck statement then none
        else some "a branch, as `if`, `and`, `or` and `not` are"
    outside <|> statementsOutside decides rest

/-- Why code has no typed code, but for what it calls. -/
def codeOutside (decides : Bool) : Resolved → Option String
  | .mk code _ _ _ _ _ =>
    let .mk inner _ := code.body
    (if code.families.isEmpty then none else some "a parameter that is a type") <|>
      (if code.packages.isEmpty then none else some "a package") <|>
      statementsOutside decides inner <|>
      code.signature.parameters.findSome? typeOutside <|> typeOutside code.signature.result

end

end Quod.Cli.Rules
