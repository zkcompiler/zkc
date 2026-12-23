module

public import Quod.Datum.Def

/-!
# Code with binders

A body names a value by its distance from the use, so a statement added before a use renumbers
every use after it, and a statement about a body is a statement about numbers. Code with binders
(`Binders.Code`) is the same code with each value named by a variable of the host language: a
statement binds a variable for what follows it, and an arm or a round is written under the
variables that are in scope where it stands.

Code with binders is written once over any type of variables. At positions in a scope it gives
the body (`Binders.Code.body`): a variable is the count of the values in scope where it was
bound, its level, and a use of it is the distance from the use to that level. At values it is
run, which the laws of the meaning define; one theorem there relates the two readings.

The arms of a branch are lists: a branch on a natural holds a list of code, a branch on a
variant a list of functions of the payload. So the type is nested in `List`, and each reading is
a recursion over the code and over its lists of arms.

The round of a loop or of a search binds the carried value and then one variable for each
sequence that it reads (`Binders.Round`). In the body that is the order of the scope from the
latest back: the carried value, then the items from the last sequence to the first.

Code that a generator writes has one statement for each item of a list, each binding a variable.
It is a function into the same code (`Binders.Code.each`), so it adds no form to the readings.

Code that rejects is code of any type (`rejected`): the exit, and under it a branch on a value
of the empty type with no arm.
-/

namespace Quod.Datum

@[expose] public section

namespace Binders

/-- An expression over variables. -/
inductive Expression (V : Type) where
  | function (key : Key) (statics : StaticArgs) (arguments : List V)
  | natural (value : NatExpr)
  | boolean (value : Bool)
  | bytes (value : ByteArray)
  | tuple (items : List V)
  | project (source : V) (position : Nat)
  | inject (position : Nat) (payload : V)
  | sequence (items : List V)
  | handleName (handle : V)
  | namedHandle (kind : Key) (statics : StaticArgs) (name : V)

mutual

/-- Code over variables: each statement binds a variable for the code that follows it, and the
code ends in the variable that is its result. -/
inductive Code (V : Type) where
  | ret (value : V)
  | compute (type : Ty) (value : Expression V) (rest : V → Code V)
  | call (type : Ty) (slot : Nat) (static : List Size) (arguments : List V) (rest : V → Code V)
  | op (type : Ty) (key : OperationKey) (statics : StaticArgs) (arguments : List V)
      (rest : V → Code V)
  /-- An exit binds a value of the variant of no case. -/
  | exit (which : Exit) (rest : V → Code V)
  /-- A Boolean branch: the arm for false, then the arm for true. -/
  | branch (type : Ty) (subject : V) (no yes : Code V) (rest : V → Code V)
  /-- A branch on a natural: an arm for each of 0, 1, and so on, and the last arm for the
  rest. -/
  | natural (type : Ty) (subject : V) (arms : List (Code V)) (rest : V → Code V)
  /-- A branch on a variant: an arm for each case, of the payload. -/
  | cases (type : Ty) (subject : V) (arms : List (V → Code V)) (rest : V → Code V)
  | loop (type : Ty) (bound : Size) (state : Ty) (initial : V) (over : List V) (item : Ty)
      (round : V → Round V) (rest : V → Code V)
  | search (type : Ty) (bound : Size) (state : Ty) (initial : V) (over : List V) (result : Ty)
      (round : V → Round V) (rest : V → Code V)
  /-- Code under a package, in the scope of the statement. -/
  | under (type : Ty) (inner : Code V) (package : Nat) (static : List Size) (arguments : List V)
      (state : V) (rest : V → Code V)

/-- The round of a loop or of a search after its carried value: one variable for each sequence
that it reads, and then the round's code. -/
inductive Round (V : Type) where
  | item (next : V → Round V)
  | code (round : Code V)

end

/-- Code that binds a variable for each item of a list, by the statement formed from the item,
and then goes on at the variables bound, in the order of the items: what a generator writes,
one statement for each item. The statement of an item is given what follows it. -/
def Code.each {V α : Type} (statement : α → (V → Code V) → Code V) :
    List α → (List V → Code V) → Code V
  | [], rest => rest []
  | first :: others, rest =>
    statement first fun bound => Code.each statement others fun bounds => rest (bound :: bounds)

/-- The distance of a use to the value bound at a level, where `depth` values are in scope:
the position that the use names it by. -/
def distance (depth level : Nat) : Nat := depth - 1 - level

/-- The expression at positions, where `depth` values are in scope. -/
def Expression.positional (depth : Nat) : Expression Nat → Quod.Datum.Expression
  | .function key statics arguments => .function key statics (arguments.map (distance depth))
  | .natural value => .natural value
  | .boolean value => .boolean value
  | .bytes value => .bytes value
  | .tuple items => .tuple (items.map (distance depth))
  | .project source place => .project (distance depth source) place
  | .inject place payload => .inject place (distance depth payload)
  | .sequence items => .sequence (items.map (distance depth))
  | .handleName handle => .handleName (distance depth handle)
  | .namedHandle kind statics name => .namedHandle kind statics (distance depth name)

mutual

/-- The statements and the position of the result of code whose variables are levels, where
`depth` values are in scope: each statement binds the next level. -/
def Code.statements : Code Nat → Nat → List Statement × Nat
  | .ret value, depth => ([], distance depth value)
  | .compute type value rest, depth =>
    let after := (rest depth).statements (depth + 1)
    (.compute type (value.positional depth) :: after.1, after.2)
  | .call type slot static arguments rest, depth =>
    let after := (rest depth).statements (depth + 1)
    (.call type slot static (arguments.map (distance depth)) :: after.1, after.2)
  | .op type key statics arguments rest, depth =>
    let after := (rest depth).statements (depth + 1)
    (.op type key statics (arguments.map (distance depth)) :: after.1, after.2)
  | .exit which rest, depth =>
    let after := (rest depth).statements (depth + 1)
    (.exit which :: after.1, after.2)
  | .branch type subject no yes rest, depth =>
    let after := (rest depth).statements (depth + 1)
    let first := no.statements depth
    let second := yes.statements depth
    (.branch type .boolean (distance depth subject)
      [.mk first.1 first.2, .mk second.1 second.2] :: after.1, after.2)
  | .natural type subject arms rest, depth =>
    let after := (rest depth).statements (depth + 1)
    (.branch type .natural (distance depth subject) (Code.armBodies arms depth) :: after.1,
      after.2)
  | .cases type subject arms rest, depth =>
    let after := (rest depth).statements (depth + 1)
    (.branch type .variant (distance depth subject) (Code.caseBodies arms depth) :: after.1,
      after.2)
  | .loop type bound state initial over item round rest, depth =>
    let after := (rest depth).statements (depth + 1)
    let inner := (round (depth + over.length)).statements depth
    (.loop type bound state (distance depth initial) (over.map (distance depth)) item
      (.mk inner.1 inner.2) :: after.1, after.2)
  | .search type bound state initial over result round rest, depth =>
    let after := (rest depth).statements (depth + 1)
    let inner := (round (depth + over.length)).statements depth
    (.search type bound state (distance depth initial) (over.map (distance depth)) result
      (.mk inner.1 inner.2) :: after.1, after.2)
  | .under type inner package static arguments state rest, depth =>
    let after := (rest depth).statements (depth + 1)
    let body := inner.statements depth
    (.run type (.mk body.1 body.2) package static (arguments.map (distance depth))
      (distance depth state) :: after.1, after.2)
termination_by structural code => code

/-- The bodies of the arms of a branch on a natural, in the scope of the branch. -/
def Code.armBodies : List (Code Nat) → Nat → List Body
  | [], _ => []
  | arm :: arms, depth =>
    let first := arm.statements depth
    .mk first.1 first.2 :: Code.armBodies arms depth
termination_by structural arms => arms

/-- The bodies of the arms of a branch on a variant: each binds the payload. -/
def Code.caseBodies : List (Nat → Code Nat) → Nat → List Body
  | [], _ => []
  | arm :: arms, depth =>
    let first := (arm depth).statements (depth + 1)
    .mk first.1 first.2 :: Code.caseBodies arms depth
termination_by structural arms => arms

/-- The statements of a round: each item at the next level, and then the round's code after
the carried value, which the loop binds at the level after the items. -/
def Round.statements : Round Nat → Nat → List Statement × Nat
  | .item next, depth => (next depth).statements (depth + 1)
  | .code round, depth => round.statements (depth + 1)
termination_by structural round => round

end

/-- The body of code whose variables are levels, where `depth` values are in scope. -/
def Code.body (code : Code Nat) (depth : Nat) : Body :=
  .mk (code.statements depth).1 (code.statements depth).2

end Binders

/-- Code that rejects, of any type: the exit, and the value of no case read at no arm. -/
def rejected (type : Ty) {V : Type} : Binders.Code V :=
  .exit .reject fun never => .cases type never [] .ret

end

end Quod.Datum
