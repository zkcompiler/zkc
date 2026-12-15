module

public import Demonstrandum.Semantics.Spec.Run

/-!
A walk of two processes side by side, for the tests that two processes are one: along every
path of candidate replies to a depth, the two stand at one operation (its declaration, its
naturals, its types and its arguments), end with one exit, or give one value. A process is a
tree with a function at each node, so an equation of two processes at a reply that is not known
is not one that a computation decides; the walk decides it at the replies that it is given.
A test by a walk holds a control: two processes that the walk tells apart.
-/

namespace DemonstrandumTests.Walk

open Demonstrandum Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- Whether two universal values are one, to a depth of nesting, given when two values of a
primitive type are. Values nested deeper are told apart. -/
def sameValue (primitive : (key : Key) → I.carrier key → I.carrier key → Bool) :
    Nat → Val I.carrier → Val I.carrier → Bool
  | _, .bool first, .bool second => first == second
  | _, .nat first, .nat second => first == second
  | _, .bytes first, .bytes second => first == second
  | _, .primitive key first, .primitive other second =>
    if same : other = key then primitive key first (same ▸ second) else false
  | _, .handle kind naturals types name, .handle otherKind otherNaturals otherTypes otherName =>
    kind == otherKind && naturals == otherNaturals && decide (types = otherTypes) &&
      name == otherName
  | depth + 1, .sequence first, .sequence second =>
    first.size == second.size &&
      (first.toList.zip second.toList).all fun (one, other) => sameValue primitive depth one other
  | depth + 1, .tuple first, .tuple second =>
    first.length == second.length &&
      (first.zip second).all fun (one, other) => sameValue primitive depth one other
  | depth + 1, .inject position first, .inject other second =>
    position == other && sameValue primitive depth first second
  | _, _, _ => false

/-- The depth of nesting to which the walk compares two values. -/
abbrev nesting : Nat := 32

/-- Where a process stands: at a value, at an exit or at an operation. -/
inductive Stands (I : Interpretation vocabulary) (α : Type) where
  | done (result : α)
  | ends (which : Ending)
  | asks (operation : Operation I) (next : El I.carrier operation.reply → Process I α)

/-- Where a process stands. -/
def stands {α : Type} : Process I α → Stands I α :=
  OracleComp.construct (C := fun _ => Stands I α) .done
    (fun asked next _ =>
      match asked with
      | .inl operation => .asks operation next
      | .inr which => .ends which)

/-- Whether two operations are one: the declaration, the naturals, the types and the
arguments. -/
def sameOperation (primitive : (key : Key) → I.carrier key → I.carrier key → Bool)
    (first second : Operation I) : Bool :=
  let one := encodeAll I.carrier _ first.arguments
  let other := encodeAll I.carrier _ second.arguments
  decide (first.declaration = second.declaration) && first.naturals == second.naturals &&
    decide (first.types = second.types) && one.length == other.length &&
    (one.zip other).all fun (given, same) => sameValue primitive nesting given same

/-- The name of an exit. -/
def exitName : Ending → String
  | .reject => "reject"
  | .stop => "stop"
  | .fault => "fault"

/-- One step of a walk of two processes: where both stand at one operation, the walk goes on
by `further` at each candidate reply that reads at the reply type. -/
def agreeBy (primitive : (key : Key) → I.carrier key → I.carrier key → Bool)
    (replies : List (Val I.carrier))
    (further : String → Process I (Val I.carrier) → Process I (Val I.carrier) → Except String Nat)
    (path : String) (first second : Process I (Val I.carrier)) : Except String Nat :=
  match stands first, stands second with
  | .done one, .done other =>
    if sameValue primitive nesting one other then pure 1 else throw s!"{path}: two values"
  | .ends one, .ends other =>
    if one == other then pure 1 else throw s!"{path}: {exitName one} against {exitName other}"
  | .asks one next, .asks other after =>
    if !sameOperation primitive one other then throw s!"{path}: two operations"
    else
      (replies.zipIdx).foldlM (init := 0) fun total (candidate, index) =>
        match decode I.carrier one.reply candidate, decode I.carrier other.reply candidate with
        | some reply, some same =>
          (total + ·) <$> further s!"{path} {index}" (next reply) (after same)
        | none, none => pure total
        | _, _ => throw s!"{path}: replies of two types"
  | one, other =>
    let name : Stands I (Val I.carrier) → String := fun
      | .done _ => "a value"
      | .ends which => exitName which
      | .asks .. => "an operation"
    throw s!"{path}: {name one} against {name other}"

/-- Walks two processes along every path of the candidate replies, to a depth: the number of
ends at which the two were compared, or the path of the first difference. Two processes that
stand at one operation at the depth are not compared further. -/
def agree (primitive : (key : Key) → I.carrier key → I.carrier key → Bool)
    (replies : List (Val I.carrier)) :
    Nat → String → Process I (Val I.carrier) → Process I (Val I.carrier) → Except String Nat
  | 0 => agreeBy primitive [] (fun _ _ _ => pure 0)
  | depth + 1 => agreeBy primitive replies (agree primitive replies depth)

/-- Whether a walk compared at least one end and found no difference. -/
def agreed : Except String Nat → Bool
  | .ok count => 0 < count
  | .error _ => false

/-- Every list of a length over the candidates. -/
def listsOf {α : Type} (candidates : List α) : Nat → List (List α)
  | 0 => [[]]
  | count + 1 => (listsOf candidates count).flatMap fun rest => candidates.map (· :: rest)

/-- Every sublist, in order. -/
def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | first :: rest => (sublists rest).flatMap fun kept => [kept, first :: kept]

end

end DemonstrandumTests.Walk
