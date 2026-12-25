module

public import Quod.Frontend.File
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of the units that a text uses

The vocabulary of a text is what its units declare, in one order. An operator is applied as the
function that it stands for is. Then each rule on units has a text or a unit that breaks it.
-/

namespace QuodTests.Frontend.Units

open Quod.Datum Quod.Frontend

@[expose] public section

def field : Ty := .primitive key% "field"
def group : Ty := .primitive key% "group"

def function (key : Key) (parameters : List Ty) (result : Ty) : FunctionDecl :=
  ⟨key, ⟨0, []⟩, parameters, result, false, false⟩

def fields : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [function key% "field.add" [field, field] field,
    function key% "field.mul" [field, field] field]
  operations := []
  kinds := []

def scale : FunctionDecl := function key% "group.scale" [field, group] group
def order : OperationDecl := ⟨.declared key% "group.hash", ⟨0, []⟩, [group], field⟩

/-- A field with its sum and its product. -/
def arithmetic : TextUnit where
  declarations := ⟨⟨key% "arithmetic", 1⟩, fields, fields⟩
  operators := [(.plus, key% "field.add"), (.times, key% "field.mul")]

/-- A group over the field, whose declarations hold the field too. -/
def groups : TextUnit where
  declarations := ⟨⟨key% "group", 2⟩,
    ⟨[⟨key% "field", true⟩, ⟨key% "group", false⟩], [scale], [order], []⟩,
    ⟨[⟨key% "group", false⟩], [scale], [order], []⟩⟩
  operators := [(.times, key% "group.scale")]

/-- A unit of this name with one function, which stands for these operators. -/
def single (name : Key) (declaration : FunctionDecl) (operators : List (Operator × Key)) :
    TextUnit where
  declarations := ⟨⟨name, 1⟩, { fields with functions := [declaration] },
    { fields with functions := [declaration] }⟩
  operators := operators

def units : List TextUnit := [arithmetic, groups,
  -- A product of the field with another result, under the same name.
  single key% "other" (function key% "field.mul" [field, field] .bool) [],
  -- Another function for the product of two values of the field.
  single key% "second" (function key% "field.div" [field, field] field)
    [(.times, key% "field.div")],
  -- The same function for the product as the arithmetic.
  single key% "again" (function key% "field.mul" [field, field] field)
    [(.times, key% "field.mul")],
  single key% "unary" (function key% "field.neg" [field] field) [(.minus, key% "field.neg")],
  single key% "equality" (function key% "field.eq" [field, field] .bool)
    [(.equal, key% "field.eq")],
  -- An operator for a function that the unit does not own.
  { groups with
    declarations := { groups.declarations with name := ⟨key% "borrowed", 1⟩ }
    operators := [(.plus, key% "field.add")] },
  -- A function on a type that no unit in use declares.
  ⟨⟨⟨key% "open", 1⟩, ⟨[], [scale], [], []⟩, ⟨[], [scale], [], []⟩⟩, []⟩]

end

/-! ## The vocabulary of a text -/

/-- The vocabulary that a text is read at, the lines with `use` in one order and in the other. -/
def whole : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "group", false⟩]
  functions := fields.functions ++ [scale]
  operations := [order]
  kinds := []

example : valueOf (·.vocabulary) (elaborateWith units (characters% "module m
use arithmetic 1
use group 2
")) = some whole := by kernel_rfl

example : valueOf (·.vocabulary) (elaborateWith units (characters% "module m
use group 2
use arithmetic 1
")) = some whole := by kernel_rfl

example : valueOf (fun made => (made.uses, made.vocabulary))
    (elaborateWith units (characters% "module m
use arithmetic 1
use again 1
")) = some ([⟨key% "arithmetic", 1⟩, ⟨key% "again", 1⟩], fields) := by kernel_rfl

example : valueOf (fun made => (made.uses, made.vocabulary)) (elaborateWith units
    (characters% "module m
")) = some ([], ⟨[], [], [], []⟩) := by kernel_rfl

/-- `checked_of_elaborateWith` read at one text: a relation in hand that the text gives passes the
check that the store asks. -/
theorem checked_in_hand {text : List Nat} {made : Module} {relation : Relation} {code : Resolved}
    (accepted : elaborateWith units text = .ok made) (found : relation ∈ made.relations)
    (linked : relation.definition.linked = some code) : code.checked made.vocabulary = true :=
  (((checked_of_elaborateWith accepted).2.2 relation found).linked code linked).checked

/-! ## Operators -/

/-- The bodies of a text that uses the field and the group. -/
def bodies (text : List Nat) : Option (List (Option Body)) :=
  valueOf (·.definitions.map fun made => made.code.map (·.body))
    (elaborateWith units ((characters% "module m
use arithmetic 1
use group 2
") ++ text))

/-- The product of two values, the sum with the first, and the multiple of an element by it. -/
def scaled : Body := .mk [
  .compute field (.function key% "field.mul" ⟨[], []⟩ [2, 1]),
  .compute field (.function key% "field.add" ⟨[], []⟩ [0, 3]),
  .compute group (.function key% "group.scale" ⟨[], []⟩ [0, 2])] 0

-- The types of the operands say which function an operator stands for.
example : bodies (characters% "def f(x: field, y: field, g: group) -> group: (x * y + x) * g") =
    some [some scaled] := by kernel_rfl

example : bodies (characters% "def f(x: field, y: field, g: group) -> group:
    return group::scale(field::add(field::mul(x, y), x), g)") =
    some [some scaled] := by kernel_rfl

/-- Whether a module with these lines is refused where the mark stands. -/
def refused (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refusedIn (elaborateWith units) stage rule marked

example : refused .type .operator (characters% "use group 2
def f(x: field, g: group) -> group: g ¶* x") := by kernel_rfl

-- A unit that another one depends on gives its operators where the text uses it itself.
example : refused .type .operator (characters% "use group 2
def f(x: field, y: field) -> field: x ¶* y") := by kernel_rfl

example : refused .type .operator (characters% "use arithmetic 1
def f(x: field, y: field) -> field: x ¶^ y") := by kernel_rfl

/-! ## Lines with `use` -/

example : refused .name (.unknown .unit) (characters% "use ¶fields 1") := by kernel_rfl

example : refused .name (.otherVersion 2) (characters% "use ¶group 1") := by kernel_rfl

example : refused .tree .twice (characters% "use arithmetic 1
use ¶arithmetic 1") := by kernel_rfl

example : refused .tree .version (characters% "use arithmetic¶
") := by kernel_rfl

example : refused .tree .version (characters% "use arithmetic ¶one") := by kernel_rfl

example : refused .tree (.expected .newline) (characters% "use arithmetic 1 ¶2") := by kernel_rfl

-- The units stand before the declarations.
example : refused .tree .declaration (characters% "type T = bool
¶use arithmetic 1") := by kernel_rfl

-- A text that is read at a vocabulary that is given names no unit of its own.
example : refusedIn (elaborate fields) .name (.unknown .unit)
    (characters% "use ¶arithmetic 1") := by kernel_rfl

-- `use`, `relation` and `of` have their meaning where a line or a head begins, and are names
-- elsewhere.
example : valueOf (·.definitions.length) (elaborateWith [] (characters% "module use
def relation(use: bool, of: bool) -> bool: use and of")) = some 1 := by kernel_rfl

/-! ## Units beside each other -/

example : refused .name (.twoDeclarations key% "field.mul") (characters% "use arithmetic 1
use ¶other 1") := by kernel_rfl

example : refused .name (.twoMeanings key% "field.div") (characters% "use arithmetic 1
use ¶second 1") := by kernel_rfl

example : refused .name (.operatorOf key% "field.neg") (characters% "use ¶unary 1") := by
  kernel_rfl

example : refused .name (.operatorOf key% "field.eq") (characters% "use ¶equality 1") := by
  kernel_rfl

example : refused .name (.operatorOf key% "field.add") (characters% "use arithmetic 1
use ¶borrowed 1") := by kernel_rfl

example : refused .code (.check (.scope "function")) (characters% "use ¶open 1") := by kernel_rfl

end QuodTests.Frontend.Units
