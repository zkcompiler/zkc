module

public import Quod.Frontend.File
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of the units that a text uses

The vocabulary of a text has what its units declare, in one order. An operator is applied as the
function that it stands for is, and the record of a unit says which one it is. Then each rule on
units has a text or a unit that breaks it.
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
def arithmetic : UnitData := ⟨⟨key% "arithmetic", 1⟩, fields, fields⟩

/-- A group over the field, whose declarations hold the field too. -/
def groups : UnitData := ⟨⟨key% "group", 2⟩,
  ⟨[⟨key% "field", true⟩, ⟨key% "group", false⟩], [scale], [order], []⟩,
  ⟨[⟨key% "group", false⟩], [scale], [order], []⟩⟩

/-- A unit of this name with one function. -/
def single (name : Key) (declaration : FunctionDecl) : UnitData :=
  ⟨⟨name, 1⟩, { fields with functions := [declaration] },
    { fields with functions := [declaration] }⟩

/-- The record of a unit with these operators. -/
def record (unit : UnitData) (operators : List (UnitOperator × Key)) : UnitRecord where
  name := unit.name
  part := .protocol
  opens := []
  settings := []
  operators := operators
  classes := []
  declares := fun _ _ _ => some unit
  meaning := 0

/-- The units of these tests, each with the operators that its record says. -/
def entries : List (UnitData × List (UnitOperator × Key)) := [
  (arithmetic, [(.plus, key% "field.add"), (.times, key% "field.mul")]),
  (groups, [(.times, key% "group.scale")]),
  -- A product of the field with another result, under the same name.
  (single key% "other" (function key% "field.mul" [field, field] .bool), []),
  -- Another function for the product of two values of the field.
  (single key% "second" (function key% "field.div" [field, field] field),
    [(.times, key% "field.div")]),
  -- The same function for the product as the arithmetic.
  (single key% "again" (function key% "field.mul" [field, field] field),
    [(.times, key% "field.mul")]),
  (single key% "unary" (function key% "field.neg" [field] field), [(.minus, key% "field.neg")]),
  -- An operator for a function that another unit declares and this one does not.
  ({ groups with name := ⟨key% "borrowed", 1⟩ }, [(.plus, key% "field.add")]),
  -- An operator for a function that the unit declares and does not own.
  (⟨⟨key% "lent", 1⟩, fields, { fields with functions := [] }⟩, [(.plus, key% "field.add")]),
  -- An operator for a function with a static argument.
  (single key% "powers" ⟨key% "field.pow", ⟨1, []⟩, [field, field], field, false, false⟩,
    [(.power, key% "field.pow")]),
  -- An operator for a function that may decline.
  (single key% "guarded" ⟨key% "field.less", ⟨0, []⟩, [field, field], field, true, false⟩,
    [(.minus, key% "field.less")]),
  -- One operator for two functions on the same types.
  ({ arithmetic with name := ⟨key% "torn", 1⟩ },
    [(.times, key% "field.mul"), (.times, key% "field.add")]),
  -- A function on a type that no unit in use declares.
  (⟨⟨key% "open", 1⟩, ⟨[], [scale], [], []⟩, ⟨[], [scale], [], []⟩⟩, [])]

/-- What the units declare. -/
def units : List UnitData := entries.map (·.1)

/-- The records of the units. -/
def records : List UnitRecord := entries.map fun (unit, operators) => record unit operators

/-- The reading of a text beside the units and their records. -/
def reading (text : List Nat) : Except Refusal Module := elaborateWith units text records

end

/-! ## The vocabulary of a text -/

/-- The vocabulary that a text is read at, the lines with `use` in one order and in the other. -/
@[expose] public def whole : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "group", false⟩]
  functions := fields.functions ++ [scale]
  operations := [order]
  kinds := []

example : valueOf (·.vocabulary) (reading (characters% "module m
use arithmetic 1
use group 2
")) = some whole := by kernel_rfl

example : valueOf (·.vocabulary) (reading (characters% "module m
use group 2
use arithmetic 1
")) = some whole := by kernel_rfl

example : valueOf (fun made => (made.uses, made.vocabulary))
    (reading (characters% "module m
use arithmetic 1
use again 1
")) = some ([⟨key% "arithmetic", 1⟩, ⟨key% "again", 1⟩], fields) := by kernel_rfl

example : valueOf (fun made => (made.uses, made.vocabulary)) (reading (characters% "module m
")) = some ([], ⟨[], [], [], []⟩) := by kernel_rfl

/-! ## The vocabulary of a declaration -/

/-- What each definition of a text declares. -/
def declared (text : List Nat) : Option (List (Option Vocabulary)) :=
  valueOf (·.definitions.map fun made => made.code.map (·.vocabulary)) (reading text)

/-- The product of the field, with the field. -/
def product : Vocabulary :=
  { fields with functions := [function key% "field.mul" [field, field] field] }

-- A definition declares what it mentions, and what one of these declarations mentions: the last one
-- mentions the operation, and the operation the group and the field. What a definition calls has
-- its own declarations.
example : declared (characters% "module m
use arithmetic 1
use group 2
def square(x: field) -> field: x * x
def fourth(x: field) -> field: square(square(x))
def same(x: bool) -> bool: x
def challenge(n: nat, g: group) -> bool:
    c <- ask group::hash(g)
    return n == 0") = some [some product, some { product with functions := [] },
      some ⟨[], [], [], []⟩, some { whole with functions := [] }] := by kernel_rfl

-- Without the unit that it does not mention a definition is the same.
example : declared (characters% "module m
use arithmetic 1
def square(x: field) -> field: x * x") = some [some product] := by kernel_rfl

/-- A definition that multiplies, and a protocol that calls it and computes nothing. -/
abbrev squares : List Nat := characters% "module m
use arithmetic 1
use group 2
def check(x: field, y: field) -> bool: x * x == y
protocol Root roles(P, public V)(y: field @all, x: field @P):
    said <- send x to V
    guard @V check(said, y)"

-- A protocol declares what it mentions itself, so the function of the unit that the definition
-- calls is not among its declarations.
example : declared squares = some [some product] := by kernel_rfl
example : valueOf (·.protocols.map (·.code.vocabulary)) (reading squares) =
    some [{ product with functions := [] }] := by kernel_rfl

/-- **Each definition and each protocol of an accepted text is its own least form.** -/
theorem least_of_accepted {text : List Nat} {made : Module} (accepted : reading text = .ok made) :
    (∀ definition ∈ made.definitions, ∀ code, definition.code = some code → code.least = code) ∧
      ∀ protocol ∈ made.protocols, protocol.code.least = protocol.code :=
  have checked := checked_of_elaborateWith accepted
  ⟨fun definition member => (checked.definitions definition member).least,
    fun protocol member => (checked.protocols protocol member).least⟩

/-- With the vocabulary of the text in its header the protocol passes the check too, and it is not
its own least form. So the law says more than the check. -/
example : valueOf (fun made => made.protocols.map fun protocol =>
      let wide := { protocol.code with vocabulary := made.vocabulary }
      (passed wide.check, decide (wide.least.vocabulary = wide.vocabulary),
        decide (wide.least.vocabulary = protocol.code.vocabulary))) (reading squares) =
    some [(true, false, true)] := by kernel_rfl

/-- What two units declare together passes the check, in a text that declares nothing by itself. -/
example {made : Module} (accepted : reading (characters% "module m
use arithmetic 1
use group 2
") = .ok made) : made.vocabulary.check = .ok () :=
  vocabulary_of_elaborateWith accepted

/-- A vocabulary that is given is not checked by itself: here it declares one type twice, and the
text has no code that is checked at it. -/
example : valueOf (fun made => passed made.vocabulary.check)
    (elaborate { fields with types := fields.types ++ fields.types } (characters% "module m
type T = field
def f(x: T) -> T = given")) = some false := by kernel_rfl

/-- `checked_of_elaborateWith` read at one text: a relation in hand that the text gives passes the
check of code in hand. -/
theorem checked_in_hand {text : List Nat} {made : Module} {relation : Relation} {code : Resolved}
    (accepted : reading text = .ok made) (found : relation ∈ made.relations)
    (linked : relation.definition.linked = some code) : code.checked made.vocabulary = true :=
  (((checked_of_elaborateWith accepted).relations relation found).linked code linked).checked

/-! ## Operators -/

/-- The bodies of a text that uses the field and the group. -/
def bodies (text : List Nat) : Option (List (Option Body)) :=
  valueOf (·.definitions.map fun made => made.code.map (·.body))
    (reading ((characters% "module m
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
  refusedIn reading stage rule marked

example : refused .type .operator (characters% "use group 2
def f(x: field, g: group) -> group: g ¶* x") := by kernel_rfl

-- The operators are those of the record of the unit, and a unit without a record has none.
example : bodies (characters% "def f(x: field, y: field) -> field: x * y") =
    some [some (.mk [.compute field (.function key% "field.mul" ⟨[], []⟩ [1, 0])] 0)] := by
  kernel_rfl

example : valueOf (·.definitions.map fun made => made.code.map (·.body))
    (elaborateWith [arithmetic] (characters% "module m
use arithmetic 1
def f(x: field, y: field) -> field: x * y") [record arithmetic [(.times, key% "field.add")]]) =
    some [some (.mk [.compute field (.function key% "field.add" ⟨[], []⟩ [1, 0])] 0)] := by
  kernel_rfl

example : refusedIn (elaborateWith units) .type .operator (characters% "use arithmetic 1
def f(x: field, y: field) -> field: x ¶* y") := by kernel_rfl

-- The record of another version says nothing of the unit.
example : refusedIn (elaborateWith [arithmetic] ·
      [record { arithmetic with name := ⟨key% "arithmetic", 2⟩ } [(.times, key% "field.mul")]])
    .type .operator (characters% "use arithmetic 1
def f(x: field, y: field) -> field: x ¶* y") := by kernel_rfl

-- A unit that another one depends on gives its operators where the text uses it itself.
example : refused .type .operator (characters% "use group 2
def f(x: field, y: field) -> field: x ¶* y") := by kernel_rfl

example : refused .type .operator (characters% "use arithmetic 1
def f(x: field, y: field) -> field: x ¶^ y") := by kernel_rfl

-- An operator stands for a function that may decline as the name of the function does.
example : valueOf (·.definitions.map fun made => made.code.map (·.body))
    (reading (characters% "module m
use guarded 1
def f(x: field, y: field) -> field: x - y
def g(x: field, y: field) -> field: field::less(x, y)")) =
    some (List.replicate 2 (some (.mk [
      .compute field (.function key% "field.less" ⟨[], []⟩ [1, 0])] 0))) := by kernel_rfl

/-- A unit with a function that is for statements alone, or with one that a program computes. -/
def logarithms (stated : Bool) : UnitData :=
  single key% "logarithms" ⟨key% "field.log", ⟨0, []⟩, [field, field], field, false, stated⟩

/-- The reading beside this unit, whose record says that `-` is the function. -/
def besideLogarithms (stated : Bool) (text : List Nat) : Except Refusal Module :=
  elaborateWith [logarithms stated] text [record (logarithms stated) [(.minus, key% "field.log")]]

-- So it does for a function that is for statements alone, which no program computes.
example : refusedIn (besideLogarithms true) .type .statementsAlone
    (characters% "use logarithms 1
def f(x: field, y: field) -> field: x ¶- y") := by kernel_rfl

example : refusedIn (besideLogarithms true) .type .statementsAlone
    (characters% "use logarithms 1
def f(x: field, y: field) -> field: ¶field::log(x, y)") := by kernel_rfl

example : (valueOf (fun _ => ()) (besideLogarithms false (characters% "module m
use logarithms 1
def f(x: field, y: field) -> field: x - y
def g(x: field, y: field) -> field: field::log(x, y)"))).isSome := by kernel_rfl

/-- What an operator stands for is declared, on two values of the types that the operator takes, and
no other function is meant by the operator at these types (`sound_of_usingAll`). -/
example {uses : List UseItem} {made : Environment} {meaning : Meaning}
    (accepted : Environment.usingAll units { vocabulary := .none, records } uses = .ok made)
    (there : meaning ∈ made.meanings) :
    (∃ declaration, made.vocabulary.function? meaning.function = some declaration ∧
      declaration.parameters = [meaning.left, meaning.right]) ∧
    ∀ other ∈ made.meanings, other.operator = meaning.operator →
      other.operands = meaning.operands → other.function = meaning.function :=
  have sound := sound_of_usingAll (sound_of_none rfl rfl) accepted
  have ⟨declaration, found, _, parameters, _⟩ := sound.meanings meaning there
  ⟨⟨declaration, found, parameters⟩, fun other member operator operands =>
    congrArg Meaning.function (sound.each other member meaning there operator operands)⟩

/-- A unit with a power of two values. -/
def power : UnitData := single key% "power" (function key% "field.pow" [field, field] field)

-- `^` of two values is the function that a unit gives, and of two sizes a size.
example : valueOf (·.definitions.map fun made => made.code.map fun code =>
      (code.signature.parameters, code.body)) (elaborateWith [power] (characters% "module m
use power 1

def f<k: nat>(x: field, y: field, xs: [bool; 2 ^ k]) -> field: x ^ y ^ x
") [record power [(.power, key% "field.pow")]]) =
    some [some ([field, field, .sequence .bool (Size.two (.parameter 0))], .mk [
      .compute field (.function key% "field.pow" ⟨[], []⟩ [1, 2]),
      .compute field (.function key% "field.pow" ⟨[], []⟩ [3, 0])] 0)] := by kernel_rfl

/-! ## Lines with `use` -/

example : refused .name (.unknown .unit) (characters% "use ¶fields 1") := by kernel_rfl

example : refused .name (.otherVersion [2]) (characters% "use ¶group 1") := by kernel_rfl

example : refused .tree .twice (characters% "use arithmetic 1
use ¶arithmetic 1") := by kernel_rfl

/-- The group under the name of the arithmetic, at another version. -/
def newer : UnitData := { groups with name := ⟨key% "arithmetic", 2⟩ }

-- Where a unit is given at two versions a text uses one of them.
example : refusedIn (elaborateWith [arithmetic, newer]) .tree .twice
    (characters% "use arithmetic 1
use ¶arithmetic 2") := by kernel_rfl

-- The versions that are given are said in order and each once, however the units are given.
example : refusedIn (elaborateWith [newer, arithmetic, newer]) .name (.otherVersion [1, 2])
    (characters% "use ¶arithmetic 3") := by kernel_rfl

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

-- `use`, `relation`, `of` and `oracle` have their meaning where the grammar has them, and are names
-- elsewhere.
example : valueOf (·.definitions.length) (elaborateWith [] (characters% "module use
def relation(use: bool, of: bool, oracle: bool) -> bool: use and of and oracle")) = some 1 := by
  kernel_rfl

/-! ## Units beside each other -/

example : refused .name (.twoDeclarations key% "field.mul") (characters% "use arithmetic 1
use ¶other 1") := by kernel_rfl

/-- A unit of this name that declares these alone, and owns them but for a kind, which it names. -/
def declaring (name : Key) (declared : Vocabulary) : UnitData :=
  ⟨⟨name, 1⟩, declared, { declared with kinds := [] }⟩

/-- Whether the second of two units is refused, for what the two declare in two ways. -/
def clash (key : Key) (first second : Vocabulary) : Bool :=
  refusedIn (elaborateWith [declaring key% "one" first, declaring key% "two" second]) .name
    (.twoDeclarations key) (characters% "use one 1
use ¶two 1")

def draw (reply : Ty) : OperationDecl := ⟨.declared key% "a", ⟨0, []⟩, [.nat], reply⟩

/-- Some Booleans as an oracle message. -/
def bits (length : Size) : KindDecl :=
  ⟨key% "a", ⟨0, []⟩, .sequence .bool length, .bounded length, .bool, Core.sequenceItem.key,
    ⟨[length], [.bool]⟩⟩

-- A type, a function, an operation and a kind.
example : clash key% "a" ⟨[⟨key% "a", true⟩], [], [], []⟩ ⟨[⟨key% "a", false⟩], [], [], []⟩ := by
  kernel_rfl

example : clash key% "a" ⟨[], [function key% "a" [.nat] .nat], [], []⟩
    ⟨[], [function key% "a" [.nat] .bool], [], []⟩ := by kernel_rfl

example : clash key% "a" ⟨[], [], [draw .nat], []⟩ ⟨[], [], [draw .bool], []⟩ := by kernel_rfl

example : clash key% "a" ⟨[], [], [], [bits (.literal 2)]⟩ ⟨[], [], [], [bits (.literal 3)]⟩ := by
  kernel_rfl

-- One name for one of each: the place says which is meant.
example : valueOf (·.definitions.map fun made => made.code.map fun code =>
      (code.signature.parameters, code.signature.interface.keys, code.body)) (elaborateWith [
    declaring key% "one" ⟨[⟨key% "a", true⟩], [], [], []⟩,
    declaring key% "two" ⟨[], [function key% "a" [.nat] .nat], [], []⟩,
    declaring key% "three" ⟨[], [], [draw .nat], []⟩,
    declaring key% "four" ⟨[], [], [], [bits (.literal 2)]⟩] (characters% "module m
use one 1
use two 1
use three 1
use four 1

def f(x: a, w: Oracle<a>, n: nat) -> nat:
    y <- ask a(n)
    return a(y)
")) = some [some ([.primitive key% "a", .handle key% "a" [] [], .nat], [.declared key% "a"], .mk [
      .op .nat (.declared key% "a") ⟨[], []⟩ [0],
      .compute .nat (.function key% "a" ⟨[], []⟩ [0])] 0)] := by kernel_rfl

example : refused .name (.twoMeanings key% "field.div") (characters% "use arithmetic 1
use ¶second 1") := by kernel_rfl

example : refused .name (.twoMeanings key% "field.add") (characters% "use ¶torn 1") := by
  kernel_rfl

/-- The reading beside two units, each with `+` on two types for a function of its own. -/
def besideSums (one two : Ty × Ty) : List Nat → Except Refusal Module :=
  let unit (name sum : Key) (types : Ty × Ty) : UnitData :=
    declaring name { fields with functions := [function sum [types.1, types.2] .bool] }
  let first := unit key% "one" key% "one.sum" one
  let second := unit key% "two" key% "two.sum" two
  (elaborateWith [first, second] ·
    [record first [(.plus, key% "one.sum")], record second [(.plus, key% "two.sum")]])

/-- Whether a text uses the two units together. -/
def bothUsed (one two : Ty × Ty) : Bool :=
  (valueOf (fun _ => ()) (besideSums one two (characters% "module m
use one 1
use two 1"))).isSome

/-- Whether the second unit is refused, since `+` would have two meanings. -/
def secondRefused (one two : Ty × Ty) : Bool :=
  refusedIn (besideSums one two) .name (.twoMeanings key% "two.sum") (characters% "use one 1
use ¶two 1")

-- Either operand alone tells two meanings.
example : bothUsed (field, field) (.nat, field) = true := by kernel_rfl
example : bothUsed (field, field) (field, .nat) = true := by kernel_rfl
example : secondRefused (field, .nat) (field, .nat) = true := by kernel_rfl

/-- Two numbers, each below the bound of its place. -/
def pair (bound : Size) : Ty := .sequence (.bounded bound) (.literal 2)

/-- The bounds are one and two, by the place. -/
def steps : Ty := pair ((Size.index 0).add (.literal 1))

/-- The bounds are those of a table. -/
def listed (table : List Nat) : Ty := pair (.select table (.index 0))

-- The type is written in two ways, and it is one type, on which `+` would have two meanings.
example : secondRefused (steps, steps) (listed [1, 2], listed [1, 2]) = true := by kernel_rfl

-- With another bound at the second place these are two types, and `+` has a meaning on each.
example : bothUsed (steps, steps) (listed [1, 3], listed [1, 3]) = true := by kernel_rfl

/-- A sum of these two types. -/
def sumOn (left right : Ty) : Meaning := ⟨.plus, left, right, key% "sum", .bool⟩

/-- Values of the field, more of them than a comparison goes through. -/
def long : Ty := .sequence field (.literal (2 ^ 64))

-- No item is looked at of an operand that is written alike in both. `decide` gives up at a depth
-- that is far below this length.
example : (sumOn long long).overlaps (sumOn long long) = true := by decide
example : (sumOn long field).overlaps (sumOn long .nat) = false := by decide

-- An operator in a text is found by the types of the operands as they are written, and `2 ^ i` is
-- another writing of the bounds one and two.
example : (valueOf (fun _ => ()) (besideSums (steps, steps) (field, field) (characters% "module m
use one 1

def sum(x: [index<i + 1> for i in 0..2]) -> bool: x + x"))).isSome := by kernel_rfl

example : refusedIn (besideSums (steps, steps) (field, field)) .type .operator
    (characters% "use one 1

def sum(x: [index<2 ^ i> for i in 0..2]) -> bool: x ¶+ x") := by kernel_rfl

example : refused .name (.operatorOf key% "field.neg") (characters% "use ¶unary 1") := by
  kernel_rfl

example : refused .name (.operatorOf key% "field.pow") (characters% "use ¶powers 1") := by
  kernel_rfl

example : refused .name (.operatorOf key% "field.add") (characters% "use arithmetic 1
use ¶borrowed 1") := by kernel_rfl

example : refused .name (.operatorOf key% "field.add") (characters% "use arithmetic 1
use ¶lent 1") := by kernel_rfl

/-! ## A unit by itself -/

-- A unit declares the types that its functions name, whatever a unit before it declares. The
-- refusal names the type.
example : refused .code (.check (.undeclared (.type key% "group") "function"))
    (characters% "use ¶open 1") := by kernel_rfl

example : refused .code (.check (.undeclared (.type key% "group") "function"))
    (characters% "use group 2
use ¶open 1") := by kernel_rfl

/-- Whether a unit that declares and owns these is refused, for what it owns under a key. -/
def strays (declared owned : Vocabulary) (key : Key := key% "a") : Bool :=
  refusedIn (elaborateWith [⟨⟨key% "one", 1⟩, declared, owned⟩]) .name (.owned key)
    (characters% "use ¶one 1")

-- What a unit owns it declares, and alike: a type, a function and an operation.
example : (strays ⟨[⟨key% "a", true⟩], [], [], []⟩ ⟨[⟨key% "a", false⟩], [], [], []⟩ &&
    strays .none ⟨[⟨key% "a", true⟩], [], [], []⟩) = true := by kernel_rfl

example : (strays ⟨[], [function key% "a" [.nat] .nat], [], []⟩
      ⟨[], [function key% "a" [.nat] .bool], [], []⟩ &&
    strays .none ⟨[], [function key% "a" [.nat] .nat], [], []⟩) = true := by kernel_rfl

example : (strays ⟨[], [], [draw .nat], []⟩ ⟨[], [], [draw .bool], []⟩ &&
    strays .none ⟨[], [], [draw .nat], []⟩) = true := by kernel_rfl

-- A unit owns no kind, even where it declares it alike, and that is said of it where it declares the
-- kind otherwise or not at all. The texts above have a kind that a unit names and does not own.
example : [⟨[], [], [], [bits (.literal 2)]⟩, ⟨[], [], [], [bits (.literal 3)]⟩, .none].all
    (fun declared => refusedIn
      (elaborateWith [⟨⟨key% "one", 1⟩, declared, ⟨[], [], [], [bits (.literal 2)]⟩⟩]) .name
      (.ownKind key% "a") (characters% "use ¶one 1")) = true := by kernel_rfl

-- The refusal names the first that the unit lacks, and not one that it declares alike.
example : strays ⟨[⟨key% "a", true⟩, ⟨key% "b", true⟩], [], [], []⟩
    ⟨[⟨key% "a", true⟩, ⟨key% "b", false⟩, ⟨key% "c", false⟩], [], [], []⟩ key% "b" = true := by
  kernel_rfl

-- Two units are given under one name and version, one unit twice or two that differ, and under one
-- name and two versions.
example : refusedIn (elaborateWith [arithmetic, groups, arithmetic]) .name .twoUnits
    (characters% "use group 2
use ¶arithmetic 1") := by kernel_rfl

example : refusedIn (elaborateWith [arithmetic, { arithmetic with owned := .none }]) .name
    .twoUnits (characters% "use ¶arithmetic 1") := by kernel_rfl

-- So are two records, one record twice or two that differ. Two of a unit that is not in use are no
-- reason to refuse a text.
example : refusedIn (elaborateWith units · (records ++ records)) .name .twoUnits
    (characters% "use ¶arithmetic 1") := by kernel_rfl

example : refusedIn (elaborateWith units · (record arithmetic [] :: records)) .name .twoUnits
    (characters% "use group 2
use ¶arithmetic 1") := by kernel_rfl

example : valueOf (·.uses) (elaborateWith units (characters% "module m
use group 2
") (record arithmetic [] :: records)) = some [⟨key% "group", 2⟩] := by kernel_rfl

example : valueOf (fun made => (made.uses, made.vocabulary)) (elaborateWith [arithmetic, newer]
    (characters% "module m
use arithmetic 2
")) = some ([⟨key% "arithmetic", 2⟩], groups.fragment) := by kernel_rfl

-- What a unit declares and does not own is there for the text, whether its owner is in use or not.
example : valueOf (·.definitions.map (·.signature.parameters))
    (reading (characters% "module m
use group 2

def f(x: field) -> field: x
")) = some [[field]] := by kernel_rfl

end QuodTests.Frontend.Units
