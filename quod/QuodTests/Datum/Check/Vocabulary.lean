module

public import Quod.Datum.Check.Vocabulary
public import QuodTests.Datum.Instance

/-!
The check of a vocabulary: the order of its keys, no key of the core declarations, each
declaration written over its own static parameters, each kind of data and read by a function
in scope, and no function and no declared operation that could return a handle.
-/

namespace QuodTests.Datum.Check.Vocabulary

open Quod.Datum QuodTests.Description QuodTests.Description.Thread QuodTests.Datum.Instance

/-- Items of a type, as many as a natural says, asked one at a time. -/
def table (read : Key) : KindDecl :=
  ⟨key% "table", ⟨1, [.data]⟩, .sequence (.parameter 0 []) (.parameter 0),
    .bounded (.parameter 0), .parameter 0 [], read, ⟨[.parameter 0], [.parameter 0 []]⟩⟩

/-- Booleans, as many as a natural says: a kind with no type parameter. -/
def word (read : Key) : KindDecl :=
  ⟨key% "word", ⟨1, []⟩, .sequence .bool (.parameter 0), .bounded (.parameter 0), .bool, read,
    ⟨[.parameter 0], []⟩⟩

/-- The item of a word at a position, written over the word's one natural. -/
def wordAt (guarded : Bool := false) (result : Ty := .bool) : FunctionDecl :=
  ⟨key% "word.at", ⟨1, []⟩, [.sequence .bool (.parameter 0), .bounded (.parameter 0)], result,
    guarded, false⟩

/-- A handle of a word of two Booleans. -/
def aWord : Ty := .handle key% "word" [.literal 2] []

/-- A vocabulary that declares the kind of words and its read, with other functions before
the read, operations, and kinds after the kind of words. -/
def withWords (functions : List FunctionDecl) (operations : List OperationDecl := [])
    (kinds : List KindDecl := []) : Vocabulary :=
  ⟨[], functions ++ [wordAt], operations, word key% "word.at" :: kinds⟩

example : (withWords []).check = .ok () := by decide +kernel

-- The vocabularies of the tests are ones of a unit, and the core declarations are well
-- formed.
example : Thread.vocabulary.check = .ok () := rfl
example : withCodeword.check = .ok () := rfl
example : Core.vocabulary.wellFormed = .ok () := rfl

-- Keys out of order, and a key twice.
example : (⟨[⟨key% "group", false⟩, ⟨key% "field", true⟩], [], [], []⟩ : Vocabulary).check = .error (.order "types") := rfl
example : (⟨[⟨key% "field", false⟩, ⟨key% "field", true⟩], [], [], []⟩ : Vocabulary).check = .error (.order "types") := rfl

-- A key of the core declarations.
example : (⟨[], [], [Core.send], []⟩ : Vocabulary).check = .error (.core key% "send") := rfl

-- A vocabulary does not list the operations of a kind: they are the kind's.
example : (⟨[], [], [⟨.ofKind key% "codeword" .query, ⟨0, []⟩, [], .bool⟩], []⟩ : Vocabulary).check = .error (.order "operations") := rfl

-- A type written over a static parameter that the declaration has not.
example : (⟨[], [function key% "pick" [.bounded (.parameter 0)] .bool], [], []⟩ : Vocabulary).check = .error (.scope "function") := rfl

-- A function that returns a handle names a message that nothing sent.
example : (withWords [function key% "mint" [.nat] aWord]).check = .error (.type "function") := by
  decide +kernel

-- A function of a unit whose result is at a type parameter of any type could name a message
-- that nothing sent: its meaning is what an interpretation gives, type by type, and nothing
-- says that it returns a handle that it was given. At a parameter of data it returns none.
example : (⟨[], [⟨key% "mint", ⟨0, [⟨0, .any⟩]⟩, [], .parameter 0 [], false, false⟩], [], []⟩ : Vocabulary).check = .error (.type "function") := rfl
example : (⟨[], [⟨key% "first", ⟨0, [⟨0, .any⟩]⟩, [.tuple [.parameter 0 [], .bool]], .parameter 0 [], false, false⟩], [], []⟩ : Vocabulary).check = .error (.type "function") := rfl
example : (⟨[], [⟨key% "first", ⟨0, [⟨0, .data⟩]⟩, [.tuple [.parameter 0 [], .bool]], .parameter 0 [], false, false⟩], [], []⟩ : Vocabulary).check = .ok () := rfl

-- A function of a unit that takes a handle could tell two handles apart by their names, or
-- give a name as a number: its meaning is what an interpretation gives, type by type, and
-- nothing says that it treats a handle as a name. So a unit's function takes no handle
-- either, at a written handle or at a type parameter of any type.
example : (withWords [function key% "leak" [aWord] .nat]).check = .error (.type "function") := by
  decide +kernel
example : (⟨[], [⟨key% "leak", ⟨0, [⟨0, .any⟩]⟩, [.tuple [.parameter 0 [], .bool]], .nat, false, false⟩], [], []⟩ : Vocabulary).check = .error (.type "function") := rfl
example : (⟨[], [⟨key% "size", ⟨0, [⟨0, .data⟩]⟩, [.tuple [.parameter 0 [], .bool]], .nat, false, false⟩], [], []⟩ : Vocabulary).check = .ok () := rfl

-- The core functions on sequences return an item at any type. Their meaning is fixed by the
-- formal side and is the item that was given, so they are no function of a unit and pass.
example : Core.vocabulary.functions.any (fun declaration =>
    !declaration.result.isData fun position =>
      (declaration.statics.families[position]?.map (·.bound.isData)).getD false) = true := rfl

-- A declared operation whose reply is a handle, or at a type parameter of any type: a world
-- that answers it would name a message that nothing sent. A handle is the reply of the
-- send and of the receipt of a kind alone.
example : (withWords [] [⟨.declared key% "mint", ⟨0, []⟩, [], aWord⟩]).check =
    .error (.type "operation") := by decide +kernel
example : (⟨[], [], [⟨.declared key% "mint", ⟨0, [.any]⟩, [], .parameter 0 []⟩], []⟩ : Vocabulary).check = .error (.type "operation") := rfl
example : (⟨[], [], [⟨.declared key% "draw", ⟨0, [.coin]⟩, [], .parameter 0 []⟩], []⟩ : Vocabulary).check = .ok () := rfl

-- A kind whose payload holds a handle hides an oracle inside an oracle.
example : (withWords [] [] [⟨key% "nested", ⟨0, []⟩, aWord, .nat, .bool, key% "nested.at", ⟨[], []⟩⟩]).check =
    .error (.type "kind") := by decide +kernel

/-! ## What a type names

A type of a declaration names what the vocabulary declares: a primitive type that it
declares, and a kind that it declares with the naturals and the types of the kind, each type
of the class that the kind declares for it. Each size is in normal form, so that two types
written with sizes of one value are one datum. -/

-- A kind that the vocabulary does not declare, and a primitive type that it does not: the refusal
-- names the one or the other, in a function, in an operation and in a kind.
example : (⟨[], [function key% "leak" [aWord] .nat], [], []⟩ : Vocabulary).check =
    .error (.undeclared (.kind key% "word") "function") := by decide +kernel
example : (⟨[], [function key% "pick" [.primitive key% "field"] .bool], [], []⟩ :
    Vocabulary).check = .error (.undeclared (.type key% "field") "function") := by decide +kernel
example : (⟨[], [], [⟨.declared key% "open", ⟨0, []⟩, [aWord], .bool⟩], []⟩ : Vocabulary).check =
    .error (.undeclared (.kind key% "word") "operation") := by decide +kernel
example : (⟨[], [], [⟨.declared key% "draw", ⟨0, []⟩, [], .primitive key% "field"⟩], []⟩ :
    Vocabulary).check = .error (.undeclared (.type key% "field") "operation") := by decide +kernel
example : (withWords [] [] [⟨key% "marks", ⟨0, []⟩, .primitive key% "mark", .nat, .bool,
      key% "word.at", ⟨[], []⟩⟩]).check = .error (.undeclared (.type key% "mark") "kind") := by
  decide +kernel
example : (withWords [] [] [⟨key% "marks", ⟨0, []⟩, .handle key% "mark" [] [], .nat, .bool,
      key% "word.at", ⟨[], []⟩⟩]).check = .error (.undeclared (.kind key% "mark") "kind") := by
  decide +kernel
-- Of two of them it names the first, in the order of the declarations.
example : (⟨[], [function key% "leak" [.primitive key% "field", aWord] .nat], [], []⟩ :
    Vocabulary).check = .error (.undeclared (.type key% "field") "function") := by decide +kernel
example : (⟨[⟨key% "field", true⟩], [function key% "pick" [.primitive key% "field"] .bool], [],
    []⟩ : Vocabulary).check = .ok () := by decide +kernel
-- A handle of another number of naturals or of types than its kind has.
example : (withWords [function key% "leak" [.handle key% "word" [] []] .nat]).check =
    .error (.scope "function") := by decide +kernel
example : (withWords [function key% "leak" [.handle key% "word" [.literal 2] [.bool]] .nat]).check =
    .error (.scope "function") := by decide +kernel
-- A type argument of a handle that is not of the class that the kind declares: a table is
-- of data, and a handle is none.
example : (⟨[], [], [⟨.declared key% "open", ⟨0, []⟩,
      [.handle key% "table" [.literal 2] [.handle key% "table" [.literal 2] [.bool]]], .bool⟩],
    [table Core.sequenceItem.key]⟩ : Vocabulary).check = .error (.scope "operation") := by
  decide +kernel
example : (⟨[], [], [⟨.declared key% "open", ⟨0, []⟩,
      [.handle key% "table" [.literal 2] [.bool]], .bool⟩],
    [table Core.sequenceItem.key]⟩ : Vocabulary).check = .ok () := by decide +kernel
-- A size that is not in normal form: five as two and three, which its operations would add.
example : (⟨[], [function key% "pick" [.bounded (.mk [.mk 2 [] (.mk []), .mk 3 [] (.mk [])])]
    .bool], [], []⟩ : Vocabulary).check = .error (.scope "function") := by decide +kernel
example : (⟨[], [function key% "pick" [.bounded ((Size.literal 2).add (.literal 3))] .bool], [],
    []⟩ : Vocabulary).check = .ok () := by decide +kernel

/-! ## A reply and an answer have a value

A world answers every node, so the reply of an operation and the answer of a query are of
types with a value by their form, at every static argument. -/

example : (⟨[], [], [⟨.declared key% "draw", ⟨1, []⟩, [], .bounded (.parameter 0)⟩], []⟩ :
    Vocabulary).check = .error (.type "reply") := by decide +kernel
example : (⟨[], [], [⟨.declared key% "draw", ⟨1, []⟩, [],
    .bounded ((Size.parameter 0).add (.literal 1))⟩], []⟩ : Vocabulary).check = .ok () := by
  decide +kernel
example : (⟨[], [], [⟨.declared key% "none", ⟨0, []⟩, [], .variant []⟩], []⟩ :
    Vocabulary).check = .error (.type "reply") := by decide +kernel
example : (⟨[], [function key% "void.at" [.bool, .nat] (.variant [])], [],
    [⟨key% "void", ⟨0, []⟩, .bool, .nat, .variant [], key% "void.at", ⟨[], []⟩⟩]⟩ : Vocabulary).check =
    .error (.type "answer") := by decide +kernel

-- No item is required to produce a sequence of length zero. Its type must still be in scope.
def emptyRow : Ty := .sequence (.bounded (.literal 0)) (.literal 0)

example : (⟨[], [], [⟨.declared key% "empty", ⟨0, []⟩, [], emptyRow⟩], []⟩ :
    Vocabulary).check = .ok () := by decide +kernel
example : (⟨[], [], [⟨.declared key% "empty", ⟨0, []⟩, [],
    .sequence (.bounded (.parameter 0)) (.literal 0)⟩], []⟩ : Vocabulary).check =
    .error (.scope "operation") := by decide +kernel
example : (⟨[], [function key% "rows.at" [.bool, .nat] emptyRow], [],
    [⟨key% "rows", ⟨0, []⟩, .bool, .nat, emptyRow, key% "rows.at", ⟨[], []⟩⟩]⟩ : Vocabulary).check =
    .ok () := by decide +kernel

/-! ## The domain of a function -/

/-- Choose a bounded natural at a symbolic bound. -/
def chooseBounded : FunctionDecl :=
  ⟨key% "choose", ⟨1, []⟩, [], .bounded (.parameter 0), false, false⟩

def alone (declaration : FunctionDecl) : Vocabulary := ⟨[], [declaration], [], []⟩

-- No value is available at zero, even though the type is in scope.
example : (alone chooseBounded).check = .error (.type "function result") := by decide +kernel
example : (alone { chooseBounded with result := .variant [] }).check =
    .error (.type "function result") := by decide +kernel

-- A guard, a positive bound or a supplied value justifies the domain.
example : (alone { chooseBounded with guarded := true }).check = .ok () := by decide +kernel
example : (alone { chooseBounded with result := .bounded ((Size.parameter 0).add (.literal 1)) }
    ).check = .ok () := by decide +kernel
example : (alone { chooseBounded with parameters := [chooseBounded.result] }).check = .ok () :=
  by decide +kernel

-- A different parameter type need not witness the result.
example : (alone { chooseBounded with parameters := [.bounded (.literal 1)] }).check =
    .error (.type "function result") := by decide +kernel

-- The rule is one of a unit's functions. Four core functions have a result with no value by
-- its form, a position below a sum or a product of two bounds, and the core declarations are
-- well formed with them: the formal side proves that each returns at every typed argument.
example : (Core.vocabulary.functions.filter (!·.canReturn)).map (·.key) =
    [Core.boundedAdd.key, Core.boundedLeft.key, Core.boundedPair.key,
      Core.boundedSplit.key] := by decide +kernel

-- The control: a unit that declares the sum of two positions under its own key is refused by
-- that rule, and it is the first rule of a unit that is asked.
example : (alone { Core.boundedAdd with key := key% "sum" }).check =
    .error (.type "function result") := by decide +kernel
example : (alone { Core.boundedAdd with key := key% "sum" }).wellFormed = .ok () := by
  decide +kernel

-- A unit declares no function that the core has.
example : (alone Core.dataEq).check = .error (.core Core.dataEq.key) := by decide +kernel

/-- At a symbolic bound a supplied index can be paired with a bit, projected out
of a tuple or used to construct one case of a variant. -/
def withIndex (arguments : List Ty) (output : Ty) : FunctionDecl :=
  { chooseBounded with parameters := arguments, result := output }

def index : Ty := chooseBounded.result

example : (alone (withIndex [index] (.tuple [.bool, index]))).check = .ok () := by decide +kernel
example : (alone (withIndex [.tuple [.bool, index]] index)).check = .ok () := by decide +kernel
example : (alone (withIndex [index] (.variant [index, .variant []]))).check = .ok () :=
  by decide +kernel
example : (alone (withIndex [.variant [index, .tuple [index]]] index)).check = .ok () :=
  by decide +kernel
example : (alone (withIndex [] (.sequence index (.literal 0)))).check = .ok () := by decide +kernel

-- Nesting and symbolic lengths preserve an unconditional witness for the item.
example : (alone (withIndex [] (.sequence (.sequence index (.literal 0)) (.literal 2)))).check =
    .ok () := by decide +kernel
example : (alone (withIndex [] (.sequence (.sequence index (.literal 1)) (.literal 2)))).check =
    .error (.type "function result") := by decide +kernel
example (size : Size) : (Ty.sequence .bool size).inhabitedGiven (fun _ => false) [] = true := rfl

-- A variant can supply a different case. A sequence can be empty. Neither
-- argument here gives an index at a bound of zero.
example : (alone (withIndex [.variant [.bool, index]] index)).check =
    .error (.type "function result") := by decide +kernel
example : (alone (withIndex [.sequence index (.literal 0)] index)).check =
    .error (.type "function result") := by decide +kernel
example : (alone (withIndex [] (.tuple [.bool, index]))).check =
    .error (.type "function result") := by decide +kernel
example : (alone (withIndex [] (.sequence index (.literal 1)))).check =
    .error (.type "function result") := by decide +kernel

/-! ## The read of a kind

A kind names the function by which an answer is read from what was sent: a function in
scope, from the kind's payload and index to its answer as the kind writes them, with no
domain condition. -/

-- The core function of an item of a sequence is written as a table is, so it is a table's
-- read; a function of the unit itself is a read as well.
example : (⟨[], [], [], [table Core.sequenceItem.key]⟩ : Vocabulary).check = .ok () := rfl
example : (⟨[], [wordAt], [], [word key% "word.at"]⟩ : Vocabulary).check = .ok () := rfl

-- A key that no function in scope has, and a type and a kind that nothing declares, in what the
-- reader is given of the kind's.
example : (⟨[], [], [], [word key% "word.at"]⟩ : Vocabulary).check =
    .error (.undeclared (.function key% "word.at") "read") := rfl
example : [(Mention.type key% "field", Ty.primitive key% "field"),
      (.kind key% "mark", .handle key% "mark" [] [])].all (fun (mention, type) =>
        (⟨[], [], [], [{ word Core.sequenceItem.key with
          readArgs := ⟨[.parameter 0], [type]⟩ }]⟩ : Vocabulary).check =
            .error (.undeclared mention "read")) = true := by decide +kernel

-- A Boolean word can use the core reader by supplying the missing family.
def bits : KindDecl :=
  { word Core.sequenceItem.key with readArgs := ⟨[.parameter 0], [.bool]⟩ }

def withReader (kind : KindDecl) : Except CheckError Unit :=
  (⟨[], [], [], [kind]⟩ : Vocabulary).check

example : withReader bits = .ok () := by decide +kernel
example : withReader { bits with readArgs := ⟨[.parameter 1], [.bool]⟩ } =
    .error (.type "read") := by decide +kernel
example : withReader { bits with readArgs := ⟨[.parameter 0], [.parameter 0 []]⟩ } =
    .error (.type "read") := by decide +kernel
example : withReader { bits with readArgs := ⟨[.parameter 0], [.nat]⟩ } =
    .error (.type "read") := by decide +kernel
example : withReader { bits with readArgs := ⟨[.parameter 0, .parameter 0], [.bool]⟩ } =
    .error (.type "read") := by decide +kernel

-- The first natural distinguishes blocks. Only the second determines the length.
def blockLength := (Size.parameter 1).add (.literal 1)
def block : KindDecl :=
  { table Core.sequenceItem.key with
    statics := ⟨2, [.data]⟩
    payload := .sequence (.parameter 0 []) blockLength
    index := .bounded blockLength
    readArgs := ⟨[blockLength], [.parameter 0 []]⟩ }

example : withReader block = .ok () := by decide +kernel
example : withReader { block with readArgs := ⟨[.parameter 0], [.parameter 0 []]⟩ } =
    .error (.type "read") := by decide +kernel

-- The missing family and incorrect argument or result types are refused.
example : (⟨[], [], [], [word Core.sequenceItem.key]⟩ : Vocabulary).check =
    .error (.type "read") := rfl
example : (⟨[], [], [], [table Core.sequenceGet.key]⟩ : Vocabulary).check =
    .error (.type "read") := rfl
example : (⟨[], [wordAt false .nat], [], [word key% "word.at"]⟩ : Vocabulary).check =
    .error (.type "read") := rfl

-- Each supplied family must meet its bound. The table allows data beyond coin types.
example : (⟨[], [⟨key% "table.at", ⟨1, [⟨0, .coin⟩]⟩,
      [.sequence (.parameter 0 []) (.parameter 0), .bounded (.parameter 0)], .parameter 0 [],
      false, false⟩], [], [table key% "table.at"]⟩ : Vocabulary).check =
    .error (.type "read") := by decide +kernel
example : (⟨[], [⟨key% "table.at", ⟨1, [⟨0, .data⟩]⟩,
      [.sequence (.parameter 0 []) (.parameter 0), .bounded (.parameter 0)], .parameter 0 [],
      false, false⟩], [], [table key% "table.at"]⟩ : Vocabulary).check = .ok () := by
  decide +kernel
example : (⟨[], [⟨key% "table.at", ⟨2, [⟨0, .data⟩]⟩,
      [.sequence (.parameter 0 []) (.parameter 0), .bounded (.parameter 0)], .parameter 0 [],
      false, false⟩], [], [table key% "table.at"]⟩ : Vocabulary).check =
    .error (.type "read") := by decide +kernel

-- A function that only a statement may read answers no query of code.
example : (⟨[], [{ wordAt with statementOnly := true }], [], [word key% "word.at"]⟩ :
    Vocabulary).check = .error (.type "read") := by decide +kernel

-- A function with a domain condition answers no query outside it, and a query has an answer
-- at every index.
example : (⟨[], [wordAt true], [], [word key% "word.at"]⟩ : Vocabulary).check =
    .error (.type "read") := rfl

-- The rule is read off a check that passed.
example : (⟨[], [wordAt], [], [word key% "word.at"]⟩ : Vocabulary).reads (word key% "word.at") =
    true :=
  Vocabulary.reads_of_check (key := key% "word") rfl rfl

end QuodTests.Datum.Check.Vocabulary
