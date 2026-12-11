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
example : (⟨[], [function key% "mint" [.nat] (.handle key% "word" [] [])], [], []⟩ : Vocabulary).check = .error (.type "function") := rfl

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
example : (⟨[], [function key% "leak" [.handle key% "word" [] []] .nat], [], []⟩ : Vocabulary).check = .error (.type "function") := rfl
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
example : (⟨[], [], [⟨.declared key% "mint", ⟨0, []⟩, [], .handle key% "word" [] []⟩], []⟩ : Vocabulary).check = .error (.type "operation") := rfl
example : (⟨[], [], [⟨.declared key% "mint", ⟨0, [.any]⟩, [], .parameter 0 []⟩], []⟩ : Vocabulary).check = .error (.type "operation") := rfl
example : (⟨[], [], [⟨.declared key% "draw", ⟨0, [.coin]⟩, [], .parameter 0 []⟩], []⟩ : Vocabulary).check = .ok () := rfl

-- A kind whose payload holds a handle hides an oracle inside an oracle.
example : (⟨[], [], [], [⟨key% "nested", ⟨0, []⟩, .handle key% "word" [] [], .nat, .bool, key% "nested.at"⟩]⟩ : Vocabulary).check = .error (.type "kind") := rfl

/-! ## The read of a kind

A kind names the function by which an answer is read from what was sent: a function in
scope, from the kind's payload and index to its answer as the kind writes them, with no
domain condition. -/

/-- Items of a type, as many as a natural says, asked one at a time. -/
def table (read : Key) : KindDecl :=
  ⟨key% "table", ⟨1, [.data]⟩, .sequence (.parameter 0 []) (.parameter 0),
    .bounded (.parameter 0), .parameter 0 [], read⟩

/-- Booleans, as many as a natural says: a kind with no type parameter. -/
def word (read : Key) : KindDecl :=
  ⟨key% "word", ⟨1, []⟩, .sequence .bool (.parameter 0), .bounded (.parameter 0), .bool, read⟩

/-- The item of a word at a position, written over the word's one natural. -/
def wordAt (guarded : Bool := false) (result : Ty := .bool) : FunctionDecl :=
  ⟨key% "word.at", ⟨1, []⟩, [.sequence .bool (.parameter 0), .bounded (.parameter 0)], result,
    guarded, false⟩

-- The core function of an item of a sequence is written as a table is, so it is a table's
-- read; a function of the unit itself is a read as well.
example : (⟨[], [], [], [table Core.sequenceItem.key]⟩ : Vocabulary).check = .ok () := rfl
example : (⟨[], [wordAt], [], [word key% "word.at"]⟩ : Vocabulary).check = .ok () := rfl

-- A key that no function in scope has.
example : (⟨[], [], [], [word key% "word.at"]⟩ : Vocabulary).check = .error (.type "read") := rfl

-- A function of other types than the kind's as they are written: a word has no type
-- parameter, so the core function, which is written over one, is not its read.
example : (⟨[], [], [], [word Core.sequenceItem.key]⟩ : Vocabulary).check =
    .error (.type "read") := rfl
example : (⟨[], [], [], [table Core.sequenceGet.key]⟩ : Vocabulary).check =
    .error (.type "read") := rfl
example : (⟨[], [wordAt false .nat], [], [word key% "word.at"]⟩ : Vocabulary).check =
    .error (.type "read") := rfl

-- A function with a domain condition answers no query outside it, and a query has an answer
-- at every index.
example : (⟨[], [wordAt true], [], [word key% "word.at"]⟩ : Vocabulary).check =
    .error (.type "read") := rfl

-- The rule is read off a check that passed.
example : (⟨[], [wordAt], [], [word key% "word.at"]⟩ : Vocabulary).reads (word key% "word.at") =
    true :=
  Vocabulary.reads_of_check (key := key% "word") rfl rfl

end QuodTests.Datum.Check.Vocabulary
