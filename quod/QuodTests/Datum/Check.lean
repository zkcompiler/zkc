module

public import Quod.Datum.Check
public import QuodTests.Datum.Instance

/-!
The check of a vocabulary: the order of its keys, no key of the core declarations, each
declaration written over its own static parameters, each kind of data, and no function and
no declared operation that could return a handle.
-/

namespace QuodTests.Datum.Check

open Quod.Datum QuodTests.Datum.Thread QuodTests.Datum.Instance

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
example : (⟨[], [], [], [⟨key% "nested", ⟨0, []⟩, .handle key% "word" [] [], .nat, .bool⟩]⟩ : Vocabulary).check = .error (.type "kind") := rfl

end QuodTests.Datum.Check
