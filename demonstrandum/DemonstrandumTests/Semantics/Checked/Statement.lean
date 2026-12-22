module

import Demonstrandum.Semantics.Checked.Expression
import Demonstrandum.Semantics.Checked.Operation
import Demonstrandum.Semantics.Checked.Body

/-! A checked expression, a checked operation and a checked loop over a sequence, in a place
with nothing bound: the laws applied to statements that the check passes, and the check
refusing what the laws do not cover. -/

namespace DemonstrandumTests.Semantics.Checked.Statement

open Demonstrandum Quod.Datum

abbrev vocabulary : Vocabulary := ⟨[], [], [], []⟩

variable (I : Interpretation vocabulary)

/-- A place with no natural, no family, no slot and no package, which provides no kind. -/
def place : Place := ⟨vocabulary, 0, [], [], [], [], false, none⟩

/-- The environment that binds nothing. -/
def environment : Environment I := ⟨[], [], []⟩

/-- The environment that binds nothing owes the place that has nothing what it asks. -/
theorem fits : Fits I place [] (environment I) [] where
  holds := by decide
  naturals := rfl
  count := rfl
  classes := fun _ _ found => by simp [place] at found
  slotsScoped := fun _ member => by simp [place] at member
  packagesScoped := fun _ member => by simp [place] at member
  slots := .nil
  packages := .nil

/-- A sample of a Boolean. -/
def sample : Statement := .op .bool Core.sample.key ⟨[], [.bool]⟩ []

/-- The interface of the sample alone. -/
def sampling : Interface := ⟨[Core.sample.key], []⟩

-- Where the sample is allowed the check passes it, and the statement is the node of an
-- allowed key with a reply that reads as a Boolean.
example : Safe I (keyed I (sampling.at []).keys) (Reads I .bool)
    (evalStatement I (environment I) [] sample [] []) :=
  operation_safe I place [] (environment I) [] (fits I) sampling [] [] [] .bool Core.sample.key
    ⟨[], [.bool]⟩ [] (by decide +kernel) rfl

-- Where it is not allowed, and where the reply is bound at another type, the check refuses
-- it: the law says nothing of either.
example : place.checkStatement ⟨[], []⟩ 0 [] sample ≠ .ok () := by decide +kernel

example : place.checkStatement sampling 0 []
    (.op .nat Core.sample.key ⟨[], [.bool]⟩ []) ≠ .ok () := by decide +kernel

/-- A table of two to the twentieth Booleans. -/
def large : Ty := .sequence .bool (Size.two (.literal 20))

-- A sample of the table: the check passes it by the form of its type, and by the law its node
-- is admitted at the run. Nothing goes through the positions of the table: the admission of a
-- checked use is a theorem, and no computation on the ground type.
example : place.checkStatement sampling 0 [] (.op large Core.sample.key ⟨[], [large]⟩ []) =
    .ok () := by decide +kernel

example : ∃ declaration, vocabulary.operationInScope? Core.sample.key = some declaration ∧
    admits vocabulary declaration [] [large.eval [] [] []] = true :=
  admits_of_check I (fits I) (allowed := sampling) (indices := []) (context := []) (type := large)
    (key := Core.sample.key) (statics := ⟨[], [large]⟩) (arguments := []) (by decide +kernel)

-- The ground type is the table of 1,048,576 positions.
example : ∃ item, large.eval [] [] [] = .sequence 1048576 item := ⟨_, rfl⟩

-- A pair of the two values in scope, bound at the pair of their types: its value reads there.
example (bit : Bool) (number : Nat) (value : Val I.carrier)
    (gives : evalExpression I (environment I) [] [] [.bool bit, .nat number]
      (.tuple [1, 0]) = .ok value) :
    Reads I (.tuple [.nat, .bool]) value :=
  (checkExpression_safe I place [] (environment I) [] (fits I) [] [.bool, .nat]
    [.bool bit, .nat number] (.tuple [.nat, .bool]) (.tuple [1, 0]) (by decide +kernel)
    rfl).2 value gives

-- A natural that is not written in scope is refused: the interpreter's fault there is not
-- one of checked code.
example : place.checkExpression 0 [] .nat (.natural (.parameter 0)) ≠ .ok () := by
  decide +kernel

example : evalExpression I (environment I) [] [] [] (.natural (.parameter 0)) =
    .error .fault := rfl

/-- A loop of three rounds over the sequence of three Booleans at position 0, from the natural
at position 1: each round hands the state on and gives the round's item. In a round, value 0
is the state and value 1 the item. -/
def overBits (over : List Nat) : Statement :=
  .loop (.tuple [.nat, .sequence .bool (.literal 3)]) (.literal 3) .nat 1 over .bool
    (.mk [.compute (.tuple [.nat, .bool]) (.tuple [0, 1])] 0)

/-- The types in scope of the loop: the sequence and the natural. -/
def overScope : List Ty := [.sequence .bool (.literal 3), .nat]

-- Where the values in scope read at their types, the check passes the loop, and the statement
-- is safe where nothing is allowed and gives a value that reads at its type: its rounds find
-- an item of the sequence at each round, at the item's type.
example (values : List (Val I.carrier))
    (typed : ReadsAll I (groundAll [] [] [] overScope) values) :
    Safe I (keyed I (Interface.at [] ⟨[], []⟩).keys)
      (Reads I ((Ty.tuple [.nat, .sequence .bool (.literal 3)]).eval [] [] []))
      (evalStatement I (environment I) [] (overBits [0]) [] values) :=
  checkStatement_safe I place [] (environment I) [] (fits I) (overBits [0]) ⟨[], []⟩ []
    overScope values (by decide +kernel) typed

-- A loop over the natural, which is no sequence, and over a position out of scope: the check
-- refuses both.
example : place.checkStatement ⟨[], []⟩ 0 overScope (overBits [1]) ≠ .ok () := by
  decide +kernel
example : place.checkStatement ⟨[], []⟩ 0 overScope (overBits [2]) ≠ .ok () := by
  decide +kernel

end DemonstrandumTests.Semantics.Checked.Statement
