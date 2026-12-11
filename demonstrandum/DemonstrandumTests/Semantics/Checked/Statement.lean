module

import Demonstrandum.Semantics.Checked.Expression
import Demonstrandum.Semantics.Checked.Operation

/-! A checked expression and a checked operation, in a place with nothing bound: the laws
applied to statements that the check passes, and the check refusing what the laws do not
cover. -/

namespace DemonstrandumTests.Semantics.Checked.Statement

open Demonstrandum Quod.Datum

abbrev vocabulary : Vocabulary := ⟨[], [], [], []⟩

variable (I : Interpretation vocabulary)

/-- A place with no natural, no family, no slot and no package. -/
def place : Place := ⟨vocabulary, 0, [], [], [], false⟩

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

-- A pair of the two values in scope, bound at the pair of their types: its value reads there.
example (bit : Bool) (number : Nat) (value : Val I.carrier)
    (gives : evalExpression I (environment I) [] [] [.bool bit, .nat number]
      (.tuple [.nat, .bool]) (.tuple [1, 0]) = .ok value) :
    Reads I (.tuple [.nat, .bool]) value :=
  (checkExpression_safe I place [] (environment I) [] (fits I) [] [.bool, .nat]
    [.bool bit, .nat number] (.tuple [.nat, .bool]) (.tuple [1, 0]) (by decide +kernel)
    rfl).2 value gives

-- A natural that is not written in scope is refused: the interpreter's fault there is not
-- one of checked code.
example : place.checkExpression 0 [] .nat (.natural (.parameter 0)) ≠ .ok () := by
  decide +kernel

example : evalExpression I (environment I) [] [] [] .nat (.natural (.parameter 0)) =
    .error .fault := rfl

end DemonstrandumTests.Semantics.Checked.Statement
