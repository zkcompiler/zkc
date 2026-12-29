module

import Demonstrandum.Bridge.Line.Speaker
import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.Over.Meaning
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
import QuodTests.Description.Role

/-!
# What code means at a larger vocabulary

A vocabulary of one function of a Boolean and one operation, held by one that has another function
beside them. First the meanings that the interpretation of the larger one gives the function of the
smaller. Then the law at code that calls the function, at code that asks the operation, and at code
that runs a body under a package that answers it. Then each premise of the law. Code that calls the
function which only the larger vocabulary has is not checked in the smaller one: it has a value at
the larger, and ends with a fault at the smaller. And where the larger interpretation gives the
function another meaning, code that calls it has another value.
-/

namespace DemonstrandumTests.Semantics.Over

open Demonstrandum Quod.Datum
open QuodTests.Description.Role (ask outerInHand)

/-- A function of a Boolean. -/
def declared (key : Key) : FunctionDecl := ⟨key, ⟨0, []⟩, [.bool], .bool, false, false⟩

/-- One function, and the operation that the package of the test answers. -/
def small : Vocabulary := ⟨[], [declared key% "test.flip"], [ask], []⟩

/-- The same, with a primitive type and another function beside them. -/
def whole : Vocabulary :=
  ⟨[⟨key% "test.point", false⟩], [declared key% "test.echo", declared key% "test.flip"], [ask], []⟩

theorem held : whole.holds small = true := by decide +kernel

abbrev carrier : Carriers := fun _ => Unit

/-- A function of a Boolean, by what it computes. -/
def function (key : Key) (compute : Bool → Bool) : FunctionMeaning carrier (declared key) :=
  .total fun _ (value, ()) => compute value

/-- The larger interpretation, by what `test.flip` computes. -/
abbrev wholeAt (flip : Bool → Bool) : Interpretation whole where
  checked := by decide +kernel
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  functions := (function _ id, function _ flip, ())
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl

/-- The meaning of the one function of the smaller vocabulary. -/
def flips : FunctionMeanings carrier small.functions := (function _ not, ())

/-- The smaller interpretation. -/
abbrev narrow (flip : Bool → Bool) : Interpretation small :=
  (wholeAt flip).over small (by decide +kernel) flips

theorem has : (wholeAt not).Has small.functions flips := ⟨rfl, trivial⟩

/-- Code that declares the smaller vocabulary, of one value, by its statements. -/
def code (body : List Statement) : Resolved :=
  .mk { vocabulary := small, families := [], interfaces := [], slots := [], packages := [],
        signature := ⟨0, [.bool], .bool, ⟨[ask.key], []⟩⟩, body := .mk body 0 } 0 [] [] [] []

/-- The function of a key at the value. -/
def calling (key : Key) : Resolved := code [.compute .bool (.function key ⟨[], []⟩ [0])]

/-- The operation, and then the function at its answer. -/
def asking : Resolved :=
  code [.op .bool ask.key ⟨[], []⟩ [], .compute .bool (.function key% "test.flip" ⟨[], []⟩ [0])]

/-! ## The meanings at the larger interpretation -/

/-- The larger interpretation gives the functions of the smaller vocabulary meanings, and they are
the ones above. -/
example : ∃ functions, (wholeAt not).Has small.functions functions ∧ functions = flips :=
  have ⟨functions, given⟩ := (wholeAt not).exists_has held
  ⟨functions, given, given.unique has⟩

/-- It gives none to a function that the larger vocabulary does not have. That one holds no
vocabulary with such a function. -/
example : whole.holds { small with functions := [declared key% "test.other"] } = false ∧
    ¬ ∃ functions, (wholeAt not).Has [declared key% "test.other"] functions :=
  ⟨by decide +kernel, fun ⟨_, given, _⟩ => nomatch given⟩

/-! ## The law -/

/-- At all static naturals and values, those that the code does not take among them. -/
example (sizes : List Nat) (values : List (Val carrier)) :
    meaning (wholeAt not) (calling key% "test.flip") sizes values =
      Process.widen held (meaning (narrow not) (calling key% "test.flip") sizes values) :=
  meaning_over held has (statement := false) _ (by decide +kernel) sizes values

/-- So what is computed at the smaller interpretation is said at the larger. -/
example (value : Bool) :
    meaning (wholeAt not) (calling key% "test.flip") [] [.bool value] = pure (.bool !value) :=
  (meaning_over (checked := by decide +kernel) held has (statement := false) _ (by decide +kernel)
    [] _).trans rfl

/-- Code that asks the operation asks the same one at the larger interpretation. -/
example (value : Bool) :
    meaning (wholeAt not) asking [] [.bool value] =
      perform (⟨ask, [], [], by decide +kernel, ()⟩ : Operation (wholeAt not)) >>=
        fun answer : Bool => pure (.bool !answer) := by
  refine (meaning_over (checked := by decide +kernel) held has (statement := false) asking
    (by decide +kernel) [] _).trans ?_
  refine (Process.widen_bind held (perform (⟨ask, [], [], by decide +kernel, ()⟩ :
    Operation (narrow not))) fun answer : Bool => pure (Val.bool !answer)).trans ?_
  exact congrArg (· >>= _) (Process.widen_perform held _)

/-- Code that runs a body under a package that answers the operation. -/
example :
    meaning (wholeAt not) outerInHand [] [] =
      pure (.tuple [.tuple [.bool true, .bool true], .bool false]) := by
  have computed : meaning (narrow not) outerInHand [] [] =
      pure (.tuple [.tuple [.bool true, .bool true], .bool false]) := by kernel_rfl
  exact (meaning_over held has (statement := false) outerInHand (by decide +kernel) [] []).trans
    (congrArg (Process.widen held) computed)

/-! ## The premises -/

/-- **The code is to be checked in the smaller vocabulary.** The function that only the larger one
has gives a value there, and at the smaller the code ends with a fault. -/
example : (calling key% "test.echo").checked small false = false ∧
    meaning (wholeAt not) (calling key% "test.echo") [] [.bool true] ≠
      Process.widen held (meaning (narrow not) (calling key% "test.echo") [] [.bool true]) := by
  refine ⟨by decide +kernel, fun same =>
    exit_ne_pure (I := wholeAt not) .fault (Val.bool (carrier := carrier) true) ?_⟩
  have value : meaning (wholeAt not) (calling key% "test.echo") [] [.bool true] =
    pure (.bool true) := by kernel_rfl
  have stops : meaning (narrow not) (calling key% "test.echo") [] [.bool true] =
    exit .fault >>= fun value => pure value := by kernel_rfl
  have fault := stops.trans (exit_bind .fault _)
  exact (Process.widen_exit held .fault).symm.trans
    ((congrArg (Process.widen held) fault).symm.trans (same.symm.trans value))

/-- **The functions are to have the same meanings.** Where the larger interpretation keeps the value
that the smaller flips, the code gives another value. -/
example : (calling key% "test.flip").checked small false = true ∧
    ¬ (wholeAt id).Has small.functions flips ∧
    meaning (wholeAt id) (calling key% "test.flip") [] [.bool true] ≠
      Process.widen held (meaning (narrow id) (calling key% "test.flip") [] [.bool true]) := by
  have differ : meaning (wholeAt id) (calling key% "test.flip") [] [.bool true] ≠
      Process.widen held (meaning (narrow id) (calling key% "test.flip") [] [.bool true]) := by
    intro same
    have kept : meaning (wholeAt id) (calling key% "test.flip") [] [.bool true] =
      pure (.bool true) := by kernel_rfl
    have flipped : meaning (narrow id) (calling key% "test.flip") [] [.bool true] =
      pure (.bool false) := by kernel_rfl
    have equal : (.bool true : Val carrier) = .bool false := (OracleComp.pure_inj _ _).mp
      (kept.symm.trans (same.trans (congrArg (Process.widen held) flipped)))
    cases equal
  exact ⟨by decide +kernel, fun has => differ (meaning_over held has (statement := false) _
    (by decide +kernel) _ _), differ⟩

end DemonstrandumTests.Semantics.Over
