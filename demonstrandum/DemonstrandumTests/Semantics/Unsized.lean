module

import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.Unsized.Decides
import DemonstrandumTests.Support.KernelCases
import DemonstrandumTests.Support.Unwritten
meta import Demonstrandum.Semantics.Unsized.Code
meta import Quod.Cli.Rules.Code

/-!
# Typed code without lengths

A definition that turns round each truth value of a sequence, and one that rejects where one of them
is false. Each is written as typed code too, and evaluation says that the two are the same. What the
typed code computes is a function on sequences without their lengths, by `rfl`, and the definition
means this function at every length. The function reads a sequence that everyone holds with some
value past its end, and a sequence that has a value at every natural as it is; no sequence is read
that has another value at a place below the length. A third definition has the forms that these two
have not: bytes, a bound, a truth value that is written out, a function at a size, and an equality
of tuples. A fourth has the functions of truth values of the core, which no interpretation is asked
for.

Then what is refused: a definition with another size, place or key, a function that is not the one
of the interpretation, a branch that is no check, and a definition that reads past the end of a
sequence or calls a function that nothing declares. The last two are their typed code, and the check
does not pass them.
-/

namespace DemonstrandumTests.Semantics.Unsized

open Quod.Datum Demonstrandum Demonstrandum.Unsized

/-! ## Sizes -/

example (d : Nat) : ((Size.parameter 0).add (.literal 1)).tidy [d] [] = d + 1 := rfl
example (d : Nat) : ((Size.literal 1).add (.parameter 0)).tidy [d] [] = d + 1 := rfl
example (n i j : Nat) : (Size.two (.index 1)).tidy [n] [i, j] = 2 ^ j := rfl
example (d i m : Nat) : ((Size.parameter 0).mul (.parameter 1)).tidy [d, i, m] [] = d * i := rfl
example (d i m : Nat) :
    (((Size.parameter 0).add (.parameter 1)).add (.literal 1)).tidy [d, i, m] [] = d + i + 1 := rfl
example (d : Nat) : ((Size.literal 3).mul (.two (.parameter 0))).tidy [d] [] = 3 * 2 ^ d := rfl
/-- A factor of two beside a power of two stands in the exponent, however the size is written. -/
example (d : Nat) : (Size.two ((Size.parameter 0).add (.literal 1))).tidy [d] [] = 2 ^ (d + 1) :=
  rfl
example (d : Nat) : ((Size.literal 2).mul (.two (.parameter 0))).tidy [d] [] = 2 ^ (d + 1) := rfl
example (d : Nat) : ((Size.literal 12).mul (.two (.parameter 0))).tidy [d] [] = 3 * 2 ^ (d + 2) :=
  rfl
example (d m : Nat) : ((Size.parameter 1).mul (.two ((Size.parameter 0).add (.literal 1)))).tidy
    [d, m] [] = m * 2 ^ (d + 1) := rfl
/-- With no power beside it, it stands before its product. -/
example (d : Nat) : ((Size.literal 2).mul (.parameter 0)).tidy [d] [] = 2 * d := rfl
/-- So the size `2 ^ n` of a definition that is called at `2 * w + 1` is the size `2 ^ (2 * w + 1)`
of its caller. -/
example (w : Nat) :
    let length := (Size.literal 2 |>.mul (.parameter 0)).add (.literal 1)
    (Size.two (.parameter 0)).tidy [length.tidy [w] []] [] = (Size.two length).tidy [w] [] := rfl
example (d : Nat) : (Ty.sequence .bool (.add (.parameter 0) (.literal 1))).tidy [d] [] [] =
    .sequence (d + 1) fun _ => .bool := rfl
example (d : Nat) : (Ty.bounded (.two (.parameter 0))).tidy [d] [] [] = .bounded (2 ^ d) := rfl

/-! ## A vocabulary of two functions -/

def negation : FunctionDecl := ⟨key% "not", ⟨0, []⟩, [.bool], .bool, false, false⟩

/-- Whether a natural is below the size that the function is called at. -/
def limit : FunctionDecl := ⟨key% "below", ⟨1, []⟩, [.nat], .bool, false, false⟩

def vocabulary : Vocabulary := ⟨[], [negation, limit], [], []⟩

def model : Interpretation vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ⟨.total fun _ values => !values.1,
    .total fun inputs values => decide ((show Nat from values.1) < inputs.naturals.getD 0 0), ()⟩
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

def primitives : List Primitive := [⟨key% "not", [.bool], .bool⟩, ⟨key% "below", [.nat], .bool⟩]

/-- Whether a natural is below the first of the sizes. -/
def below (sizes : List Nat) (value : Nat) : Bool := decide (value < sizes.getD 0 0)

def functions : Primitive.Values model.carrier primitives :=
  (fun _ values => !values.1, fun sizes values => below sizes values.1, ())

theorem interprets : Interprets model primitives functions := by
  refine ⟨?_, ?_, trivial⟩
  · rintro (_ | _) _ _ ⟨_, _, rfl, rfl, rfl⟩
    · exact .inl ⟨_, rfl, rfl⟩
    · exact .inr rfl
  · rintro (_ | ⟨_, _ | _⟩) _ _ ⟨_, _, rfl, rfl, rfl⟩
    · exact .inr rfl
    · exact .inl ⟨_, rfl, rfl⟩
    · exact .inr rfl

/-- **Another function at a declared key is refused**: the negation is not the identity. -/
example : ¬ Interprets model [⟨key% "not", [.bool], .bool⟩]
    (fun _ values => (show Bool from values.1), ()) := by
  rintro ⟨here, -⟩
  rcases here [] [.bool true] (true, ()) ⟨_, _, rfl, rfl, rfl⟩ with ⟨value, gives, is⟩ | fault
  · have same : Val.bool false = value := Except.ok.inj gives
    exact Bool.noConfusion (Val.bool.inj (same.trans is))
  · exact nomatch (show (Except.ok (Val.bool false) : Except Ending (Val model.carrier)) =
      .error .fault from fault)

/-! ## A function of a sequence -/

/-- A definition `turned<n>(values)` with a loop of `bound` rounds, which calls a function `key` at
the value `read` of the round: at `n`, at the negation and at the item it turns each value round. -/
def turnedWith (bound : Size) (key : Key) (read : Nat) : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence .bool (.parameter 0)], .sequence .bool (.parameter 0), ⟨[], []⟩⟩
  body := .mk [
    .compute (.tuple []) (.tuple []),
    .loop (.tuple [.tuple [], .sequence .bool (.parameter 0)]) bound (.tuple []) 0 [1] .bool (.mk [
      .compute .bool (.function key ⟨[], []⟩ [read]),
      .compute (.tuple [.tuple [], .bool]) (.tuple [1, 0])] 0),
    .compute (.sequence .bool (.parameter 0)) (.project 0 1)] 0

/-- A definition that calls nothing. -/
def alone (code : Def) : Resolved := .mk code 0 [] [] [] []

def turned : Resolved := alone (turnedWith (.parameter 0) key% "not" 1)

/-- The same as typed code. -/
def turnedTyped : Function primitives where
  parameters := [.sequence .bool]
  result := .sequence .bool
  body :=
    .compute (.tuple (.at [] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.function (.at 0 rfl) [] (.at [1] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 1 rfl)) <|
    .result (.at 0 rfl)

/-- What the typed code computes, on a sequence without its length. -/
example (n : Nat) (values : Nat → Bool) :
    turnedTyped.value functions model.equal [n] (values, ()) = fun place => !values place := rfl

/-- **The definition means that function**, at every length: here of a sequence that has more values
than are in scope of it, which the function reads as it is. -/
example (n : Nat) (values : Nat → Bool) :
    meaning model turned [n]
        [encode model.carrier (.sequence n fun _ => .bool) fun place => values place] =
      pure (encode model.carrier (.sequence n fun _ => .bool) fun place => !values place) :=
  Function.meaning_eq (part := vocabulary) (by decide +kernel) interprets
    (function := turnedTyped) (program := turned) (by decide +kernel) (statement := false)
    (by decide +kernel) [n] rfl (fun place => values place, ()) (missing := fun _ => ())
    (known := (values, ())) (.loose rfl .nil)

/-- Of a typed sequence it reads the sequence with some value past its end. -/
example (n : Nat) (values : Fin n → Bool) :
    meaning model turned [n] [encode model.carrier (.sequence n fun _ => .bool) values] =
      pure (encode model.carrier (.sequence n fun _ => .bool) fun place => !values place) := by
  refine (Function.meaning_eq (part := vocabulary) (by decide +kernel) interprets
    (function := turnedTyped) (program := turned) (by decide +kernel) (statement := false)
    (by decide +kernel) [n] rfl (values, ()) (missing := fun _ => ()) (.typed .nil)).trans ?_
  refine congrArg (fun items => pure (encode model.carrier (.sequence n fun _ => .bool) items))
    (funext fun place => ?_)
  exact congrArg (!·) (dite_eq_left place.isLt)

/-- **What is read of a sequence is what stands there**: of the one value `true` no sequence is read
that has another value first. -/
example (values : Nat → Bool) (written : Shape.Written (carrier := model.carrier) (fun _ => ())
    [.sequence .bool] [.sequence 1 fun _ => .bool] (fun _ => true, ()) (values, ())) :
    values 0 = true := by
  obtain ⟨_, _, same, ⟨_, here, each⟩, _⟩ := written.are ⟨fun _ => trivial, trivial⟩
  obtain rfl := (List.cons.inj same).1
  obtain rfl := Val.sequence.inj here
  exact (Val.bool.inj (each 0 (by decide))).symm

/-- With another number of rounds, another function or another value it is not the typed code. -/
example : turnedTyped.is turned = true ∧
    turnedTyped.is (alone (turnedWith (.literal 2) key% "not" 1)) = false ∧
    turnedTyped.is (alone (turnedWith (.parameter 0) key% "same" 1)) = false ∧
    turnedTyped.is (alone (turnedWith (.parameter 0) key% "not" 0)) = false := by decide +kernel

/-! ## The other forms -/

/-- A definition `described<n>(name, first, second, count)`: the name, whether the name with the one
position is the name with the other, a truth value that is written out, and whether the count is
below `n`. -/
def described : Resolved := alone {
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.bytes, .bounded (.two (.parameter 0)), .bounded (.two (.parameter 0)), .nat],
    .tuple [.bytes, .bool, .bool, .bool], ⟨[], []⟩⟩
  body := .mk [
    .compute (.tuple [.bytes, .bounded (.two (.parameter 0))]) (.tuple [3, 2]),
    .compute (.tuple [.bytes, .bounded (.two (.parameter 0))]) (.tuple [4, 2]),
    .compute .bool (.function Core.dataEq.key
      ⟨[], [.tuple [.bytes, .bounded (.two (.parameter 0))]]⟩ [1, 0]),
    .compute .bool (.boolean true),
    .compute .bool (.function key% "below" ⟨[.parameter 0], []⟩ [4]),
    .compute (.tuple [.bytes, .bool, .bool, .bool]) (.tuple [8, 2, 1, 0])] 0 }

def describedTyped : Function primitives where
  parameters := [.bytes, .nat, .nat, .nat]
  result := .tuple [.bytes, .bool, .bool, .bool]
  body :=
    .compute (.tuple (.at [3, 2] rfl)) <|
    .compute (.tuple (.at [4, 2] rfl)) <|
    .compute (.equal (.pair .bytes (.pair .nat .unit)) (.at 1 rfl) (.at 0 rfl)) <|
    .compute (.boolean true) <|
    .compute (.function (.at 1 rfl) [.parameter 0] (.at [4] rfl)) <|
    .compute (.tuple (.at [8, 2, 1, 0] rfl)) <|
    .result (.at 0 rfl)

/-- What it computes. -/
example (n : Nat) (name : ByteArray) (first second count : Nat) :
    describedTyped.value functions model.equal [n] (name, first, second, count, ()) =
      (name, decide ((name, first, ()) = (name, second, ())), true, below [n] count, ()) := rfl

/-- **The definition means that**, at every bound, for positions below it. -/
example (n : Nat) (name : ByteArray) (first second : Fin (2 ^ n)) (count : Nat) :
    meaning model described [n] [.bytes name, .nat first, .nat second, .nat count] =
      pure (.tuple [.bytes name, .bool (decide ((name, first.val, ()) = (name, second.val, ()))),
        .bool true, .bool (below [n] count)]) :=
  Function.meaning_eq (part := vocabulary) (by decide +kernel) interprets
    (function := describedTyped) (program := described) (by decide +kernel) (statement := false)
    (by decide +kernel) [n] rfl (name, first, second, count, ()) (missing := fun _ => ())
    (.typed (.typed (.typed (.typed .nil))))

/-! ## Functions of truth values -/

/-- A definition `one_of(first, second)`: `joined` of the two, and not that both hold. With "or" for
`joined` it is whether one of the two holds alone. -/
def oneOfWith (joined : Key) : Resolved := alone {
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .bool], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute .bool (.function joined ⟨[], []⟩ [1, 0]),
    .compute .bool (.function Core.boolAnd.key ⟨[], []⟩ [2, 1]),
    .compute .bool (.function Core.boolNot.key ⟨[], []⟩ [0]),
    .compute .bool (.function Core.boolAnd.key ⟨[], []⟩ [2, 0])] 0 }

/-- The same as typed code. Its table of a unit's functions is empty. -/
def oneOfTyped : Function [] where
  parameters := [.bool, .bool]
  result := .bool
  body :=
    .compute (.truth (.at 0 rfl) (.at [1, 0] rfl)) <|
    .compute (.truth (.at 1 rfl) (.at [2, 1] rfl)) <|
    .compute (.truth (.at 2 rfl) (.at [0] rfl)) <|
    .compute (.truth (.at 1 rfl) (.at [2, 0] rfl)) <|
    .result (.at 0 rfl)

/-- The functions of an empty table. -/
def noFunctions : Primitive.Values model.carrier [] := ()

/-- What it computes is by the operators of Lean. -/
example (first second : Bool) :
    oneOfTyped.value noFunctions model.equal [] (first, second, ()) =
      ((first || second) && !(first && second)) := rfl

/-- **The definition means that**, and no function of the interpretation is asked for. So it says
whether the two are different. -/
example (first second : Bool) :
    meaning model (oneOfWith Core.boolOr.key) [] [.bool first, .bool second] =
      pure (.bool (first != second)) := by
  refine (Function.meaning_eq (part := vocabulary) (by decide +kernel) (functions := noFunctions)
    trivial (function := oneOfTyped) (program := oneOfWith Core.boolOr.key) (by decide +kernel)
    (statement := false) (by decide +kernel) [] rfl (first, second, ()) (missing := fun _ => ())
    (.typed (.typed .nil))).trans ?_
  cases first <;> cases second <;> rfl

/-- **With another of these functions it is other code**, which says something else: that the two
both hold and do not. -/
example : oneOfTyped.is (oneOfWith Core.boolOr.key) = true ∧
    oneOfTyped.is (oneOfWith Core.boolAnd.key) = false := by decide +kernel

example : meaning model (oneOfWith Core.boolAnd.key) [] [.bool true, .bool false] =
    pure (.bool false) := by kernel_cases

-- The printer knows the three by their places, which are those of typed code.
#guard Quod.Cli.Rules.truthFunctions = truths.map (·.key)

/-- What is read of a typed sequence of truth values, or of bytes, is its items, and past its end
what stands there for the shape. -/
example (n : Nat) (values : Fin n → Bool) (names : Fin n → ByteArray) :
    (Shape.sequence .bool).loosen (carrier := model.carrier) (fun _ => ())
        (.sequence n fun _ => .bool) values = nth values ∧
      (Shape.sequence .bytes).loosen (carrier := model.carrier) (fun _ => ())
        (.sequence n fun _ => .bytes) names = nth names := ⟨rfl, rfl⟩

/-! ## Code that reads past the end -/

/-- A definition `past(values)` of a sequence of one value: the value after `before` others, where
the type says that none comes after it. -/
def past (before : Nat) : Resolved := alone {
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.sequence .bool (.literal 1)], .bool, ⟨[], []⟩⟩
  body := .mk [.compute .bool
    (.function Core.sequenceGet.key ⟨[.literal before, .literal 0], [.bool]⟩ [0])] 0 }

def pastTyped (before : Nat) : Function primitives :=
  ⟨[.sequence .bool], .bool,
    .compute (.get (.literal before) (.literal 0) (.at 0 rfl)) <| .result (.at 0 rfl)⟩

/-- **The theorem asks for the check of the definition**: after one other value the definition is
the typed code, whose function has a value there, the check does not pass it, and what it means is a
fault. After none it is read, and the check passes the same definition. -/
example : (pastTyped 1).is (past 1) = true ∧ (past 1).checked vocabulary false = false ∧
    (pastTyped 0).is (past 0) = true ∧ (past 0).checked vocabulary false = true := by
  decide +kernel

example (values : Nat → Bool) :
    (pastTyped 1).value functions model.equal [] (values, ()) = values 1 := rfl

example : meaning model (past 1) [] [.sequence #[.bool true]] = exit .fault := by kernel_cases

example (value : Bool) :
    meaning model (past 0) [] [.sequence #[.bool value]] = pure (.bool value) := by kernel_cases

/-! ## Code that calls what nothing declares -/

/-- A definition `called(value)` that calls a function that the vocabulary does not declare. -/
def undeclared : Resolved := alone {
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool], .bool, ⟨[], []⟩⟩
  body := .mk [.compute .bool (.function key% "same" ⟨[], []⟩ [0])] 0 }

def undeclaredTyped : Function [⟨key% "same", [.bool], .bool⟩] :=
  ⟨[.bool], .bool, .compute (.function (.at 0 rfl) [] (.at [0] rfl)) <| .result (.at 0 rfl)⟩

/-- **Each function stands at a key that is not declared**, for a call of it is a fault. So the
check is asked: the definition is its typed code, the check does not pass it, and what it means is
no value. -/
example (function : Bool → Bool) : Interprets model [⟨key% "same", [.bool], .bool⟩]
    (fun _ values => function values.1, ()) := ⟨fun _ _ _ _ => .inr rfl, trivial⟩

example : undeclaredTyped.is undeclared = true ∧ undeclared.checked vocabulary false = false := by
  decide +kernel

example (value : Bool) : meaning model undeclared [] [.bool value] = exit .fault := by kernel_cases

/-! ## A decision -/

/-- A definition `all<n>(values)` that goes over the values and rejects at one that is false, with a
check that reads the value `read` of the round. -/
def allWith (read : Nat) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence .bool (.parameter 0)], .nat, ⟨[], []⟩⟩
  body := .mk [
    .compute (.tuple []) (.tuple []),
    .loop (.tuple [.tuple [], .sequence (.tuple []) (.parameter 0)]) (.parameter 0) (.tuple []) 0
      [1] (.tuple []) (.mk [
        .branch (.tuple []) .boolean read [
          .mk [.exit .reject, .branch (.tuple []) .variant 0 []] 0,
          .mk [.compute (.tuple []) (.tuple [])] 0],
        .compute (.tuple [.tuple [], .tuple []]) (.tuple [1, 0])] 0),
    .compute .nat (.natural (.literal 7))] 0

/-- The same as typed code. -/
def allTyped : Judgement primitives where
  parameters := [.sequence .bool]
  result := .nat
  body :=
    .compute (.tuple (.at [] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.demand (.at 1 rfl) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.natural 7) <|
    .result (.at 0 rfl)

/-- What it gives: a value where each value of the sequence is true, and none otherwise. -/
def all (n : Nat) (values : Nat → Bool) : Option Nat :=
  (passAt (fun place _ => if values place = true then some () else none) () n).bind fun _ => some 7

example (n : Nat) (values : Nat → Bool) :
    allTyped.value functions model.equal [n] (values, ()) = all n values := rfl

example : all 2 (fun _ => true) = some 7 ∧ all 2 (· = 0) = none := by decide

/-- **The definition gives that value or rejects**, at every length. -/
example (n : Nat) (values : Fin n → Bool) :
    meaning model (alone (allWith 1)) [n]
        [encode model.carrier (.sequence n fun _ => .bool) values] =
      orReject ((all n fun place => if below : place < n then values ⟨place, below⟩ else false).map
        .nat) :=
  Judgement.meaning_eq (part := vocabulary) (by decide +kernel) interprets (fun _ => ())
    (judgement := allTyped) (program := alone (allWith 1)) (by decide +kernel)
    (statement := false) (by decide +kernel) [n] rfl (values, ())

/-- The same function without a loop. The two are equal by a proof, and not by evaluation. -/
def allAtOnce (n : Nat) (values : Nat → Bool) : Option Nat :=
  if (List.range n).all values = true then some 7 else none

theorem all_eq (n : Nat) (values : Nat → Bool) : all n values = allAtOnce n values := by
  have rounds : ∀ count, passAt (fun place _ => if values place = true then some () else none) ()
      count = if (List.range count).all values = true then some () else none := by
    intro count
    induction count with
    | zero => rfl
    | succ count before =>
      rw [passAt, before, List.range_succ, List.all_append, List.all_cons, List.all_nil]
      cases (List.range count).all values <;> cases values count <;> rfl
  rw [all, rounds, allAtOnce]
  cases (List.range n).all values <;> rfl

/-- A decision that asks `all` three times in a loop, and then checks that one value more is
false. -/
def askedTyped : Judgement primitives where
  parameters := [.sequence .bool, .bool]
  result := .nat
  body :=
    .compute (.tuple (.at [] rfl)) <|
    .loop (.literal 3) (.at 0 rfl) .none
      (.ask allTyped.body [.parameter 0] (.at [3] rfl) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [2, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.function (.at 0 rfl) [] (.at [2] rfl)) <|
    .demand (.at 0 rfl) <|
    .compute (.natural 9) <|
    .result (.at 0 rfl)

def asked (n : Nat) (values : Nat → Bool) (last : Bool) : Option Nat :=
  (passAt (fun _ state => (allAtOnce n values).bind fun _ => some state) () 3).bind fun _ =>
    if (!last) = true then some 9 else none

/-- **The value of a decision from the values of what it asks**: a step for the loop, one for the
decision that is asked and one for the check, and the equation of what is asked in its place. -/
example (n : Nat) (values : Nat → Bool) (last : Bool) :
    askedTyped.value functions model.equal [n] (values, last, ()) = asked n values last :=
  loop_eq rfl rfl rfl rfl (fun _ _ => ask_eq rfl rfl (all_eq n values) fun _ => rfl)
    fun _ => demand_eq rfl rfl rfl rfl

/-- It rejects where one of the values is false, and where the last is true. -/
example : asked 2 (fun _ => true) false = some 9 ∧ asked 2 (· = 0) false = none ∧
    asked 2 (fun _ => true) true = none := by decide

/-- **A check is a branch whose first arm rejects.** With its arms exchanged, or with an arm that
stops, a branch is none. -/
example :
    checkOf (.branch (.tuple []) .boolean 3
      [.mk [.exit .reject] 0, .mk [.compute (.tuple []) (.tuple [])] 0]) = some 3 ∧
    checkOf (.branch (.tuple []) .boolean 3
      [.mk [.compute (.tuple []) (.tuple [])] 0, .mk [.exit .reject] 0]) = none ∧
    checkOf (.branch (.tuple []) .boolean 3
      [.mk [.exit .stop] 0, .mk [.compute (.tuple []) (.tuple [])] 0]) = none := ⟨rfl, rfl, rfl⟩

/-- A check of the state in place of the value is not the typed code. -/
example : allTyped.is (alone (allWith 1)) = true ∧ allTyped.is (alone (allWith 0)) = false := by
  decide +kernel

end DemonstrandumTests.Semantics.Unsized
