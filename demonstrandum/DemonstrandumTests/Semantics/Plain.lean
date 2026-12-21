module

import Demonstrandum.Semantics.Plain
import Demonstrandum.Semantics.Spec.Signature
import Quod.Datum.Check.Code
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten

/-!
# The core's functions of Booleans, naturals and equality, applied

At interpretations of a vocabulary that declares nothing, the sum, the product and the
comparison of two naturals, the disjunction and the negation of Booleans, and the comparison of
two values of a type of data answer by their keys, and each answer is an instance of the
function's law. The comparison of data is run at naturals, at sequences of thirty-two positions
below 256, at tuples and at a primitive type, and the law of the comparison gives the answer at
every type. Code that calls each function at its declared types passes the check of code.

The controls: two different values compare false, at a sequence that differs in its last item
only, at a tuple that differs in one part, and at two primitive values; a natural is not below
itself; a value that is not of the type compared, and a call at another number of static
arguments, are faults; and the check of code refuses a call at another number of static
arguments, at an argument of another type, and with a binder of another type than the result.
The check of code refuses the comparison at the type of a handle.
-/

namespace DemonstrandumTests.Semantics.Plain

open Quod.Datum Demonstrandum

/-- An interpretation of the vocabulary that declares nothing, whose primitive values are all
one. -/
def model : Interpretation ⟨[], [], [], []⟩ where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl

/-- An interpretation of the vocabulary that declares nothing, whose primitive values are
naturals: two of them are one value where they are one natural. -/
def numbers : Interpretation ⟨[], [], [], []⟩ where
  checked := by decide +kernel
  carrier := fun _ => Nat
  inhabited := fun _ => ⟨(0 : Nat)⟩
  functions := ()
  equal := fun _ => (inferInstance : DecidableEq Nat)
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl

/-! ## Naturals -/

-- Two and three are five, and their product is six.
example : model.apply Core.natAdd.key ⟨[], []⟩ [.nat 2, .nat 3] = .ok (.nat 5) := by
  kernel_rfl
example : model.apply Core.natMul.key ⟨[], []⟩ [.nat 2, .nat 3] = .ok (.nat 6) := by
  kernel_rfl
example : model.apply Core.natMul.key ⟨[], []⟩ [.nat 0, .nat 7] = .ok (.nat 0) := by
  kernel_rfl

-- Two is below three; three is not below itself, and four is not below three.
example : model.apply Core.natLt.key ⟨[], []⟩ [.nat 2, .nat 3] = .ok (.bool true) := by
  kernel_rfl
example : model.apply Core.natLt.key ⟨[], []⟩ [.nat 3, .nat 3] = .ok (.bool false) := by
  kernel_rfl
example : model.apply Core.natLt.key ⟨[], []⟩ [.nat 4, .nat 3] = .ok (.bool false) := by
  kernel_rfl

-- The controls: a Boolean is no natural, the functions of naturals take no static natural, and
-- the comparison takes two naturals.
example : model.apply Core.natAdd.key ⟨[], []⟩ [.nat 2, .bool true] = .error .fault := by
  kernel_rfl
example : model.apply Core.natAdd.key ⟨[1], []⟩ [.nat 2, .nat 3] = .error .fault := by
  kernel_rfl
example : model.apply Core.natMul.key ⟨[1], []⟩ [.nat 2, .nat 3] = .error .fault := by
  kernel_rfl
example : model.apply Core.natLt.key ⟨[1], []⟩ [.nat 2, .nat 3] = .error .fault := by
  kernel_rfl
example : model.apply Core.natLt.key ⟨[], []⟩ [.nat 2] = .error .fault := by
  kernel_rfl

-- The laws at this interpretation are those runs.
example : model.apply Core.natAdd.key ⟨[], []⟩ [.nat 2, .nat 3] = .ok (.nat 5) :=
  model.apply_natAdd 2 3
example : model.apply Core.natMul.key ⟨[], []⟩ [.nat 2, .nat 3] = .ok (.nat 6) :=
  model.apply_natMul 2 3
example : model.apply Core.natLt.key ⟨[], []⟩ [.nat 3, .nat 3] = .ok (.bool false) :=
  model.apply_natLt 3 3

-- At every interpretation, a natural is not below itself and is below its successor.
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (value : Nat) :
    I.apply Core.natLt.key ⟨[], []⟩ [.nat value, .nat value] = .ok (.bool false) := by
  rw [I.apply_natLt]
  simp
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (value : Nat) :
    I.apply Core.natLt.key ⟨[], []⟩ [.nat value, .nat (value + 1)] = .ok (.bool true) := by
  rw [I.apply_natLt]
  simp

/-! ## Booleans -/

example : model.apply Core.boolOr.key ⟨[], []⟩ [.bool false, .bool false] = .ok (.bool false) :=
  by kernel_rfl
example : model.apply Core.boolOr.key ⟨[], []⟩ [.bool false, .bool true] = .ok (.bool true) := by
  kernel_rfl
example : model.apply Core.boolOr.key ⟨[], []⟩ [.bool true, .bool false] = .ok (.bool true) := by
  kernel_rfl
example : model.apply Core.boolAnd.key ⟨[], []⟩ [.bool true, .bool true] = .ok (.bool true) := by
  kernel_rfl
example : model.apply Core.boolAnd.key ⟨[], []⟩ [.bool true, .bool false] = .ok (.bool false) :=
  by kernel_rfl
example : model.apply Core.boolAnd.key ⟨[], []⟩ [.bool false, .bool true] = .ok (.bool false) :=
  by kernel_rfl
example : model.apply Core.boolNot.key ⟨[], []⟩ [.bool true] = .ok (.bool false) := by
  kernel_rfl
example : model.apply Core.boolNot.key ⟨[], []⟩ [.bool false] = .ok (.bool true) := by
  kernel_rfl

-- The controls: a natural is no Boolean, the functions of Booleans take no static argument, and
-- the negation takes one Boolean.
example : model.apply Core.boolOr.key ⟨[], []⟩ [.bool true, .nat 1] = .error .fault := by
  kernel_rfl
example : model.apply Core.boolOr.key ⟨[], [fun _ => .bool]⟩ [.bool true, .bool false] =
    .error .fault := by
  kernel_rfl
example : model.apply Core.boolNot.key ⟨[1], []⟩ [.bool true] = .error .fault := by
  kernel_rfl
example : model.apply Core.boolNot.key ⟨[], []⟩ [.bool true, .bool true] = .error .fault := by
  kernel_rfl

-- The laws at this interpretation are those runs.
example : model.apply Core.boolOr.key ⟨[], []⟩ [.bool false, .bool true] = .ok (.bool true) :=
  model.apply_boolOr false true
example : model.apply Core.boolAnd.key ⟨[], []⟩ [.bool true, .bool false] = .ok (.bool false) :=
  model.apply_boolAnd true false
example : model.apply Core.boolNot.key ⟨[], []⟩ [.bool true] = .ok (.bool false) :=
  model.apply_boolNot true

/-! ## Two byte strings as one -/

-- The bytes of the first, then the bytes of the second; an empty string adds nothing.
example : model.apply Core.bytesConcat.key ⟨[], []⟩ [.bytes ⟨#[1, 7]⟩, .bytes ⟨#[0]⟩] =
    .ok (.bytes ⟨#[1, 7, 0]⟩) := by
  kernel_rfl
example : model.apply Core.bytesConcat.key ⟨[], []⟩ [.bytes ⟨#[]⟩, .bytes ⟨#[5]⟩] =
    .ok (.bytes ⟨#[5]⟩) := by
  kernel_rfl

-- The controls: a natural is no byte string, and the join takes no static argument.
example : model.apply Core.bytesConcat.key ⟨[], []⟩ [.bytes ⟨#[1]⟩, .nat 1] = .error .fault := by
  kernel_rfl
example : model.apply Core.bytesConcat.key ⟨[1], []⟩ [.bytes ⟨#[1]⟩, .bytes ⟨#[0]⟩] =
    .error .fault := by
  kernel_rfl

-- The law at this interpretation is that run.
example : model.apply Core.bytesConcat.key ⟨[], []⟩ [.bytes ⟨#[1, 7]⟩, .bytes ⟨#[0]⟩] =
    .ok (.bytes ⟨([1, 7] ++ [0] : List UInt8).toArray⟩) :=
  model.apply_bytesConcat ⟨#[1, 7]⟩ ⟨#[0]⟩

/-! ## The comparison of data -/

-- Seven is seven and is not eight.
example : model.apply Core.dataEq.key ⟨[], [fun _ => .nat]⟩ [.nat 7, .nat 7] =
    .ok (.bool true) := by
  kernel_rfl
example : model.apply Core.dataEq.key ⟨[], [fun _ => .nat]⟩ [.nat 7, .nat 8] =
    .ok (.bool false) := by
  kernel_rfl

/-- Thirty-two positions below 256: a digest of thirty-two bytes. -/
def digest : GroundTy := .sequence 32 fun _ => .bounded 256

/-- A digest whose first thirty-one items are their positions, and whose last item is given. -/
def digestEnding (last : Nat) : Val model.carrier :=
  .sequence (((List.range 31).map Val.nat ++ [Val.nat last]).toArray)

-- Two digests that are one value compare true, and two that differ in the last item only
-- compare false.
example : model.apply Core.dataEq.key ⟨[], [fun _ => digest]⟩
    [digestEnding 31, digestEnding 31] = .ok (.bool true) := by
  kernel_rfl
example : model.apply Core.dataEq.key ⟨[], [fun _ => digest]⟩
    [digestEnding 31, digestEnding 200] = .ok (.bool false) := by
  kernel_rfl

-- The control: an item at 256 is no position below 256, so the sequence is no digest.
example : model.apply Core.dataEq.key ⟨[], [fun _ => digest]⟩
    [digestEnding 31, digestEnding 256] = .error .fault := by
  kernel_rfl

/-- A tuple of a natural, a Boolean and a position below three. -/
def triple : GroundTy := .tuple [.nat, .bool, .bounded 3]

example : model.apply Core.dataEq.key ⟨[], [fun _ => triple]⟩
    [.tuple [.nat 1, .bool true, .nat 2], .tuple [.nat 1, .bool true, .nat 2]] =
      .ok (.bool true) := by
  kernel_rfl
example : model.apply Core.dataEq.key ⟨[], [fun _ => triple]⟩
    [.tuple [.nat 1, .bool true, .nat 2], .tuple [.nat 1, .bool false, .nat 2]] =
      .ok (.bool false) := by
  kernel_rfl

-- At a primitive type the interpretation's equality decides: two naturals of the carrier.
example : numbers.apply Core.dataEq.key ⟨[], [fun _ => .primitive key% "number"]⟩
    [.primitive key% "number" (3 : Nat), .primitive key% "number" (3 : Nat)] =
      .ok (.bool true) := by
  kernel_rfl
example : numbers.apply Core.dataEq.key ⟨[], [fun _ => .primitive key% "number"]⟩
    [.primitive key% "number" (3 : Nat), .primitive key% "number" (4 : Nat)] =
      .ok (.bool false) := by
  kernel_rfl

-- The controls: the comparison takes one type, and the values are of it.
example : model.apply Core.dataEq.key ⟨[], []⟩ [.nat 7, .nat 7] = .error .fault := by
  kernel_rfl
example : model.apply Core.dataEq.key ⟨[], [fun _ => .nat, fun _ => .nat]⟩ [.nat 7, .nat 7] =
    .error .fault := by
  kernel_rfl
example : model.apply Core.dataEq.key ⟨[], [fun _ => .nat]⟩ [.nat 7, .bool true] =
    .error .fault := by
  kernel_rfl

-- The law at this interpretation is those runs: a typed digest is compared as the function of
-- its positions that it is.
example : model.apply Core.dataEq.key ⟨[], [fun _ => .nat]⟩ [.nat 7, .nat 8] =
    .ok (.bool false) :=
  model.apply_dataEq .nat (7 : Nat) (8 : Nat)
example (first second : El model.carrier digest) :
    model.apply Core.dataEq.key ⟨[], [fun _ => digest]⟩
        [encode model.carrier digest first, encode model.carrier digest second] =
      .ok (.bool true) ↔ first = second :=
  model.apply_dataEq_iff digest first second

-- At every interpretation and type, a value compares true with itself and false with any
-- other value.
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (type : GroundTy)
    (value : El I.carrier type) :
    I.apply Core.dataEq.key ⟨[], [fun _ => type]⟩
      [encode I.carrier type value, encode I.carrier type value] = .ok (.bool true) :=
  (I.apply_dataEq_iff type value value).mpr rfl
example {vocabulary : Vocabulary} (I : Interpretation vocabulary) (type : GroundTy)
    (first second : El I.carrier type) (different : first ≠ second) :
    I.apply Core.dataEq.key ⟨[], [fun _ => type]⟩
      [encode I.carrier type first, encode I.carrier type second] = .ok (.bool false) := by
  rw [I.apply_dataEq]
  simp [different]

/-! ## The check of code

A definition over no declaration but the core's calls each function at its declared types.
The comparison of data is called at a family that is a sequence whose length is a natural
parameter of the definition. -/

/-- A definition over no declaration but the core's: its parameters, its result, its body,
whose last value is its result, and its number of natural parameters. -/
def over (parameters : List Ty) (result : Ty) (statements : List Statement)
    (naturals : Nat := 0) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨naturals, parameters, result, ⟨[], []⟩⟩
  body := .mk statements 0

/-- A call of a function of no static argument on the two parameters, in their order. -/
def onTwo (key : Key) (result : Ty) : Statement :=
  .compute result (.function key ⟨[], []⟩ [1, 0])

example : (over [.nat, .nat] .nat [onTwo Core.natAdd.key .nat]).check = .ok () := by
  decide +kernel
example : (over [.nat, .nat] .nat [onTwo Core.natMul.key .nat]).check = .ok () := by
  decide +kernel
example : (over [.nat, .nat] .bool [onTwo Core.natLt.key .bool]).check = .ok () := by
  decide +kernel
example : (over [.bool, .bool] .bool [onTwo Core.boolOr.key .bool]).check = .ok () := by
  decide +kernel
example : (over [.bool] .bool
    [.compute .bool (.function Core.boolNot.key ⟨[], []⟩ [0])]).check = .ok () := by
  decide +kernel

-- The controls: a static natural that none of them declares, an argument of another type, and
-- a binder of another type than the result.
example : (over [.nat, .nat] .nat
    [.compute .nat (.function Core.natAdd.key ⟨[.literal 1], []⟩ [1, 0])]).check =
      .error (.scope "static naturals") := by
  decide +kernel
example : (over [.nat, .bool] .nat [onTwo Core.natMul.key .nat]).check =
    .error (.type "arguments") := by
  decide +kernel
example : (over [.nat, .nat] .nat [onTwo Core.natLt.key .nat]).check =
    .error (.type "result") := by
  decide +kernel
example : (over [.bool, .nat] .bool [onTwo Core.natLt.key .bool]).check =
    .error (.type "arguments") := by
  decide +kernel
example : (over [.bool, .nat] .bool [onTwo Core.boolOr.key .bool]).check =
    .error (.type "arguments") := by
  decide +kernel
example : (over [.nat] .bool
    [.compute .bool (.function Core.boolNot.key ⟨[], []⟩ [0])]).check =
      .error (.type "arguments") := by
  decide +kernel

/-- Sequences of positions below 256 whose length is the definition's natural parameter. -/
def bytesOf : Ty := .sequence (.bounded (.literal 256)) (.parameter 0)

/-- The comparison of two values at a family. -/
def compare (family : Ty) : Statement :=
  .compute .bool (.function Core.dataEq.key ⟨[], [family]⟩ [1, 0])

example : (over [bytesOf, bytesOf] .bool [compare bytesOf] 1).check = .ok () := by
  decide +kernel
example : (over [.tuple [.nat, .bool], .tuple [.nat, .bool]] .bool
    [compare (.tuple [.nat, .bool])]).check = .ok () := by
  decide +kernel

-- The controls: no family, a family of another type than the arguments, and two values of two
-- types.
example : (over [bytesOf, bytesOf] .bool
    [.compute .bool (.function Core.dataEq.key ⟨[], []⟩ [1, 0])] 1).check =
      .error (.scope "static families") := by
  decide +kernel
example : (over [bytesOf, bytesOf] .bool [compare .nat] 1).check =
    .error (.type "arguments") := by
  decide +kernel
example : (over [bytesOf, .nat] .bool [compare bytesOf] 1).check =
    .error (.type "arguments") := by
  decide +kernel

/-! ## No code compares two handles

The type that the comparison is called at is of data. At a vocabulary with a kind of oracle
message, a call at the type of a handle of the kind, alone or inside a tuple, is refused by the
check of code. -/

/-- Booleans, as many as a natural says, read by a function of the vocabulary. -/
def word : KindDecl :=
  ⟨key% "word", ⟨1, []⟩, .sequence .bool (.parameter 0), .bounded (.parameter 0), .bool,
    key% "word.at", ⟨[.parameter 0], []⟩⟩

/-- The item of a word at a position. -/
def wordAt : FunctionDecl :=
  ⟨key% "word.at", ⟨1, []⟩, [.sequence .bool (.parameter 0), .bounded (.parameter 0)], .bool,
    false, false⟩

/-- A handle of a word of two Booleans. -/
def aWord : Ty := .handle key% "word" [.literal 2] []

/-- A definition at the vocabulary of words. -/
def overWords (parameters : List Ty) (statements : List Statement) : Def :=
  { over parameters .bool statements with vocabulary := ⟨[], [wordAt], [], [word]⟩ }

example : (overWords [aWord, aWord] [compare aWord]).check =
    .error (.type "static family") := by
  decide +kernel
example : (overWords [.tuple [aWord, .bool], .tuple [aWord, .bool]]
    [compare (.tuple [aWord, .bool])]).check = .error (.type "static family") := by
  decide +kernel

-- The control: beside a handle that it does not read, the comparison of two naturals passes.
example : (overWords [aWord, .nat, .nat] [compare .nat]).check = .ok () := by
  decide +kernel

end DemonstrandumTests.Semantics.Plain
