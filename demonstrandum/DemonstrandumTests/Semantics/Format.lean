module

meta import Demonstrandum.Semantics.Spec.Format
meta import Quod.Datum.Bytes
import Demonstrandum.Semantics.Format
import DemonstrandumTests.KernelRfl

/-! The core functions of the formats and of a coin from bytes, called as the interpreter calls
them: by their keys, on written values. The formats of the primitive types are real ones: a
value of the one carrier is one byte, which depends on the profile, and the formats read back
what they write, so the law of the formats holds at a type that holds them. -/

namespace DemonstrandumTests.Semantics.Format

open Demonstrandum Quod.Datum

/-- A trit as a byte at a profile: itself at profile zero, three more at every other. -/
def tritByte (profile : Nat) (value : Fin 3) : UInt8 :=
  (value.val + if profile = 0 then 0 else 3).toUInt8

/-- The trit that a byte is at a profile, if it is one. -/
def tritOfByte (profile : Nat) (byte : UInt8) : Option (Fin 3) :=
  let shift := if profile = 0 then 0 else 3
  if inside : shift ≤ byte.toNat ∧ byte.toNat - shift < 3 then some ⟨byte.toNat - shift, inside.2⟩
  else none

/-- The formats of trits: one byte, read only where it is a trit at the profile. A coin of a
trit is a byte below three. -/
def formats : Formats (fun _ => Fin 3) where
  write profile _ value := ⟨#[tritByte profile value]⟩
  read profile _ bytes :=
    match bytes.data.toList with
    | byte :: rest => (tritOfByte profile byte).map fun value => (value, ⟨rest.toArray⟩)
    | [] => none
  coin _ bytes :=
    match bytes.data.toList with
    | byte :: rest => (tritOfByte 0 byte).map fun value => (value, ⟨rest.toArray⟩)
    | [] => none

/-- Two primitive types: trits, which can be drawn, and words, which cannot. -/
def vocabulary : Vocabulary := ⟨[⟨key% "trit", true⟩, ⟨key% "word", false⟩], [], [], []⟩

/-- An interpretation with the formats of trits at both primitive types. -/
def interpretation : Interpretation vocabulary where
  checked := rfl
  carrier := fun _ => Fin 3
  inhabited := fun _ => ⟨0⟩
  functions := ()
  formats := formats

/-- A write at a profile and a type. -/
def write (profile : Nat) (type : GroundTy) (value : Val interpretation.carrier) :
    Except Ending (Val interpretation.carrier) :=
  interpretation.apply Core.formatWrite.key ⟨[profile], [fun _ => type]⟩ [value]

/-- A read at a profile and a type. -/
def read (profile : Nat) (type : GroundTy) (bytes : Array UInt8) :
    Except Ending (Val interpretation.carrier) :=
  interpretation.apply Core.formatRead.key ⟨[profile], [fun _ => type]⟩ [.bytes ⟨bytes⟩]

/-- A coin of a type from bytes. -/
def coin (type : GroundTy) (bytes : Array UInt8) : Except Ending (Val interpretation.carrier) :=
  interpretation.apply Core.coinDecode.key ⟨[], [fun _ => type]⟩ [.bytes ⟨bytes⟩]

/-- A trit, as a value of the primitive type of trits. -/
def trit (value : Fin 3) : Val interpretation.carrier := .primitive key% "trit" value

/-- A trit, as a value of the primitive type of words. -/
def word (value : Fin 3) : Val interpretation.carrier := .primitive key% "word" value

/-- What a read gives where it reads a value: the second case, the value and the bytes after
it. -/
def gives (value : Val interpretation.carrier) (rest : Array UInt8) :
    Except Ending (Val interpretation.carrier) :=
  .ok (.inject 1 (.tuple [value, .bytes ⟨rest⟩]))

/-- What a read or a coin gives where the bytes give no value: the first case. -/
def nothing : Except Ending (Val interpretation.carrier) := .ok (.inject 0 (.tuple []))

/-! ## A value of each form, written and read -/

-- A Boolean is one byte, 0 or 1.
example : write 0 .bool (.bool true) = .ok (.bytes ⟨#[1]⟩) := by kernel_rfl
example : write 0 .bool (.bool false) = .ok (.bytes ⟨#[0]⟩) := by kernel_rfl
example : read 0 .bool #[1, 9] = gives (.bool true) #[9] := by kernel_rfl

-- A natural is base 128, the low digit first.
example : write 0 .nat (.nat 300) = .ok (.bytes ⟨#[172, 2]⟩) := by kernel_rfl
example : read 0 .nat #[172, 2] = gives (.nat 300) #[] := by kernel_rfl

-- A natural below a bound is a natural.
example : write 0 (.bounded 200) (.nat 150) = .ok (.bytes ⟨#[150, 1]⟩) := by kernel_rfl
example : read 0 (.bounded 200) #[150, 1, 7] = gives (.nat 150) #[7] := by kernel_rfl

-- Bytes are their length, then the bytes.
example : write 0 .bytes (.bytes ⟨#[7, 8]⟩) = .ok (.bytes ⟨#[2, 7, 8]⟩) := by kernel_rfl
example : read 0 .bytes #[2, 7, 8, 9] = gives (.bytes ⟨#[7, 8]⟩) #[9] := by kernel_rfl

-- A primitive type is the interpretation's format at the profile.
example : write 0 (.primitive key% "trit") (trit 2) = .ok (.bytes ⟨#[2]⟩) := by
  kernel_rfl
example : write 1 (.primitive key% "trit") (trit 2) = .ok (.bytes ⟨#[5]⟩) := by
  kernel_rfl
example : read 1 (.primitive key% "trit") #[5, 0] = gives (trit 2) #[0] := by
  kernel_rfl

-- A sequence is its items in order, with no length: here the item's type depends on the
-- position.
example : write 0 (.sequence 3 fun position => .bounded (position.val + 2))
    (.sequence #[.nat 0, .nat 1, .nat 2]) = .ok (.bytes ⟨#[0, 1, 2]⟩) := by kernel_rfl
example : read 0 (.sequence 3 fun position => .bounded (position.val + 2)) #[0, 1, 2, 9] =
    gives (.sequence #[.nat 0, .nat 1, .nat 2]) #[9] := by kernel_rfl

-- A tuple is its items in order.
example : write 0 (.tuple [.bool, .nat, .primitive key% "word"])
    (.tuple [.bool true, .nat 300, word 1]) =
      .ok (.bytes ⟨#[1, 172, 2, 1]⟩) := by kernel_rfl
example : read 0 (.tuple [.bool, .nat, .primitive key% "word"]) #[1, 172, 2, 1] =
    gives (.tuple [.bool true, .nat 300, word 1]) #[] := by kernel_rfl

-- A value of a variant is the position of its case, then its payload.
example : write 0 (.variant [.bool, .nat]) (.inject 1 (.nat 300)) =
    .ok (.bytes ⟨#[1, 172, 2]⟩) := by kernel_rfl
example : read 0 (.variant [.bool, .nat]) #[1, 172, 2] = gives (.inject 1 (.nat 300)) #[] := by
  kernel_rfl
example : read 0 (.variant [.bool, .nat]) #[0, 1] = gives (.inject 0 (.bool true)) #[] := by
  kernel_rfl

-- A handle has no format: it is written as nothing, and nothing reads as one.
example : write 0 (.handle key% "codeword" [4] [.bool]) (.handle key% "codeword" [4] [.bool] 7) =
    .ok (.bytes ⟨#[]⟩) := by kernel_rfl
example : read 0 (.handle key% "codeword" [4] [.bool]) #[] = nothing := by kernel_rfl

/-! ## What a read refuses

Each is the first case: the bytes are no format of a value, and nothing stops. -/

-- A Boolean byte other than 0 and 1.
example : read 0 .bool #[2] = nothing := by kernel_rfl
-- A natural that is not below its bound.
example : read 0 (.bounded 200) #[200, 1] = nothing := by kernel_rfl
-- A position that is no case.
example : read 0 (.variant [.bool, .nat]) #[2, 0] = nothing := by kernel_rfl
-- Bytes that end inside a value: inside bytes, inside a natural, before an item of a tuple.
example : read 0 .bytes #[3, 7, 8] = nothing := by kernel_rfl
example : read 0 .nat #[172] = nothing := by kernel_rfl
example : read 0 (.tuple [.bool, .bool]) #[1] = nothing := by kernel_rfl
-- A natural that is not written in its shortest form.
example : read 0 .nat #[128, 0] = nothing := by kernel_rfl
example : read 0 .nat #[172, 130, 0] = nothing := by kernel_rfl
-- A byte that is no trit at the profile.
example : read 1 (.primitive key% "trit") #[2] = nothing := by kernel_rfl

/-! ## A coin from bytes -/

-- A Boolean is the lowest bit of a byte.
example : coin .bool #[7] = .ok (.inject 1 (.bool true)) := by kernel_rfl
example : coin .bool #[6, 1] = .ok (.inject 1 (.bool false)) := by kernel_rfl

-- A natural below three is one byte kept to two bits: three is rejected, not reduced.
example : coin (.bounded 3) #[6] = .ok (.inject 1 (.nat 2)) := by kernel_rfl
example : coin (.bounded 3) #[3] = nothing := by kernel_rfl

-- A natural below 300 is two bytes, the low byte first, kept to nine bits.
example : coin (.bounded 300) #[43, 1] = .ok (.inject 1 (.nat 299)) := by kernel_rfl
example : coin (.bounded 300) #[43, 3] = .ok (.inject 1 (.nat 299)) := by kernel_rfl
example : coin (.bounded 300) #[44, 1] = nothing := by kernel_rfl

-- A natural below one needs no byte.
example : coin (.bounded 1) #[] = .ok (.inject 1 (.nat 0)) := by kernel_rfl

-- A declared coin type is the interpretation's coin; a primitive type that is not a coin type
-- has none.
example : coin (.primitive key% "trit") #[2] = .ok (.inject 1 (trit 2)) := by
  kernel_rfl
example : coin (.primitive key% "word") #[2] = nothing := by kernel_rfl

-- A sequence and a tuple are their items in order, each from the bytes after the one before.
example : coin (.sequence 2 fun _ => .bool) #[1, 2] =
    .ok (.inject 1 (.sequence #[.bool true, .bool false])) := by kernel_rfl
example : coin (.tuple [.bounded 3, .primitive key% "trit"]) #[2, 1] =
    .ok (.inject 1 (.tuple [.nat 2, trit 1])) := by kernel_rfl

-- Too few bytes give no coin, and neither does a type that is no coin type.
example : coin (.bounded 300) #[43] = nothing := by kernel_rfl
example : coin (.tuple [.bool, .bool]) #[1] = nothing := by kernel_rfl
example : coin .nat #[1] = nothing := by kernel_rfl
example : coin (.variant [.bool]) #[0, 1] = nothing := by kernel_rfl

/-! ## The law of the formats

The formats of trits read back what they write at every profile, so a value of a type of data
that holds trits is read back from its bytes, followed by any bytes, and two values with the
same bytes are the same value. -/

/-- A trit is read back from its byte at every profile. -/
theorem tritOfByte_tritByte (profile : Nat) (value : Fin 3) :
    tritOfByte profile (tritByte profile value) = some value := by
  unfold tritOfByte tritByte
  by_cases zero : profile = 0 <;> fin_cases value <;> simp [zero]

/-- The formats of trits read back what they write, at every profile. -/
theorem formats_readsBack (profile : Nat) : formats.readsBack profile := by
  intro key value rest
  simp [formats, ByteArray.data_append, tritOfByte_tritByte]

/-- A type of data with every form of data in it, trits among them. -/
def mixed : GroundTy :=
  .tuple [.bool, .nat, .bounded 5, .bytes, .primitive key% "trit",
    .sequence 2 (fun _ => .primitive key% "word"), .variant [.bool, .primitive key% "trit"]]

/-- The static values of a format of the mixed type at profile 1. -/
def mixedStatics : Statics := ⟨[1], [fun _ => mixed]⟩

example : isData mixed = true := rfl

-- What is written is read back, with any bytes after it.
example (value : El (fun _ => Fin 3) mixed) (rest : ByteArray) :
    let written : ByteArray := formatWrite _ formats mixedStatics (value, ())
    formatRead _ formats mixedStatics (written ++ rest, ()) =
      (Sum.inr (Sum.inl (value, rest, ())) :
        Result (fun _ => Fin 3) mixedStatics Core.formatRead.result) :=
  formatRead_formatWrite formats mixedStatics (formats_readsBack 1) rfl value rest

-- Two values with the same bytes are the same value.
example (first second : El (fun _ => Fin 3) mixed)
    (same : formatWrite _ formats mixedStatics (first, ()) =
      formatWrite _ formats mixedStatics (second, ())) : first = second :=
  formatWrite_injective formats mixedStatics (formats_readsBack 1) rfl first second same

/-! ## The writer of a natural is the datum's

The datum's writer does not expose its body outside its package, so the two are compared by
running them, over the ranges of the datum's own tests. -/

#guard (List.range 600).all fun n => (writeNatural n).toArray == (Bytes.writeNat .empty n).data
#guard (List.range 201).all fun k =>
  [2 ^ k - 1, 2 ^ k, 2 ^ k + 1].all fun n =>
    (writeNatural n).toArray == (Bytes.writeNat .empty n).data

end DemonstrandumTests.Semantics.Format
