module

import Demonstrandum.Semantics.Spec.Signature
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Trits

/-! The core functions of the formats and of a coin from bytes, called as the interpreter calls
them: by their keys, on written values. The formats of the primitive types are real ones, the
formats of trits: a value of the one carrier is one byte, which depends on the profile. A coin of
a primitive type is given where an interpretation ranks the type's values, and nowhere else. -/

namespace DemonstrandumTests.Semantics.Format

open Demonstrandum Quod.Datum

/-- Two primitive types: trits, which can be drawn, and words, which cannot. -/
def vocabulary : Vocabulary := ⟨[⟨key% "trit", true⟩, ⟨key% "word", false⟩], [], [], []⟩

/-- An interpretation with the formats of trits at both primitive types. -/
def interpretation : Interpretation vocabulary where
  checked := rfl
  carrier := fun _ => Fin 3
  inhabited := fun _ => ⟨0⟩
  functions := ()
  formats := trits
  readers := ReadersAligned.empty rfl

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

-- A Boolean is whether the bytes, one natural with the low byte first, are odd.
example : coin .bool #[7] = .ok (.inject 1 (.bool true)) := by kernel_rfl
example : coin .bool #[6, 1] = .ok (.inject 1 (.bool false)) := by kernel_rfl
example : coin .bool #[] = nothing := by kernel_rfl

-- A natural below three is the residue of the byte: a byte is reduced, not rejected.
example : coin (.bounded 3) #[6] = .ok (.inject 1 (.nat 0)) := by kernel_rfl
example : coin (.bounded 3) #[5] = .ok (.inject 1 (.nat 2)) := by kernel_rfl
example : coin (.bounded 3) #[255] = .ok (.inject 1 (.nat 0)) := by kernel_rfl

-- All of the bytes are the natural: 44 and 256 is 300, and its residue modulo 200 is 100. One
-- byte does not reduce to a size of 200, which neither divides 256 nor is at most 16.
example : coin (.bounded 200) #[44, 1] = .ok (.inject 1 (.nat 100)) := by kernel_rfl
example : coin (.bounded 200) #[44] = nothing := by kernel_rfl

-- A size that divides the number of values of the bytes is reduced whatever its magnitude, and
-- a size that does not is reduced up to the number of values of half of the bits.
example : coin (.bounded 256) #[200] = .ok (.inject 1 (.nat 200)) := by kernel_rfl
example : coin (.bounded 32) #[200] = .ok (.inject 1 (.nat 8)) := by kernel_rfl
example : coin (.bounded 16) #[200] = .ok (.inject 1 (.nat 8)) := by kernel_rfl
example : coin (.bounded 15) #[200] = .ok (.inject 1 (.nat 5)) := by kernel_rfl
example : coin (.bounded 17) #[200] = nothing := by kernel_rfl
example : coin (.bounded 255) #[200] = nothing := by kernel_rfl
example : coin (.bounded 300) #[43, 1] = nothing := by kernel_rfl

-- A natural below one needs no byte.
example : coin (.bounded 1) #[] = .ok (.inject 1 (.nat 0)) := by kernel_rfl

-- A declared coin type, a sequence and a tuple have no coin from bytes, and neither does a
-- type that is no coin type.
example : coin (.primitive key% "trit") #[2] = nothing := by kernel_rfl
example : coin (.primitive key% "word") #[2] = nothing := by kernel_rfl
example : coin (.sequence 2 fun _ => .bool) #[1, 2] = nothing := by kernel_rfl
example : coin (.tuple [.bounded 3, .bool]) #[2, 1] = nothing := by kernel_rfl
example : coin .nat #[1] = nothing := by kernel_rfl
example : coin (.variant [.bool]) #[0, 1] = nothing := by kernel_rfl

/-! ## The bias of a coin by reduction -/

/-- How many bytes reduce to a value below a bound. -/
def reducedTo (bound value : Nat) : Nat :=
  ((List.range 256).filter fun byte =>
    ((reducedCoin interpretation.carrier interpretation.ranks (.bounded bound) [byte.toUInt8]).map
      fun found => ((found : Fin bound) : Nat)) == some value).length

-- **The residue is not uniform where the size does not divide**: of the 256 bytes, 86 reduce to
-- zero below three and 85 to each other value, so zero is drawn with more than a third.
example : [reducedTo 3 0, reducedTo 3 1, reducedTo 3 2] = [86, 85, 85] := by decide +kernel

-- Within the rule the excess is at most one sixteenth of the share: at the size 15 a value has
-- at most 18 bytes, and 18 times 15 times 16 is at most 256 times 17.
example : (List.range 15).all (fun value => reducedTo 15 value ≤ 18) = true := by decide +kernel
example : 18 * 15 * 16 ≤ 256 * 17 := by decide

-- **The rule is needed**: reduced with no rule, a byte modulo 255 is zero at the bytes 0 and
-- 255, twice the share of a uniform value, so the size 255 is refused from one byte.
example : ((List.range 256).filter fun byte => byte % 255 == 0).length = 2 := by decide +kernel
example : reduces 1 255 = false := by decide +kernel

-- A size that divides 256 is exact: each value below 64 has four bytes.
example : (List.range 64).all (fun value => reducedTo 64 value == 4) = true := by decide +kernel

/-! ## A coin of a ranked primitive type -/

/-- The same interpretation with the trits ranked: three values, each at itself. Words are not
ranked. -/
def ranked : Interpretation vocabulary :=
  { interpretation with
    ranks := fun key => if key = key% "trit" then some (.bounded 3) else none }

/-- A call of the core's coin from bytes at the ranked interpretation. -/
def rankedCoinOf (type : GroundTy) (bytes : Array UInt8) :
    Except Ending (Val ranked.carrier) :=
  ranked.apply Core.coinDecode.key ⟨[], [fun _ => type]⟩ [.bytes ⟨bytes⟩]

-- A trit is the residue of all the bytes modulo three: 200 is two, and the bytes 44 and 1 are
-- 300, which is zero.
example : rankedCoinOf (.primitive key% "trit") #[200] =
    .ok (.inject 1 (.primitive key% "trit" (2 : Fin 3))) := by kernel_rfl
example : rankedCoinOf (.primitive key% "trit") #[44, 1] =
    .ok (.inject 1 (.primitive key% "trit" (0 : Fin 3))) := by kernel_rfl
-- No bytes are too few for three values, as for a bounded natural.
example : rankedCoinOf (.primitive key% "trit") #[] = .ok (.inject 0 (.tuple [])) := by
  kernel_rfl
-- A primitive type that is not ranked has no coin, whatever the bytes, and the ranking of one
-- type changes no other coin.
example : rankedCoinOf (.primitive key% "word") #[200] = .ok (.inject 0 (.tuple [])) := by
  kernel_rfl
example : rankedCoinOf (.bounded 3) #[200] = coin (.bounded 3) #[200] := by kernel_rfl
example : rankedCoinOf .bool #[3] = coin .bool #[3] := by kernel_rfl

-- The rule at a ranked primitive type is the rule at its number of values.
example : coinReduces ranked.ranks.sizes 1 (.primitive key% "trit") = true := by decide +kernel
example : coinReduces ranked.ranks.sizes 0 (.primitive key% "trit") = false := by decide +kernel
example : coinReduces ranked.ranks.sizes 8 (.primitive key% "word") = false := by decide +kernel
example : coinReduces interpretation.ranks.sizes 8 (.primitive key% "trit") = false := by
  decide +kernel

/-- Both primitive types ranked, the words too, which the vocabulary declares no coin type. -/
def rankedWords : Interpretation vocabulary :=
  { interpretation with ranks := fun _ => some (.bounded 3) }

-- The function from bytes reduces to a word where the interpretation ranks the words: it draws
-- nothing, and a draw of a word is refused by the check, which reads the vocabulary.
example : rankedWords.apply Core.coinDecode.key ⟨[], [fun _ => .primitive key% "word"]⟩
    [.bytes ⟨#[200]⟩] = .ok (.inject 1 (.primitive key% "word" (2 : Fin 3))) := by kernel_rfl
example : GroundTy.isCoin vocabulary.coinType (.primitive key% "word") = false := by
  decide +kernel
example : GroundTy.isCoin vocabulary.coinType (.primitive key% "trit") = true := by
  decide +kernel

end DemonstrandumTests.Semantics.Format
