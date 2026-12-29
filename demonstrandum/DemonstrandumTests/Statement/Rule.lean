module

public import Demonstrandum.Bridge.Line.Address
public import Demonstrandum.Semantics.Format
public import Demonstrandum.Statement.Rule

/-!
The rule by which an operation is asked of a hash (`Demonstrandum.HashRule`) at a vocabulary of two
hashes: the bytes of an input written out, the law at all operations of the vocabulary, and two
rules that leave a part out, of which the law is false. One leaves out the static values. The other
writes the string that is hashed with nothing that says where it ends, so what is asked at a line
begins what is asked at the line with some messages more. A third rule obeys the law and has the
number of the bytes of a string before them, so where a line goes on nothing of it stays in front.
Of a reply: the value that some bytes are, written out, its law, and a reading of which the law is
false, since it takes a natural below ten from a byte.
-/

namespace DemonstrandumTests.Statement.Rule

open Demonstrandum Quod.Datum Quod.Datum.Bytes

@[expose] public section

/-- A reply of 32 bytes. -/
def digest : Ty := .sequence (.bounded (.literal 256)) (.literal 32)

/-- The hash of a string of bytes, the hash of a value of any type of data, and an operation whose
reply is no string of bytes. -/
def line : OperationDecl := ⟨.declared key% "line", ⟨0, []⟩, [.bytes], digest⟩
def typed : OperationDecl := ⟨.declared key% "typed", ⟨0, [.data]⟩, [.parameter 0 []], digest⟩
def flip : OperationDecl := ⟨.declared key% "flip", ⟨0, []⟩, [], .bool⟩

def vocabulary : Vocabulary := ⟨[], [], [flip, line, typed], []⟩

/-- The vocabulary has no primitive type. The one value that each key has here is written as no
bytes and read back from none. -/
def I : Interpretation vocabulary where
  checked := by decide +kernel
  formats := ⟨fun _ _ _ => .empty, fun _ _ bytes => some ((), bytes)⟩
  readers := ReadersAligned.empty rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  equal := fun _ => (inferInstance : DecidableEq Unit)
  functions := ()

/-- The hash of a string of bytes, asked. -/
def lineAt (bytes : List UInt8) : Operation I :=
  ⟨line, [], [], by decide +kernel, (⟨bytes.toArray⟩, ())⟩

/-- The hash of a natural, and of the same natural as one below ten. -/
def naturalAt (value : Nat) : Operation I :=
  ⟨typed, [], [.nat], by decide +kernel, (value, ())⟩
def digitAt (value : Fin 10) : Operation I :=
  ⟨typed, [], [.bounded 10], by decide +kernel, (value, ())⟩

def flipped : Operation I := ⟨flip, [], [], by decide +kernel, ()⟩

/-- A use of the unit of both hashes under a key. -/
def use (key : Key) : UnitUse := ⟨key, ⟨key% "unit", 2⟩, [300], [.named key% "sha2-256.mgf1"]⟩

/-- The choices of a deployment that uses the unit under two keys. -/
def choices : DeploymentChoices := ⟨0, .line [] (use key% "first"), [], [use key% "second"]⟩

/-! ## The bytes of an input -/

/-- The tag has 21 bytes: the key of the use, the unit at its version, one argument, and the key of
the operation. Then comes the argument, a string of two bytes after their number. The operation has
no natural and no type, and the last byte is the number of those of the reply. -/
example : HashRule.input I (use key% "first") (lineAt [7, 8]) =
    some ([21, 5, 102, 105, 114, 115, 116, 4, 117, 110, 105, 116, 2, 1, 172, 2, 0, 4, 108, 105, 110,
      101] ++ [2, 7, 8] ++ [0, 0] ++ [32]) := by
  decide +kernel

/-- A piece of 127 bytes is a full one. After it stands another, though it have no byte. -/
example : let front := List.replicate 126 7
    HashRule.writePieces front = 126 :: front ∧
    HashRule.writePieces (front ++ [8]) = 127 :: front ++ [8] ++ [0] ∧
    HashRule.writePieces (front ++ [8, 9]) = 127 :: front ++ [8] ++ [1, 9] := by
  decide +kernel

/-- An operation whose reply is no string of bytes has no input. -/
example : HashRule.input I (use key% "first") flipped = none := by decide +kernel

/-- A ground type begins with the tag that its form has in code (`Ty.write`). The form that is a
parameter is no form of a ground type. -/
theorem typeWrite_head (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) (type : Ty)
    (form : ∀ position arguments, type ≠ .parameter position arguments) :
    (HashRule.typeWrite (type.eval naturals families indices)).head? = type.write.head? := by
  cases type with
  | parameter position arguments => exact absurd rfl (form position arguments)
  | _ => rfl

/-! ## The law -/

/-- The format of every type of data tells its values apart. -/
theorem apart (operation : Operation I) : ∀ type ∈ HashRule.parameterTypes I operation,
    type.isData = true → Function.Injective (writeValue I.formats 0 type) := fun _ _ data =>
  writeValue_injective I.formats 0
    (fun _ _ _ => congrArg (fun bytes => some ((), bytes)) ByteArray.empty_append) data

/-- Of the two uses and of all operations of the vocabulary, no input begins another. -/
theorem prefixFree {one other : UnitUse} (placed : one ∈ choices.all)
    (placed' : other ∈ choices.all) {left right : Operation I} {first second : List UInt8}
    (here : HashRule.input I one left = some first)
    (there : HashRule.input I other right = some second) (begins : first <+: second) :
    one = other ∧ left = right :=
  HashRule.eq_of_prefix_of_ordered (by decide +kernel) placed placed' (apart left) here there begins

/-- The name of the hash is no part of an input, so two uses under one key that differ in it alone
have the same inputs. The keys of a deployment tell its uses apart (`DeploymentChoices.ordered`). -/
example : HashRule.input I { use key% "first" with implementations := [] } (lineAt [7, 8]) =
    HashRule.input I (use key% "first") (lineAt [7, 8]) := rfl

/-! ## The reply -/

/-- Two strings of two bytes. -/
abbrev pairs : GroundTy := .sequence 2 fun _ => .sequence 2 fun _ => .bounded 256

/-- The items of a reply are its bytes in order. A shorter string and a longer one give none. -/
example : (HashRule.reply I.carrier pairs [1, 2, 3, 255]).map
      (fun value : Fin 2 → Fin 2 → Fin 256 => [value 0 0, value 0 1, value 1 0, value 1 1]) =
        some [1, 2, 3, 255] ∧
    (HashRule.reply I.carrier pairs [1, 2, 3]).isNone ∧
    (HashRule.reply I.carrier pairs [1, 2, 3, 255, 0]).isNone := by
  decide +kernel

/-- The hash of a line gives a value where it gives 32 bytes, and each value by one string. -/
theorem line_reply (bytes : List UInt8) :
    (∃ value, HashRule.reply I.carrier (lineAt []).reply bytes = some value) ↔
      bytes.length = 32 :=
  HashRule.exists_reply_iff (by decide +kernel) bytes

theorem line_reply_from_one (value : El I.carrier (lineAt []).reply) :
    ∃ bytes, ∀ other, HashRule.reply I.carrier (lineAt []).reply other = some value ↔
      other = bytes :=
  HashRule.reply_from_one (count := 32) (by decide +kernel) value

/-- A natural below ten from a byte. -/
def digitRead : List UInt8 → Option (Fin 10)
  | [byte] => some (Fin.ofNat 10 byte.toNat)
  | _ => none

/-- Two bytes give one such natural, and more bytes give 5 than 6. The rule has no reply there. -/
example : digitRead [5] = digitRead [15] ∧
    ((List.range 256).countP fun byte => digitRead [byte.toUInt8] = some 5) = 26 ∧
    ((List.range 256).countP fun byte => digitRead [byte.toUInt8] = some 6) = 25 ∧
    HashRule.byteCount (.bounded 10) = none ∧
    HashRule.reply I.carrier (.bounded 10) [5] = none := by
  decide +kernel

/-! ## A line that goes on -/

theorem length_fullPieces : (count : Nat) → (bytes : List UInt8) → bytes.length = 127 * count →
    (HashRule.fullPieces count bytes).length = 128 * count
  | 0, _, _ => rfl
  | count + 1, bytes, full => by
    simp only [HashRule.fullPieces, List.length_cons, List.length_append, List.length_take,
      length_fullPieces count (bytes.drop 127) (by simp only [List.length_drop]; omega)]
    omega

/-- Where a line goes on, the beginning of what is asked at it stays, whatever the numbers of the
bytes of the two replies are. It has all bytes of the line but fewer than 127. -/
theorem goes_on (use : UnitUse) (bytes more : List UInt8) (count count' : Nat) :
    ∃ front, front <+: HashRule.write I use (lineAt bytes) count ∧
      front <+: HashRule.write I use (lineAt (bytes ++ more)) count' ∧
        bytes.length < front.length + 127 := by
  let pieces := bytes.length / 127
  let left := bytes.drop (127 * pieces)
  have full : (bytes.take (127 * pieces)).length = 127 * pieces := by
    simp only [List.length_take]; omega
  have cut : bytes = bytes.take (127 * pieces) ++ left := (List.take_append_drop _ _).symm
  refine ⟨_, ⟨_, (HashRule.write_of_front (after := left) use (lineAt bytes) count pieces full
      (congrArg (fun string => [string]) cut)).symm⟩,
    ⟨_, (HashRule.write_of_front (after := left ++ more) use (lineAt (bytes ++ more)) count' pieces
      full (congrArg (fun string => [string]) ?_)).symm⟩, ?_⟩
  · rw [← List.append_assoc, ← cut]
    rfl
  · rw [List.length_append, length_fullPieces _ _ full]
    omega

/-- A rule for the hash of a string of bytes that writes their number before them. -/
def counted (use : UnitUse) (bytes : List UInt8) : List UInt8 :=
  writeBytes (HashRule.tag use line.key) ++ writeBytes bytes ++
    HashRule.staticsWrite I (lineAt bytes) ++ writeNatural 32

/-- The frame of the tag has 22 bytes, and a full piece 128 with its number. Where a line of 127
bytes goes on, its input begins with the same 150 bytes, and it does so where the reply is of
another number of bytes. Of the rule above no more than the frame of the tag is the same. -/
example : let line := List.replicate 127 7
    let asked := fun bytes => HashRule.write I (use key% "first") (lineAt bytes)
    (asked line 32).take 150 = (asked (line ++ [8]) 64).take 150 ∧
    (counted (use key% "first") line)[22]? ≠ (counted (use key% "first") (line ++ [8]))[22]? := by
  decide +kernel

/-! ## Rules that leave a part out -/

/-- A rule with no static value. -/
def untyped (use : UnitUse) (operation : Operation I) : Option (List UInt8) :=
  (HashRule.byteCount operation.reply).map fun count =>
    writeBytes (HashRule.tag use operation.declaration.key) ++
      HashRule.argumentsWrite I (HashRule.parameterTypes I operation) operation.arguments ++
        writeNatural count

/-- Without the static values a natural and the same natural below ten are asked at one input. With
them they are not. -/
example : untyped (use key% "first") (naturalAt 5) = untyped (use key% "first") (digitAt 5) ∧
    (untyped (use key% "first") (naturalAt 5)).isSome ∧
    HashRule.input I (use key% "first") (naturalAt 5) ≠
      HashRule.input I (use key% "first") (digitAt 5) := by
  decide +kernel

/-- A rule for the hash of a string of bytes that writes the string as it is. -/
def bare (use : UnitUse) (bytes : List UInt8) : List UInt8 :=
  writeBytes (HashRule.tag use line.key) ++ bytes ++ HashRule.staticsWrite I (lineAt bytes) ++
    writeNatural 32

/-- Where nothing says that the string ends, what a hash is asked at after some messages of a line
begins what it is asked at after three more: two of no byte, whose frames stand where the numbers of
the static values do, and one of as many bytes as the reply has. -/
theorem bare_begins (use : UnitUse) (root input chunk : List UInt8) (size : chunk.length = 32)
    (heard : List (List UInt8)) :
    bare use (addressCell root input heard) <+:
      bare use (addressCell root input (heard ++ [[]] ++ [[]] ++ [chunk])) := by
  have frame : chunkFrames.frame chunk = 32 :: chunk := by
    change writeNatural chunk.length ++ chunk = _
    rw [size]; rfl
  rw [addressCell_append, addressCell_append, addressCell_append, frame]
  exact ⟨chunk ++ HashRule.staticsWrite I (lineAt []) ++ writeNatural 32, by
    simp only [bare, List.append_assoc]; rfl⟩

/-- Under the rule it does not, at any line. -/
theorem input_not_begins (root input chunk : List UInt8) (heard : List (List UInt8))
    {first second : List UInt8}
    (here : HashRule.input I (use key% "first")
      (lineAt (addressCell root input heard)) = some first)
    (there : HashRule.input I (use key% "first")
      (lineAt (addressCell root input (heard ++ [chunk]))) = some second) :
    ¬first <+: second := fun begins => by
  have same := (prefixFree (by decide +kernel) (by decide +kernel) here there begins).2
  injection same with _ _ _ arguments
  have cells : addressCell root input heard = addressCell root input (heard ++ [chunk]) :=
    congrArg (fun bytes : ByteArray => bytes.data.toList) (Prod.mk.inj arguments).1
  rw [addressCell_append] at cells
  exact chunkFrames.nonempty chunk (List.self_eq_append_right.mp cells)

end

end DemonstrandumTests.Statement.Rule
