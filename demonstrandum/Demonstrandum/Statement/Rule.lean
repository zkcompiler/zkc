module

public import Demonstrandum.Semantics.Spec.Format
public import Demonstrandum.Semantics.Spec.Signature
public import Quod.Codec.Deployment
public import Quod.Codec.Vocabulary
public import Quod.Datum.Ground.Facts
import Demonstrandum.Semantics.Format
import Demonstrandum.Semantics.Types.Size

/-!
# The rule by which an operation is asked of a hash

A game asks an ideal service of an operation, and a program that is run asks a hash function of
bytes. **The rule** has two parts. The input (`HashRule.input`) makes bytes from the operation:

* the frame of a tag, which says whose operation it is: the key of the use of the unit that declares
  it, the unit with its version, the arguments of the use, and the key of the operation;
* each argument in pieces, in order: of bytes the bytes themselves, and of another type the bytes
  of its format;
* its static naturals and its static types;
* the number of bytes of its reply.

**Bytes in pieces** (`HashRule.writePieces`): as long as 127 bytes or more are left, a piece is 127
of them after the byte 127, and the last piece has the fewer that are left then, maybe none, after
the byte of their number. So the number of the bytes of an argument does not stand before them, and
where bytes begin others, the full pieces of the first are the first pieces of the others
(`HashRule.writePieces_append`).

Only an operation whose arguments are data has an input, since a handle has no format, and only one
whose reply is bytes. The profile of the formats is a part of the rule: it is 0, whatever profile a
deployment chooses for the bytes of its claims and proofs. Closing takes no other
(`Quod.Datum.formats`). The reply (`HashRule.reply`) is the value whose items are the bytes that the
hash gives, in order.

**No input begins another** (`HashRule.eq_of_prefix`): where the input of an operation is the
beginning of the input of another, the two are one operation of one use. So two operations are never
asked at one string of bytes, and a hash function that goes through its input from the front, as
SHA-256 does, is at the end of an input never within another. The law is of all operations of all
uses at once, since one function may answer the hashes of a whole deployment.

**A hash goes on from where it was** (`HashRule.write_of_front`): where the one argument of an
operation is bytes, its input begins with the frame of its tag and the full pieces of any front of
those bytes. What stands there says nothing of the static values, of the number of bytes of the
reply or of the bytes behind that front. So a hash function that goes through its input from the
front, and has gone through the full pieces of a line, answers each later question of that line
from there, whatever the reply, and goes through no full piece of the line twice.

**Each reply is given by one string** (`HashRule.exists_reply_iff`, `HashRule.reply_from_one`): the
strings that are as long as the input says, and no others, give a value, and each value of the type
is given by one of them. So a hash that gives each string as often as each other one gives each
value as often as each other one.

The laws are about bytes, and say nothing of what a hash function gives. Which function a deployment
names is in `Demonstrandum.Statement.Rule.Answer`. That it behaves at such inputs as the random
functions of a statement is an assumption.
-/

namespace Demonstrandum.HashRule

open Quod.Datum Quod.Datum.Bytes

@[expose] public section

/-! ## The rule -/

/-- **Bytes in pieces**: 127 bytes after the byte 127 as long as so many are left, and then the
fewer that are left, maybe none, after the byte of their number. It takes the next 127 bytes and
asks how many they are, so it goes through the bytes once. -/
def writePieces (bytes : List UInt8) : List UInt8 :=
  if (bytes.take 127).length < 127 then UInt8.ofNat (bytes.take 127).length :: bytes.take 127
  else UInt8.ofNat 127 :: (bytes.take 127 ++ writePieces (bytes.drop 127))
termination_by bytes.length
decreasing_by simp only [List.length_take, List.length_drop] at *; omega

/-- So many full pieces of bytes. -/
def fullPieces : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | count + 1, bytes => UInt8.ofNat 127 :: (bytes.take 127 ++ fullPieces count (bytes.drop 127))

/-- Strings of bytes in pieces, one after the other. -/
def writeAllPieces : List (List UInt8) → List UInt8
  | [] => []
  | first :: rest => writePieces first ++ writeAllPieces rest

/-- The tag of an operation that a use declares. -/
def tag (use : UnitUse) (key : OperationKey) : List UInt8 :=
  use.key.write ++ use.unit.write ++ writeList writeNatural use.arguments ++ key.write

/-- The bytes of a ground type: the tag that `Ty.write` gives its form, then its parts. The items of
a sequence are written position by position, since a ground type is its items. -/
def typeWrite : GroundTy → List UInt8
  | .bool => writeNatural 0
  | .nat => writeNatural 1
  | .bounded bound => writeNatural 2 ++ writeNatural bound
  | .bytes => writeNatural 3
  | .primitive key => writeNatural 4 ++ key.write
  | .sequence length item =>
    writeNatural 5 ++ writeNatural length ++
      (List.ofFn fun position => typeWrite (item position)).flatten
  | .tuple items => writeNatural 6 ++ writeNatural items.length ++ writeAll items
  | .variant cases => writeNatural 7 ++ writeNatural cases.length ++ writeAll cases
  | .handle kind naturals types =>
    writeNatural 9 ++ kind.write ++ writeList writeNatural naturals ++
      writeNatural types.length ++ writeAll types
termination_by structural type => type
where
  /-- The bytes of ground types, in order. -/
  writeAll : List GroundTy → List UInt8
    | [] => []
    | type :: rest => typeWrite type ++ writeAll rest
  termination_by structural types => types

/-- The number of bytes that a value of nested sequences of bytes holds; none at another type. -/
def byteCount : GroundTy → Option Nat
  | .bounded bound => if bound = 256 then some 1 else none
  | .sequence length item =>
    (List.ofFn fun position : Fin length => byteCount (item position)).foldl
      (fun total here => do pure ((← total) + (← here))) (some 0)
  | _ => none

/-- The number of bytes of a declared type, where the declaration writes each of its sizes as a
number: a value has that many wherever the type is used (`byteCount_eval`). -/
def declaredCount : Ty → Option Nat
  | .bounded bound => if bound.literal? = some 256 then some 1 else none
  | .sequence item length =>
    match length.literal?, declaredCount item with
    | some items, some each => some (items * each)
    | _, _ => none
  | _ => none

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The bytes of an argument: of bytes, the bytes themselves, and of another type, its format. -/
def argumentBytes : (type : GroundTy) → El I.carrier type → List UInt8
  | .bytes, value => value.data.toList
  | type, value => writeValue I.formats 0 type value

/-- The bytes of each argument, in order. -/
def argumentStrings : (types : List GroundTy) → ElAll I.carrier types → List (List UInt8)
  | [], _ => []
  | type :: rest, (first, others) => argumentBytes I type first :: argumentStrings rest others

/-- The bytes of arguments: each in pieces. -/
def argumentsWrite (types : List GroundTy) (values : ElAll I.carrier types) : List UInt8 :=
  writeAllPieces (argumentStrings I types values)

/-- The ground types of the arguments of an operation. -/
def parameterTypes (operation : Operation I) : List GroundTy :=
  Ty.evalAll operation.statics.naturals operation.statics.families []
    operation.declaration.parameters

/-- The bytes of the static values of an operation: its naturals, then its types. -/
def staticsWrite (operation : Operation I) : List UInt8 :=
  writeList writeNatural operation.naturals ++ writeNatural operation.types.length ++
    typeWrite.writeAll operation.types

/-- The bytes of an operation of a use whose reply has some number of bytes. -/
def write (use : UnitUse) (operation : Operation I) (count : Nat) : List UInt8 :=
  writeBytes (tag use operation.declaration.key) ++
    argumentsWrite I (parameterTypes I operation) operation.arguments ++
    staticsWrite I operation ++ writeNatural count

/-- **The rule**: the bytes that a hash is asked at for an operation of a use. None where an
argument may hold a handle, or where the reply is not bytes. -/
def input (use : UnitUse) (operation : Operation I) : Option (List UInt8) :=
  if GroundTy.isDataAll (parameterTypes I operation) then
    (byteCount operation.reply).map (write I use operation)
  else none

/-- A value of nested sequences of bytes from the front of bytes, and the bytes after it. -/
def replyRead (carrier : Carriers) : (type : GroundTy) → Reading (El carrier type)
  | .bounded bound, bytes =>
    match bytes with
    | byte :: rest => if same : 256 = bound then some (byte.toFin.cast same, rest) else none
    | [] => none
  | .sequence length item, bytes =>
    collect (m := Reading) length (fun position => replyRead carrier (item position)) bytes
  | .bool, _ | .nat, _ | .bytes, _ | .primitive _, _ | .tuple _, _ | .variant _, _
  | .handle _ _ _, _ => none
termination_by structural type => type

/-- **The reply**: the value of a type that the bytes of a hash are. None where they are not all of
the bytes of a value. -/
def reply (carrier : Carriers) (type : GroundTy) (bytes : List UInt8) :
    Option (El carrier type) :=
  match replyRead carrier type bytes with
  | some (value, []) => some value
  | _ => none

end

/-! ## What can be taken off the front of two inputs -/

section

/-- What a reader reads back can be taken off the front of two equal strings of bytes. -/
theorem taken {α : Type} {read : Reader α} {write : α → List UInt8} (reads : ReadsBack read write)
    {first second : α} {rest rest' : List UInt8}
    (same : write first ++ rest = write second ++ rest') : first = second ∧ rest = rest' := by
  have back := reads first rest
  rw [same, reads second rest'] at back
  exact ⟨(Prod.mk.inj (Except.ok.inj back)).1.symm, (Prod.mk.inj (Except.ok.inj back)).2.symm⟩

/-- A list of naturals can be taken off the front of two equal strings of bytes. -/
theorem taken_naturals {first second : List Nat} {rest rest' : List UInt8}
    (same : writeList writeNatural first ++ rest = writeList writeNatural second ++ rest') :
    first = second ∧ rest = rest' :=
  taken (list_readsBack (write := writeNatural) natural_readsBack writeNatural_ne_nil) same

/-- What stands at each position of two sequences of one length can be taken off the front, where
each item can. -/
theorem taken_items {length : Nat} {first second : Fin length → List UInt8}
    {α : Type} {left right : Fin length → α}
    (each : ∀ position rest rest', first position ++ rest = second position ++ rest' →
      left position = right position ∧ rest = rest')
    {rest rest' : List UInt8}
    (same : (List.ofFn first).flatten ++ rest = (List.ofFn second).flatten ++ rest') :
    left = right ∧ rest = rest' := by
  induction length generalizing rest rest' with
  | zero => exact ⟨funext fun position => position.elim0, by simpa using same⟩
  | succ length ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.append_assoc] at same
    obtain ⟨here, later⟩ := each 0 _ _ same
    obtain ⟨others, rests⟩ := ih (left := fun position => left position.succ)
      (right := fun position => right position.succ) (fun position => each position.succ) later
    refine ⟨funext fun position => ?_, rests⟩
    cases position using Fin.cases with
    | zero => exact here
    | succ position => exact congrFun others position

/-- The tag of the form of a ground type. -/
def form : GroundTy → Nat
  | .bool => 0
  | .nat => 1
  | .bounded _ => 2
  | .bytes => 3
  | .primitive _ => 4
  | .sequence _ _ => 5
  | .tuple _ => 6
  | .variant _ => 7
  | .handle _ _ _ => 9

theorem typeWrite_eq_form (type : GroundTy) :
    ∃ parts, typeWrite type = writeNatural (form type) ++ parts := by
  cases type <;> exact ⟨_, by simp only [typeWrite, form, List.append_assoc]; rfl⟩

/-- Two ground types whose bytes begin two equal strings of bytes have one form. -/
theorem form_eq {first second : GroundTy} {rest rest' : List UInt8}
    (same : typeWrite first ++ rest = typeWrite second ++ rest') : form first = form second := by
  obtain ⟨parts, here⟩ := typeWrite_eq_form first
  obtain ⟨parts', there⟩ := typeWrite_eq_form second
  rw [here, there, List.append_assoc, List.append_assoc] at same
  exact (taken natural_readsBack same).1

mutual

/-- The bytes of a ground type can be taken off the front of two equal strings of bytes. -/
theorem taken_type : (first second : GroundTy) → {rest rest' : List UInt8} →
    typeWrite first ++ rest = typeWrite second ++ rest' → first = second ∧ rest = rest'
  | .bool, second, rest, rest', same => by
    cases second <;> first
      | (have forms := form_eq same; simp [form] at forms; done)
      | exact ⟨rfl, List.append_cancel_left same⟩
  | .nat, second, rest, rest', same => by
    cases second <;> first
      | (have forms := form_eq same; simp [form] at forms; done)
      | exact ⟨rfl, List.append_cancel_left same⟩
  | .bytes, second, rest, rest', same => by
    cases second <;> first
      | (have forms := form_eq same; simp [form] at forms; done)
      | exact ⟨rfl, List.append_cancel_left same⟩
  | .bounded bound, second, rest, rest', same => by
    cases second <;> first
      | (have forms := form_eq same; simp [form] at forms; done)
      | simp only [typeWrite, List.append_assoc] at same
        obtain ⟨rfl, rests⟩ := taken natural_readsBack (List.append_cancel_left same)
        exact ⟨rfl, rests⟩
  | .primitive key, second, rest, rest', same => by
    cases second <;> first
      | (have forms := form_eq same; simp [form] at forms; done)
      | simp only [typeWrite, List.append_assoc] at same
        obtain ⟨rfl, rests⟩ := taken Key.read_write (List.append_cancel_left same)
        exact ⟨rfl, rests⟩
  | .sequence length item, second, rest, rest', same => by
    cases second <;> first
      | (have forms := form_eq same; simp [form] at forms; done)
      | simp only [typeWrite, List.append_assoc] at same
        obtain ⟨rfl, items⟩ := taken natural_readsBack (List.append_cancel_left same)
        obtain ⟨rfl, rests⟩ := taken_items
          (fun position _ _ same => taken_type (item position) _ same) items
        exact ⟨rfl, rests⟩
  | .tuple items, second, rest, rest', same => by
    cases second <;> first
      | (have forms := form_eq same; simp [form] at forms; done)
      | simp only [typeWrite, List.append_assoc] at same
        obtain ⟨lengths, written⟩ := taken natural_readsBack (List.append_cancel_left same)
        obtain ⟨rfl, rests⟩ := taken_types items _ lengths written
        exact ⟨rfl, rests⟩
  | .variant cases', second, rest, rest', same => by
    cases second <;> first
      | (have forms := form_eq same; simp [form] at forms; done)
      | simp only [typeWrite, List.append_assoc] at same
        obtain ⟨lengths, written⟩ := taken natural_readsBack (List.append_cancel_left same)
        obtain ⟨rfl, rests⟩ := taken_types cases' _ lengths written
        exact ⟨rfl, rests⟩
  | .handle kind naturals types, second, rest, rest', same => by
    cases second <;> first
      | (have forms := form_eq same; simp [form] at forms; done)
      | simp only [typeWrite, List.append_assoc] at same
        obtain ⟨rfl, later⟩ := taken Key.read_write (List.append_cancel_left same)
        obtain ⟨rfl, counted⟩ := taken_naturals later
        obtain ⟨lengths, written⟩ := taken natural_readsBack counted
        obtain ⟨rfl, rests⟩ := taken_types types _ lengths written
        exact ⟨rfl, rests⟩
termination_by structural first => first

theorem taken_types : (first second : List GroundTy) → first.length = second.length →
    {rest rest' : List UInt8} →
    typeWrite.writeAll first ++ rest = typeWrite.writeAll second ++ rest' →
      first = second ∧ rest = rest'
  | [], [], _, _, _, same => ⟨rfl, same⟩
  | first :: others, second :: others', lengths, _, _, same => by
    simp only [typeWrite.writeAll, List.append_assoc] at same
    obtain ⟨rfl, later⟩ := taken_type first second same
    obtain ⟨rfl, rests⟩ := taken_types others others' (Nat.succ.inj lengths) later
    exact ⟨rfl, rests⟩
termination_by structural first => first

end

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

theorem writePieces_last {bytes : List UInt8} (small : bytes.length < 127) :
    writePieces bytes = UInt8.ofNat bytes.length :: bytes := by
  rw [writePieces.eq_def bytes, List.take_of_length_le (Nat.le_of_lt small)]; simp [small]

theorem writePieces_more {bytes : List UInt8} (large : ¬ bytes.length < 127) :
    writePieces bytes = UInt8.ofNat 127 :: (bytes.take 127 ++ writePieces (bytes.drop 127)) := by
  rw [writePieces.eq_def bytes]
  split
  · rename_i short; simp only [List.length_take] at short; omega
  · rfl

theorem pieceByte_eq {first second : Nat} (small : first ≤ 127) (small' : second ≤ 127)
    (same : UInt8.ofNat first = UInt8.ofNat second) : first = second := by
  have numbers := congrArg UInt8.toNat same
  simp only [UInt8.toNat_ofNat', Nat.reducePow] at numbers
  omega

/-- Bytes in pieces can be taken off the front of two equal strings of bytes. -/
theorem taken_pieces (first second rest rest' : List UInt8)
    (same : writePieces first ++ rest = writePieces second ++ rest') :
    first = second ∧ rest = rest' := by
  by_cases small : first.length < 127 <;> by_cases small' : second.length < 127
  · rw [writePieces_last small, writePieces_last small'] at same
    simp only [List.cons_append, List.cons.injEq] at same
    exact List.append_inj same.2 (pieceByte_eq (by omega) (by omega) same.1)
  · rw [writePieces_last small, writePieces_more small'] at same
    simp only [List.cons_append, List.cons.injEq] at same
    have := pieceByte_eq (by omega) (by omega) same.1
    omega
  · rw [writePieces_more small, writePieces_last small'] at same
    simp only [List.cons_append, List.cons.injEq] at same
    have := pieceByte_eq (by omega) (by omega) same.1
    omega
  · rw [writePieces_more small, writePieces_more small'] at same
    simp only [List.cons_append, List.append_assoc, List.cons.injEq] at same
    obtain ⟨fronts, rests⟩ := List.append_inj same.2 (by simp only [List.length_take]; omega)
    obtain ⟨backs, ends⟩ := taken_pieces (first.drop 127) (second.drop 127) rest rest' rests
    have whole := congrArg₂ (· ++ ·) fronts backs
    exact ⟨by simpa [List.take_append_drop] using whole, ends⟩
termination_by first.length
decreasing_by simp only [List.length_drop]; omega

/-- As many strings in pieces can be taken off the front of two equal strings of bytes. -/
theorem taken_allPieces : (first second : List (List UInt8)) → first.length = second.length →
    {rest rest' : List UInt8} → writeAllPieces first ++ rest = writeAllPieces second ++ rest' →
      first = second ∧ rest = rest'
  | [], [], _, _, _, same => ⟨rfl, same⟩
  | [], _ :: _, lengths, _, _, _ => by simp at lengths
  | _ :: _, [], lengths, _, _, _ => by simp at lengths
  | head :: tail, head' :: tail', lengths, _, _, same => by
    simp only [writeAllPieces, List.append_assoc] at same
    obtain ⟨rfl, later⟩ := taken_pieces _ _ _ _ same
    obtain ⟨rfl, rests⟩ := taken_allPieces tail tail' (by simpa using lengths) later
    exact ⟨rfl, rests⟩

/-- The writing of bytes with more appended is so many full pieces of the bytes, then the writing
of what is after them. -/
theorem writePieces_append : ∀ (count : Nat) (bytes tail : List UInt8),
    bytes.length = 127 * count →
      writePieces (bytes ++ tail) = fullPieces count bytes ++ writePieces tail := by
  intro count
  induction count with
  | zero =>
    intro bytes tail full
    obtain rfl : bytes = [] := List.length_eq_zero_iff.mp (by omega)
    simp [fullPieces]
  | succ count ih =>
    intro bytes tail full
    have large : ¬ (bytes ++ tail).length < 127 := by simp only [List.length_append]; omega
    rw [writePieces_more large, fullPieces, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), ih _ _ (by simp only [List.length_drop]; omega)]
    simp

/-- As many ground types as written types. -/
theorem length_evalAll (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) : (types : List Ty) →
    (Ty.evalAll naturals families indices types).length = types.length
  | [] => by simp only [Ty.evalAll, List.length_nil]
  | _ :: rest => by
    simp only [Ty.evalAll, List.length_cons, length_evalAll naturals families indices rest]

/-- As many strings as arguments. -/
theorem argumentStrings_length : (types : List GroundTy) → (values : ElAll I.carrier types) →
    (argumentStrings I types values).length = types.length
  | [], _ => rfl
  | _ :: rest, (_, others) => congrArg (· + 1) (argumentStrings_length rest others)

/-- The bytes of an argument tell its values apart, where its format does. -/
theorem argumentBytes_injective (type : GroundTy)
    (apart : Function.Injective (writeValue I.formats 0 type)) :
    Function.Injective (argumentBytes I type) := by
  intro first second same
  cases type with
  | bytes => exact ByteArray.ext (Array.ext' same)
  | _ => exact apart same

/-- Arguments that are data are told by their bytes, where the format of each tells its values
apart. -/
theorem argumentStrings_injective : (types : List GroundTy) → GroundTy.isDataAll types = true →
    (∀ type ∈ types, type.isData = true → Function.Injective (writeValue I.formats 0 type)) →
    {first second : ElAll I.carrier types} →
    argumentStrings I types first = argumentStrings I types second → first = second
  | [], _, _, _, _, _ => rfl
  | type :: types, data, apart, (first, others), (second, others'), same => by
    obtain ⟨own, rest⟩ := Bool.and_eq_true_iff.mp data
    simp only [argumentStrings, List.cons.injEq] at same
    obtain rfl := argumentStrings_injective types rest
      (fun type inside => apart type (List.mem_cons_of_mem _ inside)) same.2
    exact Prod.ext (argumentBytes_injective type (apart type List.mem_cons_self own) same.1) rfl

/-- A tag is the tag of one key of a use, one unit, one list of arguments and one operation. -/
theorem tag_injective {use use' : UnitUse} {key key' : OperationKey}
    (same : tag use key = tag use' key') :
    use.key = use'.key ∧ use.unit = use'.unit ∧ use.arguments = use'.arguments ∧ key = key' := by
  simp only [tag, List.append_assoc] at same
  obtain ⟨keys, same⟩ := taken Key.read_write same
  obtain ⟨units, same⟩ := taken UnitName.read_write same
  obtain ⟨arguments, same⟩ := taken_naturals same
  exact ⟨keys, units, arguments, OperationKey.read_write.injective same⟩

end

/-! ## No input begins another -/

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- **No input begins another.** Where the input of an operation is the beginning of the input of
another, the two are one operation, of uses that differ at most in what answers what their unit
leaves open. The format of each argument is to tell its values apart, which every format does that
is read back (`Demonstrandum.writeValue_injective`). -/
theorem eq_of_prefix {use use' : UnitUse} {left right : Operation I} {first second : List UInt8}
    (apart : ∀ type ∈ parameterTypes I left, type.isData = true →
      Function.Injective (writeValue I.formats 0 type))
    (here : input I use left = some first) (there : input I use' right = some second)
    (begins : first <+: second) :
    (use.key = use'.key ∧ use.unit = use'.unit ∧ use.arguments = use'.arguments) ∧
      left = right := by
  obtain ⟨more, same⟩ := begins
  simp only [input, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at here there
  obtain ⟨data, count, -, rfl⟩ := here
  obtain ⟨-, count', -, rfl⟩ := there
  rw [← List.append_nil (write I use' right count')] at same
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := left
  obtain ⟨declaration', naturals', types', admitted', arguments'⟩ := right
  simp only [write, staticsWrite, argumentsWrite, List.append_assoc] at same
  obtain ⟨tags, same⟩ := taken bytes_readsBack same
  obtain ⟨keys, units, uses, operations⟩ := tag_injective tags
  refine ⟨⟨keys, units, uses⟩, ?_⟩
  have declared : declaration = declaration' := by
    have one := admitted
    have other := admitted'
    simp only [admits, Bool.and_eq_true, beq_iff_eq] at one other
    have both := one.1.1.1
    rw [show declaration.key = declaration'.key from operations, other.1.1.1] at both
    exact (Option.some.inj both).symm
  subst declared
  obtain ⟨strings, same⟩ := taken_allPieces _ _
    (by simp only [argumentStrings_length, parameterTypes, length_evalAll]) same
  obtain ⟨sameNaturals, same⟩ := taken_naturals same
  obtain ⟨lengths, same⟩ := taken natural_readsBack same
  obtain ⟨sameTypes, -⟩ := taken_types _ _ lengths same
  subst sameNaturals sameTypes
  obtain rfl := argumentStrings_injective _ data apart strings
  rfl

/-- **A hash goes on from where it was.** Where the one argument of an operation is bytes, its input
begins with the frame of its tag and the full pieces of any front of those bytes that has so many
times 127 of them. What stands there says nothing of the static values, of the number of bytes of
the reply or of the bytes after that front. -/
theorem write_of_front (use : UnitUse) (operation : Operation I) (count pieces : Nat)
    {front after : List UInt8} (full : front.length = 127 * pieces)
    (one : argumentStrings I (parameterTypes I operation) operation.arguments = [front ++ after]) :
    write I use operation count =
      (writeBytes (tag use operation.declaration.key) ++ fullPieces pieces front) ++
        (writePieces after ++ staticsWrite I operation ++ writeNatural count) := by
  simp only [write, argumentsWrite, one, writeAllPieces, writePieces_append pieces front after full,
    List.append_assoc, List.append_nil]

/-- **Of one deployment**: where the keys of the uses are in order, as those of a closed deployment
are, the input of an operation of a use begins the input of another only where the two uses and the
two operations are the same. -/
theorem eq_of_prefix_of_ordered {choices : DeploymentChoices} (ordered : choices.ordered = true)
    {use use' : UnitUse} (placed : use ∈ choices.all) (placed' : use' ∈ choices.all)
    {left right : Operation I} {first second : List UInt8}
    (apart : ∀ type ∈ parameterTypes I left, type.isData = true →
      Function.Injective (writeValue I.formats 0 type))
    (here : input I use left = some first) (there : input I use' right = some second)
    (begins : first <+: second) : use = use' ∧ left = right := by
  obtain ⟨⟨keys, -⟩, operations⟩ := eq_of_prefix apart here there begins
  have once : (choices.all.map (·.key)).Nodup := by
    simp only [DeploymentChoices.ordered, Bool.and_eq_true, decide_eq_true_eq] at ordered
    tauto
  exact ⟨List.inj_on_of_nodup_map once placed placed' keys, operations⟩

end

/-! ## Each reply is given by one string -/

section

variable {carrier : Carriers}

/-- The bytes that give a value of nested sequences of bytes. -/
def replyWrite : (type : GroundTy) → El carrier type → List UInt8
  | .bounded _, value => [.ofNat value.val]
  | .sequence _ item, value =>
    (List.ofFn fun position => replyWrite (item position) (value position)).flatten
  | _, _ => []
termination_by structural type => type

/-- The numbers of bytes of the items of a sequence that has a number of bytes. -/
theorem counts_of_sum {start count : Nat} : {counts : List (Option Nat)} →
    counts.foldl (fun total here => do pure ((← total) + (← here))) (some start) = some count →
      ∃ known : List Nat, counts = known.map some ∧ count = start + known.sum
  | [], same => ⟨[], rfl, by simpa using same.symm⟩
  | none :: rest, same => by
    have fails : ∀ rest : List (Option Nat),
        rest.foldl (fun total here => do pure ((← total) + (← here))) none = none := by
      intro rest
      induction rest with
      | nil => rfl
      | cons here rest ih => exact ih
    exact absurd (same.symm.trans (fails rest)) (by simp)
  | some here :: rest, same => by
    obtain ⟨known, rfl, rfl⟩ := counts_of_sum (counts := rest) (start := start + here) same
    exact ⟨here :: known, rfl, by simp [Nat.add_assoc]⟩

/-- A sequence that has a number of bytes has a number at each position, and theirs together. -/
theorem counts_of_sequence {length count : Nat} {item : Fin length → GroundTy}
    (counted : byteCount (.sequence length item) = some count) :
    ∃ counts : Fin length → Nat, (∀ position, byteCount (item position) = some (counts position)) ∧
      count = (List.ofFn counts).sum := by
  rw [byteCount] at counted
  obtain ⟨known, same, total⟩ := counts_of_sum counted
  have lengths : known.length = length := by simpa using (congrArg List.length same).symm
  subst lengths
  refine ⟨fun position => known[position], fun position => ?_, by simpa using total⟩
  simpa using congrArg (·[position.val]?) same

/-- What is read is the bytes of the value, and what is left are those after them. -/
theorem replyRead_canonical : (type : GroundTy) → (bytes : List UInt8) →
    (value : El carrier type) → (rest : List UInt8) →
    replyRead carrier type bytes = some (value, rest) → bytes = replyWrite type value ++ rest
  | .sequence _ item, bytes, value, rest, read => by
    rw [replyRead] at read
    rw [replyWrite]
    exact collect_canonical _ (fun position => replyWrite (item position))
      (fun position => replyRead_canonical (item position)) bytes value rest read
  | .bounded _, [], _, _, read => by simp [replyRead] at read
  | .bounded _, _ :: _, _, _, read => by
    simp only [replyRead, Option.dite_none_right_eq_some] at read
    obtain ⟨rfl, read⟩ := read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
    simp [replyWrite]
  | .bool, _, _, _, read | .nat, _, _, _, read | .bytes, _, _, _, read
  | .primitive _, _, _, _, read | .tuple _, _, _, _, read | .variant _, _, _, _, read
  | .handle _ _ _, _, _, _, read => by simp [replyRead] at read
termination_by structural type => type

/-- A value has as many bytes as its type. -/
theorem replyWrite_length : (type : GroundTy) → {count : Nat} → byteCount type = some count →
    (value : El carrier type) → (replyWrite type value).length = count
  | .sequence length item, count, counted, value => by
    obtain ⟨counts, each, rfl⟩ := counts_of_sequence counted
    rw [replyWrite, List.length_flatten, List.map_ofFn]
    congr 2
    funext position
    exact replyWrite_length (item position) (each position) (value position)
  | .bounded bound, count, counted, value => by
    simp only [byteCount, Option.ite_none_right_eq_some] at counted
    simpa [replyWrite] using Option.some.inj counted.2
  | .bool, _, counted, _ | .nat, _, counted, _ | .bytes, _, counted, _
  | .primitive _, _, counted, _ | .tuple _, _, counted, _ | .variant _, _, counted, _
  | .handle _ _ _, _, counted, _ => by simp [byteCount] at counted
termination_by structural type => type

/-- The bytes of a value give it back, whatever bytes follow them. -/
theorem replyRead_replyWrite : (type : GroundTy) → {count : Nat} → byteCount type = some count →
    (value : El carrier type) → (rest : List UInt8) →
    replyRead carrier type (replyWrite type value ++ rest) = some (value, rest)
  | .sequence length item, count, counted, value, rest => by
    obtain ⟨counts, each, rfl⟩ := counts_of_sequence counted
    let written := List.ofFn fun position => replyWrite (item position) (value position)
    have whole := collect_reads (fun position => replyRead carrier (item position)) value
      (fun index => (written.drop index).flatten ++ rest) (fun position => by
        have split : written.drop position.val =
            replyWrite (item position) (value position) :: written.drop (position.val + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [written])]
          simp [written]
        simp only [split, List.flatten_cons, List.append_assoc]
        exact replyRead_replyWrite (item position) (each position) (value position) _)
    simp only [List.drop_zero, written] at whole
    rw [List.drop_eq_nil_of_le (by simp)] at whole
    rw [replyWrite, replyRead]
    exact whole
  | .bounded bound, count, counted, value, rest => by
    simp only [byteCount, Option.ite_none_right_eq_some] at counted
    obtain ⟨rfl, -⟩ := counted
    simp only [replyWrite, replyRead, List.singleton_append, ↓reduceDIte]
    refine congrArg (fun found => some (found, rest)) (Fin.ext ?_)
    simp [Nat.mod_eq_of_lt value.isLt]
  | .bool, _, counted, _, _ | .nat, _, counted, _, _ | .bytes, _, counted, _, _
  | .primitive _, _, counted, _, _ | .tuple _, _, counted, _, _ | .variant _, _, counted, _, _
  | .handle _ _ _, _, counted, _, _ => by simp [byteCount] at counted
termination_by structural type => type

/-- Bytes that are not fewer than those of a value give one, and leave the bytes after it. -/
theorem replyRead_total : (type : GroundTy) → {count : Nat} → byteCount type = some count →
    (bytes : List UInt8) → count ≤ bytes.length →
    ∃ value : El carrier type, replyRead carrier type bytes = some (value, bytes.drop count)
  | .sequence length item, count, counted, bytes, enough => by
    obtain ⟨counts, each, rfl⟩ := counts_of_sequence counted
    let before := fun index => ((List.ofFn counts).take index).sum
    have next (position : Fin length) :
        before (position.val + 1) = before position.val + counts position := by
      simp only [before]
      rw [List.sum_take_succ _ _ (by simp)]
      simp
    have within (index : Nat) : before index ≤ bytes.length := by
      have parts := List.sum_take_add_sum_drop (List.ofFn counts) index
      exact Nat.le_trans (by simp only [before]; omega) enough
    have items (position : Fin length) : ∃ value : El carrier (item position),
        replyRead carrier (item position) (bytes.drop (before position.val)) =
          some (value, bytes.drop (before (position.val + 1))) := by
      have here := within (position.val + 1)
      rw [next] at here ⊢
      obtain ⟨value, read⟩ := replyRead_total (item position) (each position)
        (bytes.drop (before position.val)) (by rw [List.length_drop]; omega)
      exact ⟨value, by rw [read, List.drop_drop]⟩
    choose value reads using items
    have whole := collect_reads (fun position => replyRead carrier (item position)) value
      (fun index => bytes.drop (before index)) reads
    simp only [before, List.take_zero, List.sum_nil, List.drop_zero] at whole
    rw [List.take_of_length_le (by simp)] at whole
    exact ⟨value, by rw [replyRead]; exact whole⟩
  | .bounded bound, count, counted, bytes, enough => by
    simp only [byteCount, Option.ite_none_right_eq_some] at counted
    obtain ⟨rfl, counted⟩ := counted
    obtain rfl := Option.some.inj counted
    match bytes, enough with
    | byte :: rest, _ => exact ⟨byte.toFin, by simp [replyRead]⟩
  | .bool, _, counted, _, _ | .nat, _, counted, _, _ | .bytes, _, counted, _, _
  | .primitive _, _, counted, _, _ | .tuple _, _, counted, _, _ | .variant _, _, counted, _, _
  | .handle _ _ _, _, counted, _, _ => by simp [byteCount] at counted
termination_by structural type => type

theorem reply_eq_some_iff {type : GroundTy} {bytes : List UInt8} {value : El carrier type} :
    reply carrier type bytes = some value ↔ replyRead carrier type bytes = some (value, []) := by
  unfold reply
  split
  · rename_i read
    simp [read]
  · rename_i other
    exact ⟨fun same => (nomatch same), fun same => absurd same (other value)⟩

end

public section

variable {carrier : Carriers}

/-- A sequence whose items have one number of bytes each has that number for each item. -/
theorem byteCount_sequence {length each : Nat} {item : Fin length → GroundTy}
    (counted : ∀ position, byteCount (item position) = some each) :
    byteCount (.sequence length item) = some (length * each) := by
  have sum (start : Nat) : (List.replicate length (some each)).foldl
      (fun total here => do pure ((← total) + (← here))) (some start) =
        some (start + length * each) := by
    induction length generalizing start with
    | zero => simp
    | succ length ih =>
      rw [List.replicate_succ, List.foldl_cons]
      refine (ih (item := fun position => item position.succ) (fun position => counted _)
        (start + each)).trans ?_
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm each]
  rw [byteCount, funext counted, List.ofFn_const, sum, Nat.zero_add]

/-- A declared type whose sizes are numbers has that many bytes wherever it is used. -/
theorem byteCount_eval (naturals : List Nat) (families : List (List Nat → GroundTy)) :
    (type : Ty) → {count : Nat} → declaredCount type = some count → (indices : List Nat) →
      byteCount (type.eval naturals families indices) = some count
  | .bounded bound, _, counted, indices => by
    simp only [declaredCount, Option.ite_none_right_eq_some] at counted
    rw [Ty.eval, byteCount, Size.eval_of_literal? naturals indices counted.1, ite_eq_left rfl,
      counted.2]
  | .sequence item length, _, counted, indices => by
    rw [declaredCount] at counted
    split at counted
    · next items each number inside =>
      cases counted
      rw [Ty.eval, byteCount_sequence fun _ => byteCount_eval naturals families item inside _,
        Size.eval_of_literal? naturals indices number]
    · cases counted
  | .bool, _, counted, _ | .nat, _, counted, _ | .bytes, _, counted, _
  | .primitive _, _, counted, _ | .tuple _, _, counted, _ | .variant _, _, counted, _
  | .handle _ _ _, _, counted, _ | .parameter _ _, _, counted, _ => by
    simp [declaredCount] at counted

/-- **The strings that give a reply**, at a type whose reply is bytes: those that are as long as
the input says. -/
theorem exists_reply_iff {type : GroundTy} {count : Nat} (counted : byteCount type = some count)
    (bytes : List UInt8) :
    (∃ value, reply carrier type bytes = some value) ↔ bytes.length = count := by
  simp only [reply_eq_some_iff]
  constructor
  · rintro ⟨value, read⟩
    rw [replyRead_canonical type bytes value [] read, List.append_nil]
    exact replyWrite_length type counted value
  · rintro rfl
    obtain ⟨value, read⟩ := replyRead_total (carrier := carrier) type counted bytes (Nat.le_refl _)
    exact ⟨value, by rw [read, List.drop_length]⟩

/-- **Each reply is given by one string**, at a type whose reply is bytes. -/
theorem reply_from_one {type : GroundTy} {count : Nat} (counted : byteCount type = some count)
    (value : El carrier type) :
    ∃ bytes, ∀ other, reply carrier type other = some value ↔ other = bytes := by
  refine ⟨replyWrite type value, fun other => ?_⟩
  rw [reply_eq_some_iff]
  constructor
  · intro read
    rw [replyRead_canonical type other value [] read, List.append_nil]
  · rintro rfl
    have read := replyRead_replyWrite type counted value []
    rwa [List.append_nil] at read

end

end Demonstrandum.HashRule
