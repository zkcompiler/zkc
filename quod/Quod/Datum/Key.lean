module

/-!
# Keys

A key names something that the vocabulary declares and that is bound outside the datum: a
primitive type, a primitive function, an operation. It is part of the canonical bytes, because
an interpretation and an implementation are bound to it. The name of a definition, of a
parameter or of a field is not a key and is not in the bytes.

A key is a number: the bytes of its name, read as digits. Two keys are compared as two
numbers, which the kernel does in one step however long the names are; a comparison of two
strings there goes character by character. Every number is the key of exactly one sequence of
bytes, so the canonical bytes of a key are those bytes (`Quod.Codec.Key`).
-/

namespace Quod.Datum

@[expose] public section

/-- The key of a declaration of the vocabulary. Whether two keys are equal is decided by
evaluation, also in the kernel and also from another module: an interpretation is a function
of the key. -/
structure Key where
  /-- The bytes of the name as digits from 1 to 256, the first the most significant. No digit is
  zero, so a sequence of bytes and its number determine each other. -/
  code : Nat
  deriving DecidableEq

namespace Key

/-- The key of a sequence of bytes. -/
def ofBytes (bytes : ByteArray) : Key :=
  ⟨bytes.foldl (fun code byte => code * 256 + byte.toNat + 1) 0⟩

/-- The key of a name. `key% "name"` is the same key, as a numeral. -/
def ofName (name : String) : Key :=
  ofBytes name.toUTF8

/-- The digits of a code, the most significant first, before `done`. `fuel` is at least the
number of digits. -/
def digits : (fuel : Nat) → (code : Nat) → (done : List UInt8) → List UInt8
  | 0, _, done => done
  | fuel + 1, code, done =>
    if code = 0 then done
    else digits fuel ((code - 1) / 256) (((code - 1) % 256).toUInt8 :: done)

/-- The bytes that the key is of. -/
def bytes (key : Key) : ByteArray :=
  ⟨(digits (key.code.log2 / 8 + 1) key.code []).toArray⟩

/-- The key of a declaration of a use: the bytes of the use's key, a slash and the bytes of the
declaration's key, as `codeword/tree.leaf` of the hash of a leaf in the use `codeword`. Two uses
of one unit then declare its declarations under two keys. -/
def within (use key : Key) : Key :=
  ofBytes ⟨use.bytes.data ++ "/".toUTF8.data ++ key.bytes.data⟩

end Key

end

/-- `key% "name"` is the key of the name, written as the numeral that it is. -/
syntax:max (name := keyLiteral) "key% " str : term

macro_rules
  | `(key% $name:str) =>
    let code := name.getString.toUTF8.foldl (fun code byte => code * 256 + byte.toNat + 1) 0
    `(Quod.Datum.Key.mk $(Lean.Syntax.mkNumLit (toString code)))

/-! What follows is run as compiled code and is not exposed: how a key is shown. Nothing that
the kernel evaluates goes through it. The canonical bytes of a key are in `Quod.Codec.Key`. -/

public section

namespace Key

/-- The name, if the bytes of the key are text. For showing a key: whether bytes are text is
not a question that the kernel evaluates. -/
def name? (key : Key) : Option String :=
  String.fromUTF8? key.bytes

instance : Repr Key where
  reprPrec key _ :=
    match key.name? with
    | some name => "key% " ++ repr name
    | none => "Key.mk " ++ repr key.code

end Key

end

end Quod.Datum
