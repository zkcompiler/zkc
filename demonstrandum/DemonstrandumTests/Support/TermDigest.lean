module

public import Lean.Expr
public import Lean.Util.FoldConsts
public import Quod.Bytes.Digest
public import Quod.Bytes.Frame

/-!
# The digest of terms of Lean

The commands that say whether a declaration changed (`DemonstrandumTests.Support.RestsOn`) compare
digests of terms. The hash that Lean keeps with a term is made for its tables: it has 32 bits, and
of a numeral it sees the remainder at `2 ^ 64`. A key is a numeral, so a key changed before its last
eight bytes keeps that hash. Here a term is written as bytes with all that is in it, and the bytes
are hashed by SHA-256.

A name, a level, a term and a declaration is a record each: its kind, and then what it holds, a
numeral and a string in full, and a part of it by the place of the part's record. Parts whose
records have the same bytes have one record, so the bytes do not depend on how a term is shared in
memory, and their number is not that of the term written out. The pieces are those of canonical
bytes (`Quod.Bytes.Frame`).

A declaration is written with its name, with what it is (`Says`), and with its universe parameters
in their order: a term that names the declaration gives them values by position, so the order is
part of what the term says.

What is not written has no part in what a term means, and shows nowhere in the bytes: the names of
bound variables, whether an argument is implicit, the notes that Lean keeps in a term, and whether a
local definition is a `have`. A term with a free variable or a metavariable is refused: what it
means is not in it, and its name is another each time that the term is made.
-/

namespace DemonstrandumTests.Support.TermDigest

open Lean Quod.Datum Quod.Datum.Bytes

public section

/-! ## Declarations -/

/-- What a declaration says to a module that sees it. -/
inductive Says where
  /-- A definition: its type and its body. -/
  | definition (type body : Expr)
  /-- A proof: what it proves. Two proofs of one statement are equal, so the proof is no part. -/
  | proof (statement : Expr)
  /-- An inductive type: its type, how many of its arguments are parameters, and its constructors in
  their order. -/
  | inductiveType (type : Expr) (parameters : Nat) (constructors : List Name)
  /-- A constructor. Its type names the inductive type, which says the rest. -/
  | constructor (type : Expr)
  /-- The recursor of an inductive type, which its type names. -/
  | recursor (type : Expr)
  /-- A declaration that is no proof and whose body is not seen. -/
  | unseen (type : Expr)

/-- A declaration: its name, its universe parameters in their order, and what it says. -/
structure Declared where
  name : Name
  levels : List Name
  says : Says

/-- The declarations that a declaration names. -/
def Declared.names (whole : Declared) : List Name :=
  match whole.says with
  | .definition type body => type.getUsedConstants.toList ++ body.getUsedConstants.toList
  | .inductiveType type _ constructors => type.getUsedConstants.toList ++ constructors
  | .proof type | .constructor type | .recursor type | .unseen type => type.getUsedConstants.toList

/-! ## Records -/

/-- What is written so far: the bytes, the place of each record by its bytes, and the place of each
term that was met, so that a term that is shared is written once. -/
structure Written where
  bytes : ByteArray := .empty
  places : Std.HashMap ByteArray Nat := {}
  terms : Std.HashMap Expr Nat := {}

/-- Writing records, or why a term has none. -/
abbrev Writing := StateT Written (Except String)

/-- Gives the place of a record, its kind and then what it holds, and writes the record where none
with its bytes is written. -/
def record (kind : Nat) (holds : List (List UInt8)) : Writing Nat :=
  modifyGet fun written =>
    let bytes : ByteArray := ⟨(writeNatural kind ++ holds.flatten).toArray⟩
    match written.places[bytes]? with
    | some place => (place, written)
    | none =>
      let place := written.places.size
      (place, { written with
        bytes := written.bytes ++ bytes
        places := written.places.insert bytes place })

/-- The bytes of a string: its UTF-8 as a sequence of bytes. -/
def writeText (text : String) : List UInt8 :=
  writeBytes text.toUTF8.data.toList

/-- The place of a name. -/
def name : Name → Writing Nat
  | .anonymous => record 0 []
  | .str before last => do record 1 [writeNatural (← name before), writeText last]
  | .num before last => do record 2 [writeNatural (← name before), writeNatural last]

/-- The place of a level. -/
def level : Level → Writing Nat
  | .zero => record 3 []
  | .succ below => do record 4 [writeNatural (← level below)]
  | .max left right => do record 5 [writeNatural (← level left), writeNatural (← level right)]
  | .imax left right => do record 6 [writeNatural (← level left), writeNatural (← level right)]
  | .param named => do record 7 [writeNatural (← name named)]
  | .mvar _ => throw "a universe level is not determined"

/-- The place of a term. -/
def term (whole : Expr) : Writing Nat := do
  if let some place := (← get).terms[whole]? then return place
  let place ← match whole with
    | .bvar index => record 8 [writeNatural index]
    | .fvar _ => throw "a term has a free variable"
    | .mvar _ => throw "a part of a term is not determined"
    | .sort rank => do record 9 [writeNatural (← level rank)]
    | .const named levels => do
      record 10 [writeNatural (← name named), writeList writeNatural (← levels.mapM level)]
    | .app function argument => do
      record 11 [writeNatural (← term function), writeNatural (← term argument)]
    | .lam _ type body _ => do record 12 [writeNatural (← term type), writeNatural (← term body)]
    | .forallE _ type body _ => do
      record 13 [writeNatural (← term type), writeNatural (← term body)]
    | .letE _ type value body _ => do
      record 14 [writeNatural (← term type), writeNatural (← term value),
        writeNatural (← term body)]
    | .lit (.natVal value) => record 15 [writeNatural value]
    | .lit (.strVal value) => record 16 [writeText value]
    | .mdata _ inner => term inner
    | .proj type index inner => do
      record 17 [writeNatural (← name type), writeNatural index, writeNatural (← term inner)]
  modify fun written => { written with terms := written.terms.insert whole place }
  return place

/-- The place of a declaration. -/
def declaration (whole : Declared) : Writing Nat := do
  let first := [writeNatural (← name whole.name),
    writeList writeNatural (← whole.levels.mapM name)]
  match whole.says with
  | .definition type body => do
    record 18 (first ++ [writeNatural (← term type), writeNatural (← term body)])
  | .proof statement => do record 19 (first ++ [writeNatural (← term statement)])
  | .inductiveType type parameters constructors => do
    record 20 (first ++ [writeNatural (← term type), writeNatural parameters,
      writeList writeNatural (← constructors.mapM name)])
  | .constructor type => do record 21 (first ++ [writeNatural (← term type)])
  | .recursor type => do record 22 (first ++ [writeNatural (← term type)])
  | .unseen type => do record 23 (first ++ [writeNatural (← term type)])

/-- **The digest of a term with declarations**, the term being stated at universe parameters:
SHA-256 of the text `terms of Lean`, of the records of them all, and of a last one that says which
record is the term's, which are the names of its parameters in their order, and which are the
declarations'. A term that is not closed has none. -/
def digestOver (levels : List Name) (stated : Expr) (over : List Declared) :
    Except String Digest := do
  let write : Writing Nat := do
    let whole ← term stated
    record 24 [writeNatural whole, writeList writeNatural (← levels.mapM name),
      writeList writeNatural (← over.mapM declaration)]
  let (_, written) ← write.run {}
  return .ofBytes (writeText "terms of Lean" ++ written.bytes.data.toList)

end

end DemonstrandumTests.Support.TermDigest
