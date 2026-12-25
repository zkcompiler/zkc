module

public import Lean.Expr
public import Quod.Bytes.Digest
public import Quod.Bytes.Frame

/-!
# The digest of terms of Lean

The commands that say whether a declaration changed (`DemonstrandumTests.Support.RestsOn`) compare
digests of terms. The hash that Lean keeps with a term is made for its tables: it has 32 bits, and
of a numeral it sees the remainder at `2 ^ 64`. A key is a numeral, so a key changed before its last
eight bytes keeps that hash. Here a term is written as bytes with all that is in it, and the bytes
are hashed by SHA-256.

A name, a level and a term is a record each: its kind, and then what it holds, a numeral and a
string in full, and a part of it by the place of the part's record. Equal parts have one record, so
the bytes do not depend on how a term is shared in memory, and their number is not that of the term
written out. The pieces are those of canonical bytes (`Quod.Bytes.Frame`).

What is not written has no part in what a term means: the names of bound variables, whether an
argument is implicit, and the notes that Lean keeps in a term.
-/

namespace DemonstrandumTests.Support.TermDigest

open Lean Quod.Datum Quod.Datum.Bytes

public section

/-- What is written so far: the bytes, how many records they are, and the place of the record of each
name, level and term. -/
structure Written where
  bytes : ByteArray := .empty
  count : Nat := 0
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  terms : Std.HashMap Expr Nat := {}

/-- Writing records. -/
abbrev Writing := StateM Written

/-- Writes a record, its kind and then what it holds, and gives its place. -/
def record (kind : Nat) (holds : List (List UInt8)) : Writing Nat :=
  modifyGet fun written => (written.count, { written with
    count := written.count + 1
    bytes := (writeNatural kind :: holds).foldl (fun bytes piece => piece.foldl .push bytes)
      written.bytes })

/-- The place of a name. -/
def name (whole : Name) : Writing Nat := do
  if let some place := (← get).names[whole]? then return place
  let place ← match whole with
    | .anonymous => record 0 []
    | .str before last => do record 1 [writeNatural (← name before), writeText last]
    | .num before last => do record 2 [writeNatural (← name before), writeNatural last]
  modify fun written => { written with names := written.names.insert whole place }
  return place

/-- The place of a level. -/
def level (whole : Level) : Writing Nat := do
  if let some place := (← get).levels[whole]? then return place
  let place ← match whole with
    | .zero => record 3 []
    | .succ below => do record 4 [writeNatural (← level below)]
    | .max left right => do record 5 [writeNatural (← level left), writeNatural (← level right)]
    | .imax left right => do record 6 [writeNatural (← level left), writeNatural (← level right)]
    | .param named => do record 7 [writeNatural (← name named)]
    | .mvar open_ => do record 8 [writeNatural (← name open_.name)]
  modify fun written => { written with levels := written.levels.insert whole place }
  return place

/-- The place of a term. -/
def term (whole : Expr) : Writing Nat := do
  if let some place := (← get).terms[whole]? then return place
  let place ← match whole with
    | .bvar index => record 9 [writeNatural index]
    | .fvar free => do record 10 [writeNatural (← name free.name)]
    | .mvar open_ => do record 11 [writeNatural (← name open_.name)]
    | .sort rank => do record 12 [writeNatural (← level rank)]
    | .const named levels => do
      record 13 [writeNatural (← name named), writeList writeNatural (← levels.mapM level)]
    | .app function argument => do
      record 14 [writeNatural (← term function), writeNatural (← term argument)]
    | .lam _ type body _ => do record 15 [writeNatural (← term type), writeNatural (← term body)]
    | .forallE _ type body _ => do
      record 16 [writeNatural (← term type), writeNatural (← term body)]
    | .letE _ type value body _ => do
      record 17 [writeNatural (← term type), writeNatural (← term value),
        writeNatural (← term body)]
    | .lit (.natVal value) => record 18 [writeNatural value]
    | .lit (.strVal value) => record 19 [writeText value]
    | .mdata _ inner => term inner
    | .proj type index inner => do
      record 20 [writeNatural (← name type), writeNatural index, writeNatural (← term inner)]
  modify fun written => { written with terms := written.terms.insert whole place }
  return place

/-- **The digest of a term with declarations**, each a name with the terms that it says: SHA-256 of
the records of them all, and of a last one that says which record is the term's, and which are the
name's and the terms' of each declaration. -/
def digestOver (stated : Expr) (over : List (Name × List Expr)) : Digest :=
  let write : Writing Nat := do
    let whole ← term stated
    let said ← over.mapM fun (named, parts) => return (← name named, ← parts.mapM term)
    record 21 [writeNatural whole, writeList (fun (named, parts) =>
      writeNatural named ++ writeList writeNatural parts) said]
  .of "terms of Lean" (write.run {}).2.bytes.data.toList

end

end DemonstrandumTests.Support.TermDigest
