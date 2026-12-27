module

public import QuodLibrary.HashTree.Spec
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Theory.Hash.Tree
public import Demonstrandum.Semantics.Function
public import QuodLibraryTests.Support.Line

/-! A run of a process with no probability, against fixed functions in place of the hashes.

**Functions.** The seed of a line (`lineSeed`), the digest of a leaf (`leafDigest`) and the digest
of a node (`nodeDigest`) are at any widths of a slot and of a digest. Each byte of a node's digest
is a function of the bytes of its children at that place. The bytes of a leaf's digest go up by a
step, so at the step one they differ from place to place. At the step zero, for digests of one byte,
a digest does not name its place, so two digests of one value are equal by definition. Together the
two digests are the theory's hash of a tree (`treeFunctions`).

**Handlers.** A handler gives an operation its reply and says what the run notes of it (`Handler`).
There is one for the operations of a declaration (`Handler.at`), and by it one for the line's hash
at any function of a line (`lineHash`), one for a hash of bytes that gives a digest
(`bytesHash`) and one for the two hashes of a tree (`treeHashes`). Of two handlers the second
answers what the first does not (`Handler.or`), and the replies alone are fixed functions of the
operations (`Handler.functions`). The handler of a deployment of the line with a tree
as the commitment of a kind (`commitmentHashes`) takes the key of the use, the widths and the step.

**Run.** A run notes what is asked, in order: a line by its bytes, any other operation by a name
(`Asked`). An exit ends the run as its outcome, and an operation with no reply is a fault
(`run`). -/

namespace QuodLibraryTests.FixedRun

open Quod.Datum Demonstrandum OracleSpec OracleComp
open QuodLibrary (Digest)
open QuodLibrary.Digest (digest_values)
open QuodLibrary.HashTree (leafHash nodeHash)
open QuodLibrary.Transport (Seed seed_values)

@[expose] public section

/-! ## The functions in place of the hashes -/

/-- The seed of a line at an offset: at each byte of the slot at each place, the byte that a
function of the tests gives the line at the offset, `cellByte` unless another is given, with the
place and the position of the byte added. The offset chooses which coins a line gives. -/
def lineSeed {width capacity : Nat} (offset : Nat) (line : List UInt8)
    (byte : Nat → List UInt8 → Nat := cellByte) : Seed width capacity :=
  fun place position =>
    ⟨(byte offset line + place.val + position.val) % 256, Nat.mod_lt _ (by decide)⟩

/-- The digest whose first byte is given and whose every byte is a step above the one before it,
modulo 256. -/
def digestOf {width : Nat} (first : Nat) (step : Nat := 0) : Digest width := fun place =>
  ⟨(first + place.val * step) % 256, Nat.mod_lt _ (by decide)⟩

/-- The digest of a leaf at a step: its first byte is one more than the sum of the bytes of the
leaf. -/
def leafDigest {width : Nat} (bytes : List UInt8) (step : Nat := 0) : Digest width :=
  digestOf (bytes.foldl (fun sum byte => sum + byte.toNat) 1) step

/-- The digest of a node: at each place, three times the left byte there, the right byte there and
seven. -/
def nodeDigest {width : Nat} (left right : Digest width) : Digest width := fun place =>
  ⟨(3 * (left place).val + (right place).val + 7) % 256, Nat.mod_lt _ (by decide)⟩

/-- The two digests, the leaf's at a step, as the theory's hash of a tree. -/
def treeFunctions {width : Nat} (step : Nat := 0) :
    QueryImpl (TreeHash (List UInt8) (Digest width)) Id := ⟨fun
  | .inl bytes => leafDigest bytes step
  | .inr (left, right) => nodeDigest left right⟩

/-! ## What a run notes -/

/-- What a run notes of an operation: a line by its bytes, and any other operation by a name. -/
inductive Asked where
  | line (bytes : List UInt8)
  | named (name : String)
  deriving DecidableEq

/-- The lines noted, in order. -/
def linesOf (asked : List Asked) : List (List UInt8) :=
  asked.filterMap fun
    | .line bytes => some bytes
    | .named _ => none

/-- The names noted, in order. -/
def namesOf (asked : List Asked) : List String :=
  asked.filterMap fun
    | .line _ => none
    | .named name => some name

/-! ## Handlers -/

variable {v : Vocabulary} (J : Interpretation v)

/-- What a run notes of an operation, and its reply; none where it has no reply. -/
abbrev Handler := (operation : Operation J) → Option (Asked × El J.carrier operation.reply)

variable {J} in
/-- The handler of the operations of a declaration, by what it notes and replies at static values
and arguments. -/
def Handler.at (declaration : OperationDecl)
    (reply : (statics : Statics) → Arguments J.carrier statics declaration.parameters →
      Asked × Result J.carrier statics declaration.reply) : Handler J := fun operation =>
  if same : operation.declaration = declaration then
    let given := reply operation.statics
      (cast (congrArg (fun declared => Arguments J.carrier operation.statics declared.parameters)
        same) operation.arguments)
    some (given.1, cast (congrArg (fun declared =>
      Result J.carrier operation.statics declared.reply) same.symm) given.2)
  else none

variable {J} in
/-- Of two handlers, the first where it has a reply, and else the second. -/
def Handler.or (first second : Handler J) : Handler J := fun operation =>
  match first operation with
  | some given => some given
  | none => second operation

variable {J} in
/-- The replies of a handler alone, as fixed functions of the operations. -/
def Handler.functions (handler : Handler J) (operation : Operation J) :
    Option (El J.carrier operation.reply) :=
  (handler operation).map (·.2)

/-- The handler of the line's hash at the widths of a slot and of a seed, by the seed of a line. -/
def lineHash (width capacity : Nat) (seed : List UInt8 → Seed width capacity) : Handler J :=
  .at (QuodLibrary.Transport.hash width capacity) fun statics arguments =>
    let line := (show ByteArray × Unit from arguments).1.data.toList
    (.line line, cast (seed_values J.carrier width capacity _ statics.families) (seed line))

/-- The handler of a hash that takes bytes and gives a digest, noted by a name. -/
def bytesHash (width : Nat) (key : OperationKey) (name : String)
    (digest : List UInt8 → Digest width) : Handler J :=
  .at ⟨key, ⟨0, []⟩, [.bytes], QuodLibrary.Digest.digest width⟩ fun statics arguments =>
    (.named name, cast (digest_values J.carrier width _ statics.families)
      (digest (show ByteArray × Unit from arguments).1.data.toList))

/-- The handler of the two hashes of a tree under the key of a use, by the digest of a leaf, noted
as `leaf` and `node`. -/
def treeHashes (use : Key) (width : Nat) (leaf : List UInt8 → Digest width) : Handler J :=
  (bytesHash J width (leafHash use width).key "leaf" leaf).or <|
    .at (nodeHash use width) fun statics arguments =>
      let along := digest_values J.carrier width statics.naturals statics.families
      (.named "node", cast along
        (nodeDigest (cast along.symm arguments.1) (cast along.symm arguments.2.1)))

/-- The handler of a deployment of the line with a tree as the commitment of a kind, at the key of
the use, the widths of a slot, of a seed and of a digest, an offset of the line's hash and a step of
the digests. -/
def commitmentHashes (use : Key) (slot capacity digest offset : Nat) (step : Nat := 0) :
    Handler J :=
  (lineHash J slot capacity (lineSeed offset)).or (treeHashes J use digest (leafDigest · step))

/-! ## The run -/

variable {J} in
/-- A process run under a handler, noting what is asked, in order. An exit ends the run as its
outcome, and an operation with no reply is a fault. -/
def run (handler : Handler J) {α : Type} (process : Process J α) :
    StateM (List Asked) (Except Ending α) :=
  OracleComp.construct (C := fun _ => StateM (List Asked) (Except Ending α))
    (fun value => pure (.ok value))
    (fun node _ after =>
      match node, after with
      | .inl operation, after =>
        match handler operation with
        | some (asked, reply) => modify (· ++ [asked]) *> after reply
        | none => pure (.error .fault)
      | .inr which, _ => pure (.error which)) process

end

end QuodLibraryTests.FixedRun
