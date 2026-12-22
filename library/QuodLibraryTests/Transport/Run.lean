module

import QuodLibraryTests.Transport.Spec
import QuodLibraryTests.Transport.Programs
import QuodLibraryTests.Support.Line
import Quod.Datum.Check.Code
import Demonstrandum.Bridge.Line.Transport
import QuodLibrary.Transport.Law

/-! The run of the verifier of a line, against the line's reader and against what the theory
gives, on concrete proofs.

The library holds the transport unit alone (`QuodLibraryTests.Transport.Spec`). The hearing
program hears a Boolean, draws a Boolean coin and hears a second Boolean only where the coin
is true; the decision accepts where the first Boolean is true. Both are written by hand
(`QuodLibraryTests.Transport.Programs`). The hash is answered by the fixed function of the
tests (`QuodLibraryTests.cellByte`), whose coins do not depend on the root, and a run is read with
no probability: a handler answers the hash by that function and notes each line it is asked at,
and an exit ends the run.

The reader's side is the other side of the wrapper's equation (`lineProcess`): the guard, the
hearing program run under the line's reader at the root and the input of the tag, the
naturals and the claim, the check of bytes left, and the decision, run against the same fixed
function. The
theory's side is the reader of frames of chunks behind its guard, with the cell of a block at
the cell of the root, the input and the chunks heard before the block, answered by the same
function and noted the same way, on the hearing of the program read over chunks (`hearingOfBy`
at `chunkReader`), with the coins of a block drawn from the slots of the seed (`slotDraw` at
`slotCoin`), and then the decision on the claim and the transcript.

On each proof the three give the same outcome and ask the same lines in the same order, but
for a program that stops: the verifier in code and the reader stop, and the theory, whose
hearing is strict, rejects. A seed with no slot is a coin that misses: the block asks its cell
and draws no coin, and all three reject. One verifier at two lists of naturals, on one tag,
claim and proof, asks two different cells.

The sender of the line runs against the same fixed function: at the verifier's root it says the
chunks that the verifier hears and asks the lines that the verifier asks, and the verifier on its
proof accepts where the decision does. At another root it asks another line, and where the hash
is a function of the whole line its coin is another and the verifier rejects its proof. -/

namespace QuodLibraryTests.Transport.Run

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodLibraryTests.Transport.Spec (wide empty)
open QuodLibraryTests.Transport.Programs (heardType receiveBool hearing decision claimDecision
  root tag)

/-! ## The verifier, and the program with a stop -/

/-- The same program with a stop where it would hear its second Boolean. -/
def stopping : Def :=
  { hearing with
    body := .mk [
      receiveBool,
      .op .bool Core.coin.key ⟨[], [.bool]⟩ [],
      .branch (.variant [Core.unit, .bool]) .boolean 0 [
        .mk [.compute Core.unit (.tuple []),
          .compute (.variant [Core.unit, .bool]) (.inject 0 0)] 0,
        ending .stop (.variant [Core.unit, .bool])],
      .compute heardType (.tuple [2, 1, 0])] 0 }

def linked (verdict program : Def) (capacity : Nat) : Resolved :=
  lineInstance root 0 1 capacity (.mk program 0 [] [] [] []) (.mk verdict 0 [] [] [] []) 0
    [.bool, heardType, Core.unit] []

example : stopping.check = .ok () := by decide +kernel
example : (linked decision hearing 1).checked (vocabulary 1 1) = true := by decide +kernel
example : (linked decision hearing 0).checked (vocabulary 1 0) = true := by decide +kernel
example : (linked decision stopping 1).checked (vocabulary 1 1) = true := by decide +kernel
example : (linked claimDecision hearing 1).checked (vocabulary 1 1) = true := by decide +kernel

/-! ## A run with no probability -/

/-- The lines asked, in order. -/
abbrev Logged := StateM (List (List UInt8))

variable {capacity : Nat} {v : Vocabulary} (I : Interpretation v)

/-- The fixed function in place of the hash: every byte of the seed is the byte that a function
of the tests gives the line at an offset, `cellByte` unless another is given. The offset chooses
which coin a line gives. -/
def fixed (offset capacity : Nat) (line : List UInt8)
    (byte : Nat → List UInt8 → Nat := cellByte) : Seed 1 capacity :=
  fun _ _ => ⟨byte offset line % 256, Nat.mod_lt _ (by decide)⟩

/-- A seed in the universal form. -/
def seedValue (seed : Seed 1 capacity) : Val I.carrier :=
  .sequence (Array.ofFn fun slot => .sequence (Array.ofFn fun byte => .nat (seed slot byte).val))

/-- The line that the hash is asked at, and the seed as the operation's reply; none for any
other operation. -/
def answer (offset capacity : Nat) (operation : Operation I)
    (byte : Nat → List UInt8 → Nat := cellByte) :
    Option (List UInt8 × El I.carrier operation.reply) :=
  if operation.declaration.key = (hash 1 capacity).key then
    match encodeAll I.carrier _ operation.arguments with
    | [.bytes line] =>
      (decode I.carrier operation.reply
        (seedValue I (fixed offset capacity line.data.toList byte))).map (line.data.toList, ·)
    | _ => none
  else none

/-- A process run against the fixed function, noting each line asked. An exit ends the run
as its outcome, and any other operation is a fault. -/
def runFixed (offset capacity : Nat) {α : Type} (p : Process I α)
    (byte : Nat → List UInt8 → Nat := cellByte) : Logged (Except Ending α) :=
  OracleComp.construct (C := fun _ => Logged (Except Ending α)) (fun value => pure (.ok value))
    (fun node _ after =>
      match node, after with
      | .inl operation, after =>
        match answer I offset capacity operation byte with
        | some (line, reply) => modify (· ++ [line]) *> after reply
        | none => pure (.error .fault)
      | .inr which, _ => pure (.error which)) p

/-! ## The theory's side -/

/-- The cell of a block: the fixed function at the cell of the root, the input of the tag, no
natural and the claim's bytes, and the chunks heard before, noted. -/
def cell (offset capacity : Nat) (claimBytes : List UInt8) (before : List (List UInt8)) :
    Logged (Seed 1 capacity) := do
  let line := addressCell root.data.toList (taggedInput tag.data.toList [] claimBytes) before
  modify (· ++ [line])
  pure (fixed offset capacity line)

/-- What the theory gives on a claim and a proof: the guarded reader of chunks, and then the
decision on the claim and the transcript. A proof that is not read is a rejection, and so is
an end of the program with no result. -/
def theory (offset : Nat) (verdict : Def) (capacity : Nat) (program : Def) (claim : Bool)
    (proof : List UInt8) :
    Logged (Except Ending (Val I.carrier)) := do
  let claimBytes := writeValue I.formats 0 .bool claim
  match ← chunkFrames.guarded (slotDraw (Fin 1 → Fin 256) capacity (slotCoin I 1))
      (cell offset capacity claimBytes)
      (hearingOfBy I (chunkReader I 0) (meaning I (.mk program 0 [] [] [] []) [] [.bool claim]))
      proof with
  | none => pure (.error .reject)
  | some (_, heard) =>
    runFixed I offset capacity (meaning I (.mk verdict 0 [] [] [] []) [] [.bool claim, heard])

/-- What the verifier in code gives on a tag, a claim and a proof. -/
def code (offset : Nat) (verdict : Def) (capacity : Nat) (program : Def) (claim : Bool)
    (proof : List UInt8) (byte : Nat → List UInt8 → Nat := cellByte) :
    Logged (Except Ending (Val I.carrier)) :=
  runFixed I offset capacity (meaning I (linked verdict program capacity) []
    [.bytes tag, .bool claim, .bytes ⟨proof.toArray⟩]) byte

/-- What the line's reader gives at a root on the tag, a claim and a proof: the other side of
the wrapper's equation, run against the same fixed function. -/
def readAt (at_ : ByteArray) (offset : Nat) (verdict : Def) (capacity : Nat)
    (admitted : admits v (hash 1 capacity) [] [] = true) (program : Def) (claim : Bool)
    (proof : List UInt8) : Logged (Except Ending (Val I.carrier)) :=
  runFixed I offset capacity (lineProcess I 0 admitted at_.data.toList
    (lineInput I 0 [] .bool tag claim) (meaning I (.mk program 0 [] [] [] []) [] [.bool claim])
    (fun heard => meaning I (.mk verdict 0 [] [] [] []) [] [.bool claim, heard]) proof)

/-- What the line's reader gives at the root of the verifier in code. -/
abbrev read := readAt I root

/-- The end of a run, with the lines it asked: none where it gave a value. -/
def seen (run : Logged (Except Ending (Val I.carrier))) : Option Ending × List (List UInt8) :=
  let (outcome, asked) := run.run []
  (match outcome with
    | .ok _ => none
    | .error which => some which, asked)

/-! ## The cases -/

abbrev W := wide.interpretation
abbrev E := empty.interpretation

theorem admittedW : admits (vocabulary 1 1) (hash 1 1) [] [] = true := by decide +kernel
theorem admittedE : admits (vocabulary 1 0) (hash 1 0) [] [] = true := by decide +kernel

/-- The cell of the root, the input of the tag, no natural and the claim's bytes, and the
chunks heard before a block. -/
def lineOf (claim : Bool) (before : List (List UInt8)) : List UInt8 :=
  addressCell [7] (taggedInput [9, 7] [] [if claim then 1 else 0]) before

-- The cell is the frame of the root, the frame of the input, which is the frames of the tag, of
-- the naturals (none) and of the claim's bytes, and the frames of the chunks heard. The coin of
-- the one block: the sum of the bytes after the frame of the root is odd under the claim false
-- and even under the claim true, so the coin is true under the first and false under the second.
example : lineOf false [[1]] = [1, 7, 6, 2, 9, 7, 0, 1, 0, 1, 1] ∧
    lineOf true [[1]] = [1, 7, 6, 2, 9, 7, 0, 1, 1, 1, 1] := by
  decide

/-! ### A well-formed proof that is accepted, on each branch of the coin -/

-- The coin is false: one chunk, the Boolean true.
example : seen W (code W 0 decision 1 hearing true [1, 1]) = (none, [lineOf true [[1]]]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 1]) = seen W (theory W 0 decision 1 hearing true [1, 1]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 1]) =
    seen W (read W 0 decision 1 admittedW hearing true [1, 1]) := by
  decide +kernel

-- The coin is true: two chunks, the second heard after the coin.
example : seen W (code W 0 decision 1 hearing false [1, 1, 1, 0]) = (none, [lineOf false [[1]]]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing false [1, 1, 1, 0]) =
    seen W (theory W 0 decision 1 hearing false [1, 1, 1, 0]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing false [1, 1, 1, 0]) =
    seen W (read W 0 decision 1 admittedW hearing false [1, 1, 1, 0]) := by
  decide +kernel

-- The control: the reader at another root asks another line, so it is not the verifier in code
-- at this root.
example : seen W (code W 0 decision 1 hearing true [1, 1]) ≠
    seen W (readAt W ⟨#[8]⟩ 0 decision 1 admittedW hearing true [1, 1]) := by
  decide +kernel

/-! ### A well-formed proof that the decision rejects -/

-- The first Boolean is false; the coin is true and the second chunk is heard.
example : seen W (code W 0 decision 1 hearing true [1, 0, 1, 1]) = (some .reject, [lineOf true [[0]]]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 0, 1, 1]) =
    seen W (theory W 0 decision 1 hearing true [1, 0, 1, 1]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 0, 1, 1]) =
    seen W (read W 0 decision 1 admittedW hearing true [1, 0, 1, 1]) := by
  decide +kernel

/-! ### Bytes that are no frames -/

-- A chunk, and then a length past the end: rejected before any hash.
example : seen W (code W 0 decision 1 hearing true [1, 1, 5]) = (some .reject, []) := by decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 1, 5]) =
    seen W (theory W 0 decision 1 hearing true [1, 1, 5]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 1, 5]) =
    seen W (read W 0 decision 1 admittedW hearing true [1, 1, 5]) := by
  decide +kernel

-- Without the guard, the reader that reads as it hears asks the cell of the block before it
-- meets the bad length.
example : ((stream (slotDraw (Fin 1 → Fin 256) 1 (slotCoin W 1)) (cell 0 1 [1]) chunkFrames.next
      (hearingOfBy W (chunkReader W 0) (meaning W (.mk hearing 0 [] [] [] []) [] [.bool true]))
      [] none
      [1, 1, 5]).run []).2 = [lineOf true [[1]]] := by
  decide +kernel

/-! ### A well-formed proof with one chunk too many -/

-- The coin is false, so a second chunk is left unread.
example : seen W (code W 0 decision 1 hearing true [1, 1, 1, 1]) = (some .reject, [lineOf true [[1]]]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 1, 1, 1]) =
    seen W (theory W 0 decision 1 hearing true [1, 1, 1, 1]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 1, 1, 1]) =
    seen W (read W 0 decision 1 admittedW hearing true [1, 1, 1, 1]) := by
  decide +kernel

/-! ### A well-formed proof with one chunk too few -/

-- The coin is true, and no chunk is left for the second Boolean.
example : seen W (code W 0 decision 1 hearing false [1, 1]) = (some .reject, [lineOf false [[1]]]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing false [1, 1]) = seen W (theory W 0 decision 1 hearing false [1, 1]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing false [1, 1]) =
    seen W (read W 0 decision 1 admittedW hearing false [1, 1]) := by
  decide +kernel

/-! ### A chunk that is not exactly a value of its type -/

-- A Boolean with a byte after it, and a byte that is no Boolean: rejected where heard, before
-- the hash of the block.
example : seen W (code W 0 decision 1 hearing true [2, 1, 0]) = (some .reject, []) := by decide +kernel
example : seen W (code W 0 decision 1 hearing true [2, 1, 0]) =
    seen W (theory W 0 decision 1 hearing true [2, 1, 0]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing true [2, 1, 0]) =
    seen W (read W 0 decision 1 admittedW hearing true [2, 1, 0]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 2]) = (some .reject, []) := by decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 2]) = seen W (theory W 0 decision 1 hearing true [1, 2]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 2]) =
    seen W (read W 0 decision 1 admittedW hearing true [1, 2]) := by
  decide +kernel

/-! ### A seed with no slot -/

-- The block of one coin asks its cell and has no coin.
example : seen E (code E 0 decision 0 hearing true [1, 1]) = (some .reject, [lineOf true [[1]]]) := by
  decide +kernel
example : seen E (code E 0 decision 0 hearing true [1, 1]) = seen E (theory E 0 decision 0 hearing true [1, 1]) := by
  decide +kernel
example : seen E (code E 0 decision 0 hearing true [1, 1]) =
    seen E (read E 0 decision 0 admittedE hearing true [1, 1]) := by
  decide +kernel

/-! ### A decision that reads the claim

The decision accepts where the claim is `true` or the guess is the coin. The coin of a line is
the parity of the offset and the sum of its bytes after the frame of the root, so the offset chooses
whether the guess of a proof is the coin. -/

-- The false claim with the guess `false`, which is the coin: accepted.
example : seen W (code W 0 claimDecision 1 hearing false [1, 0]) =
    (none, [lineOf false [[0]]]) := by
  decide +kernel
example : seen W (code W 0 claimDecision 1 hearing false [1, 0]) =
    seen W (theory W 0 claimDecision 1 hearing false [1, 0]) := by
  decide +kernel
example : seen W (code W 0 claimDecision 1 hearing false [1, 0]) =
    seen W (read W 0 claimDecision 1 admittedW hearing false [1, 0]) := by
  decide +kernel

-- The same guess under the other coin: the second chunk is heard, and the decision rejects.
example : seen W (code W 1 claimDecision 1 hearing false [1, 0, 1, 1]) =
    (some .reject, [lineOf false [[0]]]) := by
  decide +kernel
example : seen W (code W 1 claimDecision 1 hearing false [1, 0, 1, 1]) =
    seen W (theory W 1 claimDecision 1 hearing false [1, 0, 1, 1]) := by
  decide +kernel
example : seen W (code W 1 claimDecision 1 hearing false [1, 0, 1, 1]) =
    seen W (read W 1 claimDecision 1 admittedW hearing false [1, 0, 1, 1]) := by
  decide +kernel

-- The true claim with a guess that is not the coin: accepted.
example : seen W (code W 0 claimDecision 1 hearing true [1, 0, 1, 0]) =
    (none, [lineOf true [[0]]]) := by
  decide +kernel
example : seen W (code W 0 claimDecision 1 hearing true [1, 0, 1, 0]) =
    seen W (theory W 0 claimDecision 1 hearing true [1, 0, 1, 0]) := by
  decide +kernel
example : seen W (code W 0 claimDecision 1 hearing true [1, 0, 1, 0]) =
    seen W (read W 0 claimDecision 1 admittedW hearing true [1, 0, 1, 0]) := by
  decide +kernel

/-! ### The steps of the package against the reader

The law of the package at one operation, at concrete states: the package's step from the state
that a reader's state stands for, and the reader's step projected, give the same end or answer
and state and ask the same lines. At `coin`, from a closed block (the block is opened by one hash
at the cell of the chunks heard), from an open block, and past the capacity of the seed (a coin
that misses); at `receive`, a chunk that is a value, and one with a byte left. -/

theorem coinAdmitted : admits (vocabulary 1 1) Core.coin [] [.bool] = true := by decide +kernel
theorem receiveAdmitted : admits (vocabulary 1 1) Core.receive [] [.bool] = true := by
  decide +kernel

/-- `coin` at the Booleans. -/
def coinAt : Operation W := ⟨Core.coin, [], [.bool], coinAdmitted, ()⟩

/-- `receive` at the Booleans. -/
def receiveAt : Operation W := ⟨Core.receive, [], [.bool], receiveAdmitted, ()⟩

/-- What a state of the package says: the bytes left, the line, and the position of the next
coin of an open block. -/
def stateView : Val W.carrier → Option (List UInt8 × List UInt8 × Option Nat)
  | .tuple [.bytes rest, .bytes line, .inject 0 _] =>
    some (rest.data.toList, line.data.toList, none)
  | .tuple [.bytes rest, .bytes line, .inject 1 (.tuple [_, .nat next])] =>
    some (rest.data.toList, line.data.toList, some next)
  | _ => none

/-- A step, seen: its end, or its answer where it is a Boolean and what the state it leaves
says, with the lines asked. -/
structure Step where
  ended : Option Ending
  answer : Option Bool
  state : Option (List UInt8 × List UInt8 × Option Nat)
  asked : List (List UInt8)
  deriving DecidableEq

def stepSeen (run : Logged (Except Ending (Val W.carrier × Val W.carrier))) : Step :=
  let (outcome, asked) := run.run []
  match outcome with
  | .ok (answer, state) =>
    ⟨none, (match answer with
      | .bool bit => some bit
      | _ => none), stateView state, asked⟩
  | .error which => ⟨some which, none, none, asked⟩

/-- The input of the tag, no natural and a claim. -/
def inputOf (claim : Bool) : List UInt8 := lineInput W 0 [] .bool tag claim

/-- An answer of a step in the universal form. -/
def universal {σ : Type} (operation : Operation W) (answer : El W.carrier operation.reply × σ) :
    Val W.carrier × σ :=
  (encode W.carrier operation.reply answer.1, answer.2)

/-- The package's step, from the state that a reader's state stands for. -/
def packageStep (operation : Operation W) (claim : Bool) (state : ReaderState (Seed 1 1)) :
    Logged (Except Ending (Val W.carrier × Val W.carrier)) :=
  match lineHandler W 1 1 0 with
  | .ok handler => runFixed W 0 1 (universal operation <$>
      (underPackage W handler (.inl operation)).run
        (packageState W 1 1 root.data.toList (inputOf claim) state))
  | .error which => pure (.error which)

/-- The reader's step, at a root, projected to the package's state. -/
def readerStep (at_ : ByteArray) (operation : Operation W) (claim : Bool)
    (state : ReaderState (Seed 1 1)) : Logged (Except Ending (Val W.carrier × Val W.carrier)) :=
  runFixed W 0 1 (universal operation <$>
    (Prod.map id (packageState W 1 1 root.data.toList (inputOf claim)) <$>
      (lineTheory W 0 admittedW at_.data.toList (inputOf claim) (.inl operation)).run state))

-- `coin` from a closed block: one hash at the cell of the chunk heard, the coin of its first
-- slot, and the block open at the next position.
example : stepSeen (packageStep coinAt false ⟨[[1]], none, [1, 0]⟩) =
    ⟨none, some true, some ([1, 0], lineOf false [[1]], some 1), [lineOf false [[1]]]⟩ := by
  decide +kernel
example : stepSeen (packageStep coinAt false ⟨[[1]], none, [1, 0]⟩) =
    stepSeen (readerStep root coinAt false ⟨[[1]], none, [1, 0]⟩) := by
  decide +kernel

-- `coin` from an open block: no hash, the coin of the slot at the position.
example : stepSeen (packageStep coinAt true ⟨[[1]], some (fixed 0 1 [3], 0), []⟩) =
    ⟨none, some true, some ([], lineOf true [[1]], some 1), []⟩ := by
  decide +kernel
example : stepSeen (packageStep coinAt true ⟨[[1]], some (fixed 0 1 [3], 0), []⟩) =
    stepSeen (readerStep root coinAt true ⟨[[1]], some (fixed 0 1 [3], 0), []⟩) := by
  decide +kernel

-- `coin` past the capacity of the seed: no coin, a rejection.
example : stepSeen (packageStep coinAt true ⟨[[1]], some (fixed 0 1 [3], 1), []⟩) =
    ⟨some .reject, none, none, []⟩ := by
  decide +kernel
example : stepSeen (packageStep coinAt true ⟨[[1]], some (fixed 0 1 [3], 1), []⟩) =
    stepSeen (readerStep root coinAt true ⟨[[1]], some (fixed 0 1 [3], 1), []⟩) := by
  decide +kernel

-- `coin` at a type that one slot cannot give: a pair of Booleans from a slot of one byte. The
-- cell is asked, the slot is taken, and the read of the coin fails: a rejection on both sides.
theorem pairAdmitted : admits (vocabulary 1 1) Core.coin [] [.tuple [.bool, .bool]] = true := by
  decide +kernel

/-- `coin` at the pairs of Booleans. -/
def pairAt : Operation W := ⟨Core.coin, [], [.tuple [.bool, .bool]], pairAdmitted, ()⟩

example : stepSeen (packageStep pairAt false ⟨[[1]], none, [1, 0]⟩) =
    ⟨some .reject, none, none, [lineOf false [[1]]]⟩ := by
  decide +kernel
example : stepSeen (packageStep pairAt false ⟨[[1]], none, [1, 0]⟩) =
    stepSeen (readerStep root pairAt false ⟨[[1]], none, [1, 0]⟩) := by
  decide +kernel

-- `receive`: the chunk is a Boolean, appended to the line, and the block is closed.
example : stepSeen (packageStep receiveAt true ⟨[], some (fixed 0 1 [3], 0), [1, 1, 1, 0]⟩) =
    ⟨none, some true, some ([1, 0], lineOf true [[1]], none), []⟩ := by
  decide +kernel
example : stepSeen (packageStep receiveAt true ⟨[], some (fixed 0 1 [3], 0), [1, 1, 1, 0]⟩) =
    stepSeen (readerStep root receiveAt true ⟨[], some (fixed 0 1 [3], 0), [1, 1, 1, 0]⟩) := by
  decide +kernel

-- `receive` of a chunk with a byte after the Boolean: a rejection.
example : stepSeen (packageStep receiveAt true ⟨[], none, [2, 1, 0]⟩) =
    ⟨some .reject, none, none, []⟩ := by
  decide +kernel
example : stepSeen (packageStep receiveAt true ⟨[], none, [2, 1, 0]⟩) =
    stepSeen (readerStep root receiveAt true ⟨[], none, [2, 1, 0]⟩) := by
  decide +kernel

-- The control: the reader at another root asks another line, so it is not the package's step
-- from the state that this reader's state stands for.
example : stepSeen (packageStep coinAt false ⟨[[1]], none, [1, 0]⟩) ≠
    stepSeen (readerStep ⟨#[8]⟩ coinAt false ⟨[[1]], none, [1, 0]⟩) := by
  decide +kernel

/-! ### The writer of a proof

The sender of the program says a Boolean, hears the coin of the block and says a second Boolean
where the coin is true. The writer, with the reader's cell and slots, gives the bytes of a
proof: the frames of what was said. The verifier in code accepts that proof and asks the lines
that the writer asked. -/

theorem sendAdmitted : admits (vocabulary 1 1) Core.send [] [.bool] = true := by decide +kernel
theorem getCoinAdmitted : admits (vocabulary 1 1) Core.getCoin [] [.bool] = true := by
  decide +kernel

/-- `send` of a Boolean. -/
def saying (bit : Bool) : Operation W := ⟨Core.send, [], [.bool], sendAdmitted, (bit, ())⟩

/-- `getCoin` at the Booleans. -/
def hearsCoin : Operation W := ⟨Core.getCoin, [], [.bool], getCoinAdmitted, ()⟩

/-- The sender: the first Boolean, the coin, and the second where the coin is true. -/
def sender (first second : Bool) : Process W Unit := do
  let _ ← perform (saying first)
  let coin : Bool ← perform hearsCoin
  if coin then
    let _ ← perform (saying second)
  pure ()

/-- The proof that the writer gives for a claim, with the lines it asked. -/
def written (claim first second : Bool) : Option (List UInt8) × List (List UInt8) :=
  let (outcome, asked) := (runFixed W 0 1 ((simulateQ (lineWriter W 0
      (slotDraw (Fin 1 → Fin 256) 1 (slotCoin W 1))
      (lineCell W admittedW root.data.toList (inputOf claim))) (sender first second)).run
        ⟨[], none⟩)).run []
  (match outcome with
    | .ok (_, state) => some state.proof
    | .error _ => none, asked)

-- Under the claim false the coin is true, and both Booleans are said; the verifier in code
-- accepts the proof, asking the same line.
example : written false true false = (some [1, 1, 1, 0], [lineOf false [[1]]]) := by
  decide +kernel
example : seen W (code W 0 decision 1 hearing false [1, 1, 1, 0]) =
    (none, (written false true false).2) := by
  decide +kernel

-- Under the claim true the coin is false, and only the first is said.
example : written true true false = (some [1, 1], [lineOf true [[1]]]) := by decide +kernel
example : seen W (code W 0 decision 1 hearing true [1, 1]) = (none, (written true true false).2) := by
  decide +kernel

/-! ### A program that stops

Where the program stops, the verifier in code stops, which is no rejection, and so does the
line's reader: the wrapper's equation holds of every program. The theory rejects: its hearing
reads the stop as a rejection, with bytes left or not. Neither is an acceptance, and the cells
asked are the same. So the fusion of the reader with the stream is an equation of the two with
every end read as a rejection (`Demonstrandum.rejecting`), which is what an observation of
acceptance reads, and it holds of this program too. -/

example : seen W (code W 0 decision 1 stopping false [1, 1, 1, 1]) = (some .stop, [lineOf false [[1]]]) := by
  decide +kernel
example : seen W (theory W 0 decision 1 stopping false [1, 1, 1, 1]) =
    (some .reject, [lineOf false [[1]]]) := by
  decide +kernel
example : (seen W (code W 0 decision 1 stopping false [1, 1])).1 = some .stop := by
  decide +kernel
example : (seen W (theory W 0 decision 1 stopping false [1, 1])).1 = some .reject := by
  decide +kernel
example : (seen W (code W 0 decision 1 stopping false [1, 1])).2 =
    (seen W (theory W 0 decision 1 stopping false [1, 1])).2 := by
  decide +kernel
example : seen W (code W 0 decision 1 stopping false [1, 1, 1, 1]) =
    seen W (read W 0 decision 1 admittedW stopping false [1, 1, 1, 1]) := by
  decide +kernel
example : seen W (code W 0 decision 1 stopping false [1, 1]) =
    seen W (read W 0 decision 1 admittedW stopping false [1, 1]) := by
  decide +kernel

/-! ## Two lists of naturals

The verifier of the tests at one natural: the hearing program and the decision each take it as
their own and run at none. At two lists of naturals and one tag, claim and proof, the verifier
in code asks two different cells, each the cell of the root, the input of the tag, its naturals
and the claim's bytes, and the chunk heard. -/

/-- The verifier of the tests at one natural. -/
def oneNatural : Resolved :=
  lineInstance root 0 1 1 (.mk hearing 1 [] [] [] []) (.mk decision 1 [] [] [] []) 1
    [.bool, heardType, Core.unit] []

/-- The run of the verifier at one natural, on the tag, the claim true and one chunk. -/
def runAt (naturals : List Nat) : Option Ending × List (List UInt8) :=
  seen W (runFixed W 0 1 (meaning W oneNatural naturals
    [.bytes tag, .bool true, .bytes ⟨#[1, 1]⟩]))

example : oneNatural.checked (vocabulary 1 1) = true := by decide +kernel
example : (runAt [1]).2 = [addressCell root.data.toList (taggedInput tag.data.toList [1] [1])
    [[1]]] := by
  decide +kernel
example : (runAt [2]).2 = [addressCell root.data.toList (taggedInput tag.data.toList [2] [1])
    [[1]]] := by
  decide +kernel
example : (runAt [1]).2 ≠ (runAt [2]).2 := by decide +kernel
-- By the theorem, at every tag, claim and chunks heard.
example (key key' : (List UInt8 × Bool) × List (List UInt8)) :
    taggedLine W root 0 [1] .bool key ≠ taggedLine W root 0 [2] .bool key' :=
  taggedLine_naturals W root 0 (by decide) .bool key key'

/-! ## The sender, and the verifier on its proof

The speaker is the prover of the hearing program, written by hand: of the claim and a
Boolean witness, it says the witness, hears the coin, and says the witness again where the coin
is true. The sender at the verifier's root runs it against the same fixed function, and asks the
line that the verifier asks; the verifier on the sender's proof asks it again and accepts where
the decision does, on either branch of the coin. The sender at another root asks another line.
The control, at the function of the whole line (`wholeLineByte`): the coin of that line is the
other one, so the sender says a second chunk where the verifier hears none, or none where it
hears one, and the verifier rejects. -/

/-- The prover of the hearing program: it says its witness, hears the coin and, where the coin
is true, says its witness again. -/
def speaker : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .bool], Core.unit, [Core.send.key, Core.getCoin.key]⟩
  body := .mk [
    .op Core.unit Core.send.key ⟨[], [.bool]⟩ [0],
    .op .bool Core.getCoin.key ⟨[], [.bool]⟩ [],
    .branch Core.unit .boolean 0 [
      .mk [.compute Core.unit (.tuple [])] 0,
      .mk [.op Core.unit Core.send.key ⟨[], [.bool]⟩ [2]] 0]] 0

/-- The sender at a root around the speaker, at one slot of one byte. -/
def senderAt (at_ : ByteArray) : Resolved :=
  senderInstance at_ 0 1 1 (.mk speaker 0 [] [] [] []) 0 0 [.bool, .bool, Core.unit] []

example : speaker.check = .ok () := by decide +kernel
example : (senderAt root).checked (vocabulary 1 1) false = true := by decide +kernel

/-- What the sender at a root gives on the tag, a claim and a witness, against the fixed
function at an offset. -/
def sent (at_ : ByteArray) (offset : Nat) (claim witness : Bool)
    (byte : Nat → List UInt8 → Nat := cellByte) : Logged (Except Ending (Val W.carrier)) :=
  runFixed W offset 1 (meaning W (senderAt at_) [] [.bytes tag, .bool claim, .bool witness]) byte

/-- The bytes of the proof that a run of the sender gives, and none where it gives no bytes. -/
def proofOf (run : Logged (Except Ending (Val W.carrier))) : Option (List UInt8) :=
  match run.run' [] with
  | .ok (.bytes proof) => some proof.data.toList
  | _ => none

/-- The sender at a root and then the verifier in code on its proof, against the same fixed
function: a fault where the sender gives no bytes. -/
def roundTrip (at_ : ByteArray) (offset : Nat) (claim witness : Bool)
    (byte : Nat → List UInt8 → Nat := cellByte) : Logged (Except Ending (Val W.carrier)) := do
  match ← sent at_ offset claim witness byte with
  | .ok (.bytes proof) => code W offset decision 1 hearing claim proof.data.toList byte
  | _ => pure (.error .fault)

-- At the offset 0 the coin is false: the sender says one chunk, the witness, and asks the line
-- of that chunk; the verifier asks the same line and accepts.
example : proofOf (sent root 0 true true) = some [1, 1] := by decide +kernel
example : seen W (roundTrip root 0 true true) =
    (none, [lineOf true [[1]], lineOf true [[1]]]) := by decide +kernel
-- At the offset 1 the coin is true: the sender says the witness twice, and the verifier hears
-- both and accepts.
example : proofOf (sent root 1 true true) = some [1, 1, 1, 1] := by decide +kernel
example : seen W (roundTrip root 1 true true) =
    (none, [lineOf true [[1]], lineOf true [[1]]]) := by decide +kernel
-- The decision rejects the witness false, which the sender says: the line is the sender's.
example : (seen W (roundTrip root 0 true false)).1 = some .reject := by decide +kernel

-- The sender at another root asks the cell of that root, and the verifier the cell of its own.
example : (seen W (roundTrip ⟨#[8]⟩ 0 true true)).2 =
    [addressCell [8] (taggedInput [9, 7] [] [1]) [[1]], lineOf true [[1]]] := by decide +kernel
-- The control, at the function of the whole line: at the verifier's root the proof is accepted at
-- either offset; at another root the coin is the other one, and the verifier at its own root
-- rejects the proof at either offset.
example : (seen W (roundTrip root 0 true true wholeLineByte)).1 = none ∧
    (seen W (roundTrip root 1 true true wholeLineByte)).1 = none := by decide +kernel
example : (seen W (roundTrip ⟨#[8]⟩ 0 true true wholeLineByte)).1 = some .reject := by
  decide +kernel
example : (seen W (roundTrip ⟨#[8]⟩ 1 true true wholeLineByte)).1 = some .reject := by
  decide +kernel

end QuodLibraryTests.Transport.Run
