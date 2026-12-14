module

import QuodLibraryTests.Transport.Spec
import Quod.Datum.Check.Code
import Demonstrandum.Bridge.Transport

/-! The run of the verifier of a line, against what the theory gives, on concrete proofs.

The library holds the transport unit alone (`QuodLibraryTests.Transport.Spec`). The hearing
program hears a Boolean, draws a Boolean coin and hears a second Boolean only where the coin
is true; the decision accepts where the first Boolean is true. Both are written by hand. The
hash is answered by a fixed function of the line, and a run is read with no probability: a
handler answers the hash by that function and notes each line it is asked at, and an exit
ends the run.

The theory's side is the reader of frames of chunks behind its guard, with the cell of a
block at the framed line of the identity, the claim's bytes and the chunks heard before the
block, answered by the same function and noted the same way, on the hearing of the program
read over chunks (`hearingOfBy` at `chunkReader`), with the coins of a block drawn from the
slots of the seed (`slotDraw` at `slotCoin`), and then the decision on the claim and the
transcript.

On each proof the two give the same outcome and ask the same lines in the same order, but for
a program that stops with bytes left: the verifier in code stops, and the theory rejects. -/

namespace QuodLibraryTests.Transport.Run

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodLibraryTests.Transport.Spec (wide empty)

/-! ## The program, the decision and the verifier -/

/-- What the program gives: the first Boolean, the coin and the second Boolean if heard. -/
def heardType : Ty := .tuple [.bool, .bool, .variant [Core.unit, .bool]]

def receiveBool : Statement := .op .bool Core.receive.key ⟨[], [.bool]⟩ []

/-- Hears a Boolean, draws a Boolean, and hears a second Boolean where the coin is true. -/
def hearing : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool], heardType, [Core.coin.key, Core.receive.key]⟩
  body := .mk [
    receiveBool,
    .op .bool Core.coin.key ⟨[], [.bool]⟩ [],
    .branch (.variant [Core.unit, .bool]) .boolean 0 [
      .mk [.compute Core.unit (.tuple []),
        .compute (.variant [Core.unit, .bool]) (.inject 0 0)] 0,
      .mk [receiveBool, .compute (.variant [Core.unit, .bool]) (.inject 1 0)] 0],
    .compute heardType (.tuple [2, 1, 0])] 0

/-- Accepts where the first Boolean is true. -/
def decision : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, heardType], Core.unit, ⟨[], []⟩⟩
  body := .mk [
    .compute .bool (.project 0 0),
    .branch Core.unit .boolean 0 [ending .reject Core.unit,
      .mk [.compute Core.unit (.tuple [])] 0]] 0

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

def identity : ByteArray := ⟨#[7]⟩

def linked (program : Def) (capacity : Nat) : Resolved :=
  lineEntry identity 0 1 capacity (.mk program 0 [] [] [] []) (.mk decision 0 [] [] [] []) 0
    [.bool, heardType, Core.unit] []

example : hearing.check = .ok () := by decide +kernel
example : decision.check = .ok () := by decide +kernel
example : stopping.check = .ok () := by decide +kernel
example : (linked hearing 1).checked (vocabulary 1 1) = true := by decide +kernel
example : (linked hearing 0).checked (vocabulary 1 0) = true := by decide +kernel
example : (linked stopping 1).checked (vocabulary 1 1) = true := by decide +kernel

/-! ## A run with no probability -/

/-- The lines asked, in order. -/
abbrev Logged := StateM (List (List UInt8))

variable {capacity : Nat} {v : Vocabulary} (I : Interpretation v)

/-- The fixed function in place of the hash: every byte of the seed is the sum of the bytes
of the line, below 256. -/
def fixed (capacity : Nat) (line : List UInt8) : Seed 1 capacity :=
  fun _ _ => ⟨(line.foldl (fun sum byte => sum + byte.toNat) 0) % 256, Nat.mod_lt _ (by decide)⟩

/-- A seed in the universal form. -/
def seedValue (seed : Seed 1 capacity) : Val I.carrier :=
  .sequence (Array.ofFn fun slot => .sequence (Array.ofFn fun byte => .nat (seed slot byte).val))

/-- The line that the hash is asked at, and the seed as the operation's reply; none for any
other operation. -/
def answer (capacity : Nat) (operation : Operation I) :
    Option (List UInt8 × El I.carrier operation.reply) :=
  if operation.declaration.key = (hash 1 capacity).key then
    match encodeAll I.carrier _ operation.arguments with
    | [.bytes line] =>
      (decode I.carrier operation.reply (seedValue I (fixed capacity line.data.toList))).map
        (line.data.toList, ·)
    | _ => none
  else none

/-- A process run against the fixed function, noting each line asked. An exit ends the run
as its outcome, and any other operation is a fault. -/
def runFixed (capacity : Nat) {α : Type} : Process I α → Logged (Except Ending α) :=
  OracleComp.construct (C := fun _ => Logged (Except Ending α)) (fun value => pure (.ok value))
    fun node _ after =>
      match node, after with
      | .inl operation, after =>
        match answer I capacity operation with
        | some (line, reply) => modify (· ++ [line]) *> after reply
        | none => pure (.error .fault)
      | .inr which, _ => pure (.error which)

/-! ## The theory's side -/

/-- The cell of a block: the fixed function at the framed line of the identity, the claim's
bytes and the chunks heard before, noted. -/
def cell (capacity : Nat) (claimBytes : List UInt8) (before : List (List UInt8)) :
    Logged (Seed 1 capacity) := do
  let line := framedLine chunkFrames chunkFrames chunkFrames
    (identity.data.toList, claimBytes, before)
  modify (· ++ [line])
  pure (fixed capacity line)

/-- What the theory gives on a claim and a proof: the guarded reader of chunks, and then the
decision on the claim and the transcript. A proof that is not read is a rejection, and an
end of the program with no result a stop. -/
def theory (capacity : Nat) (program : Def) (claim : Bool) (proof : List UInt8) :
    Logged (Except Ending (Val I.carrier)) := do
  let claimBytes := writeValue I.formats 0 .bool claim
  match ← chunkFrames.guarded (slotDraw (Fin 1 → Fin 256) capacity (slotCoin I 1))
      (cell capacity claimBytes)
      (hearingOfBy I (chunkReader I 0) (meaning I (.mk program 0 [] [] [] []) [] [.bool claim]))
      proof with
  | none => pure (.error .reject)
  | some (_, none) => pure (.error .stop)
  | some (_, some heard) =>
    runFixed I capacity (meaning I (.mk decision 0 [] [] [] []) [] [.bool claim, heard])

/-- What the verifier in code gives on a tag, a claim and a proof. -/
def code (capacity : Nat) (program : Def) (claim : Bool) (proof : List UInt8) :
    Logged (Except Ending (Val I.carrier)) :=
  runFixed I capacity (meaning I (linked program capacity) []
    [.bytes ⟨#[9, 9]⟩, .bool claim, .bytes ⟨proof.toArray⟩])

/-- The end of a run, with the lines it asked: none where it gave a value. -/
def seen (run : Logged (Except Ending (Val I.carrier))) : Option Ending × List (List UInt8) :=
  let (outcome, asked) := run.run []
  (match outcome with
    | .ok _ => none
    | .error which => some which, asked)

/-! ## The cases -/

abbrev W := wide.interpretation
abbrev E := empty.interpretation

/-- The line of the identity, the claim's bytes and the chunks heard before a block. -/
def lineOf (claim : Bool) (before : List (List UInt8)) : List UInt8 :=
  framedLine chunkFrames chunkFrames chunkFrames ([7], [if claim then 1 else 0], before)

-- The coin of the one block: the sum of the bytes of the line is odd under the claim false
-- and even under the claim true, so the coin is true under the first and false under the
-- second.
example : lineOf false [[1]] = [1, 7, 1, 0, 1, 1] ∧ lineOf true [[1]] = [1, 7, 1, 1, 1, 1] := by
  decide

/-! ### A well-formed proof that is accepted, on each branch of the coin -/

-- The coin is false: one chunk, the Boolean true.
example : seen W (code W 1 hearing true [1, 1]) = (none, [lineOf true [[1]]]) := by
  decide +kernel
example : seen W (code W 1 hearing true [1, 1]) = seen W (theory W 1 hearing true [1, 1]) := by
  decide +kernel

-- The coin is true: two chunks, the second heard after the coin.
example : seen W (code W 1 hearing false [1, 1, 1, 0]) = (none, [lineOf false [[1]]]) := by
  decide +kernel
example : seen W (code W 1 hearing false [1, 1, 1, 0]) =
    seen W (theory W 1 hearing false [1, 1, 1, 0]) := by
  decide +kernel

/-! ### A well-formed proof that the decision rejects -/

-- The first Boolean is false; the coin is true and the second chunk is heard.
example : seen W (code W 1 hearing true [1, 0, 1, 1]) = (some .reject, [lineOf true [[0]]]) := by
  decide +kernel
example : seen W (code W 1 hearing true [1, 0, 1, 1]) =
    seen W (theory W 1 hearing true [1, 0, 1, 1]) := by
  decide +kernel

/-! ### Bytes that are no frames -/

-- A chunk, and then a length past the end: rejected before any hash.
example : seen W (code W 1 hearing true [1, 1, 5]) = (some .reject, []) := by decide +kernel
example : seen W (code W 1 hearing true [1, 1, 5]) =
    seen W (theory W 1 hearing true [1, 1, 5]) := by
  decide +kernel

-- Without the guard, the reader that reads as it hears asks the cell of the block before it
-- meets the bad length.
example : ((stream (slotDraw (Fin 1 → Fin 256) 1 (slotCoin W 1)) (cell 1 [1]) chunkFrames.next
      (hearingOfBy W (chunkReader W 0) (meaning W (.mk hearing 0 [] [] [] []) [] [.bool true]))
      [] none
      [1, 1, 5]).run []).2 = [lineOf true [[1]]] := by
  decide +kernel

/-! ### A well-formed proof with one chunk too many -/

-- The coin is false, so a second chunk is left unread.
example : seen W (code W 1 hearing true [1, 1, 1, 1]) = (some .reject, [lineOf true [[1]]]) := by
  decide +kernel
example : seen W (code W 1 hearing true [1, 1, 1, 1]) =
    seen W (theory W 1 hearing true [1, 1, 1, 1]) := by
  decide +kernel

/-! ### A well-formed proof with one chunk too few -/

-- The coin is true, and no chunk is left for the second Boolean.
example : seen W (code W 1 hearing false [1, 1]) = (some .reject, [lineOf false [[1]]]) := by
  decide +kernel
example : seen W (code W 1 hearing false [1, 1]) = seen W (theory W 1 hearing false [1, 1]) := by
  decide +kernel

/-! ### A chunk that is not exactly a value of its type -/

-- A Boolean with a byte after it, and a byte that is no Boolean: rejected where heard, before
-- the hash of the block.
example : seen W (code W 1 hearing true [2, 1, 0]) = (some .reject, []) := by decide +kernel
example : seen W (code W 1 hearing true [2, 1, 0]) =
    seen W (theory W 1 hearing true [2, 1, 0]) := by
  decide +kernel
example : seen W (code W 1 hearing true [1, 2]) = (some .reject, []) := by decide +kernel
example : seen W (code W 1 hearing true [1, 2]) = seen W (theory W 1 hearing true [1, 2]) := by
  decide +kernel

/-! ### A seed with no slot -/

-- The block of one coin asks its cell and has no coin.
example : seen E (code E 0 hearing true [1, 1]) = (some .reject, [lineOf true [[1]]]) := by
  decide +kernel
example : seen E (code E 0 hearing true [1, 1]) = seen E (theory E 0 hearing true [1, 1]) := by
  decide +kernel

/-! ### A program that stops

Where the program stops with bytes left, the verifier in code stops, which is no rejection,
and the theory's reader rejects the bytes left. With no bytes left the two stop alike. -/

example : seen W (code W 1 stopping false [1, 1, 1, 1]) = (some .stop, [lineOf false [[1]]]) := by
  decide +kernel
example : seen W (theory W 1 stopping false [1, 1, 1, 1]) =
    (some .reject, [lineOf false [[1]]]) := by
  decide +kernel
example : seen W (code W 1 stopping false [1, 1]) = seen W (theory W 1 stopping false [1, 1]) := by
  decide +kernel

end QuodLibraryTests.Transport.Run
