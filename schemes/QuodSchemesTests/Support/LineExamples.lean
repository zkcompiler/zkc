module

public meta import Demonstrandum.Semantics.Logged
public meta import QuodLibrary.Provers
public meta import QuodSchemes.Record
public meta import QuodSchemesTests.Support.ReleaseCases

/-!
# Proofs over the line, with what the hash is asked at them

`ofRelease` writes `examples.txt` of a release. Whoever writes a verifier outside Lean by
[the page on the bytes of a proof](../../../docs/proof-bytes.md) can try it on them: proofs at the
instance, each with the verdict of the instance, and with every string of bytes that the hash of the
line is asked at in the run of the verdict, what the hash replies, and the coins that are read.
`write` writes the same at each instance of the release of the cases, where the index of the cases
covers it. `just check` asks that a release has what the cases have.

First come the lines of the instance: its digest (`instance`), what of its record stands in what is
hashed (`purpose`, `use`, `coins` and `naturals`), the tag of its runs (`tag`), and a line for each
block of coins (`block`), with the number of the messages before it and that of the values of each
of its coins. Then come the lines of each example:

* `example`: its name;
* `claim` and `proof`: the bytes that are given to the verifier;
* `asked`, `reply` and `drawn`, for each block in the order of the run: the input of the hash, its
  reply, and the coins, each by its place among the values of its type;
* `verdict`: `accepted`, `rejected` or `none` (`Quod.Datum.Instance.verdict`).

**Where they are from.** The questions and the replies are those in the log of the run
(`Demonstrandum.Process.logged`), whose ending is that of the verdict
(`Demonstrandum.Process.answered_logged`). The log has the replies and not the coins, which the
program of the line makes of them. They are read here by the function that this program calls
(`Demonstrandum.reducedCoin`), at the types that the checked protocol draws (`blocks`). Each run is
then done again with replies that have these coins and zeros in the place of all else, and is to
have the same verdict. So where an accepted proof rests on a coin, a coin that the program reads in
another way is found.

A commitment is checked by hashes too. What these are asked at is no line, and is left out.
-/

namespace QuodSchemesTests.Support.LineExamples

open Demonstrandum Quod.Datum
open QuodSchemesTests.Support.ReleaseCases (Proved Released Tested digestText)
open QuodSchemesTests.Support.RunCases (commas hex useLine)

public meta section

/-! ## The blocks of a protocol -/

/-- A block of coins: how many messages the verifier has heard before it, and the types of its
coins. -/
abbrev Block := Nat × List GroundTy

/-- A protocol as far as it is read: how many messages are heard, the types of the coins that are
drawn after the last of them, and the blocks before these coins. -/
structure Blocks where
  heard : Nat := 0
  current : List GroundTy := []
  closed : List Block := []

/-- The coins that are drawn after the last message as a block, where there are some. -/
def Blocks.close (blocks : Blocks) : Blocks :=
  if blocks.current.isEmpty then blocks
  else { blocks with current := [], closed := blocks.closed ++ [(blocks.heard, blocks.current)] }

/-- The blocks as a fold of what a verifier hears and draws. A protocol with a branch has none,
since the place of a block rests on the run there. -/
def blocksTally : Tally Blocks where
  hear _ blocks := some { blocks.close with heard := blocks.heard + 1 }
  draw type blocks := some { blocks with current := blocks.current ++ [type] }
  join _ _ := none

/-- **The blocks of coins of a scheme**, read off its checked protocol, with no program and no
run. -/
def blocks (scheme : CheckedScheme) : Option (List Block) :=
  (scheme.claimStage.bind (·.tally blocksTally scheme.naturals {})).map (·.close.closed)

-- The opened entry draws two positions and a natural after its commitment, in this order.
#guard match blocks QuodSchemes.OpenedEntry.scheme with
  | some [(1, [.bounded 4, .bounded 4, .bounded target])] => target == 2 ^ 128
  | _ => false

-- The repeated round draws a natural after each of its messages.
#guard match blocks (QuodSchemes.RepeatedRound.scheme 2 255) with
  | some [(1, [.bounded 256]), (2, [.bounded 256])] => true
  | _ => false

/-! ## A run -/

/-- What the hash of the line is asked at for a block, its reply, and the coins of the block. -/
structure Asked where
  input : List UInt8
  reply : List UInt8
  coins : List Nat

/-- The coins that a reply gives at the types of a block, each by its place among the values of its
type (`Demonstrandum.Ranked.rank`): the first from the first slot, and so on. -/
def coins {v : Vocabulary} (I : Interpretation v) (slot : Nat) (types : List GroundTy)
    (reply : List UInt8) : Option (List Nat) :=
  types.zipIdx.mapM fun (type, place) => do
    let ranked ← rankedCoin I.carrier I.ranks type
    let coin ← reducedCoin I.carrier I.ranks type ((reply.drop (slot * place)).take slot)
    return (ranked.rank coin).val

/-- The reply that has the coins of another and zeros in the place of all else: each coin in its
slot, the lowest byte first. -/
def Asked.bare (asked : Asked) (slot : Nat) : List UInt8 :=
  let coins := asked.coins.flatMap (QuodLibrary.Arithmetic.naturalBytes slot)
  coins ++ List.replicate (asked.reply.length - coins.length) 0

/-- An instance with the blocks of its scheme, and the bytes that a coin is read from. -/
structure Line where
  released : Released
  blocks : List Block
  slot : Nat

/-- How many values the type of each coin of a block has. -/
def Line.sizes (line : Line) (block : Block) : Option (List Nat) :=
  let deployment := line.released.whole.deployment
  match QuodLibrary.catalogue.assembly deployment.choices deployment.capacity with
  | some ⟨_, assembly⟩ =>
    let I := assembly.model.interpretation
    block.2.mapM fun type => (rankedCoin I.carrier I.ranks type).map (·.size)
  | none => none

/-- **The run of the verifier** at a tag, on the bytes of a claim and of a proof: its verdict, and
what the hash of the line is asked at. The hash replies what the function that the deployment names
gives, but at the inputs that stand in `replies`. Nothing is asked where the bytes are no claim.
None where there is no run, where the hash is asked more often than the protocol has blocks, and
where a slot gives no coin, at which the verifier rejects. -/
def Line.run (line : Line) (tag claim proof : List UInt8)
    (replies : List (List UInt8 × List UInt8) := []) : Option (Option Bool × List Asked) :=
  let whole := line.released.whole
  let catalogue := QuodLibrary.catalogue
  let choices := whole.deployment.choices
  let owned := catalogue.owned whole.deployment
  match catalogue.assembly choices whole.deployment.capacity,
      parametersAt whole.verifier whole.naturals with
  | some ⟨_, assembly⟩, [.bytes, type, .bytes] =>
    let I := assembly.model.interpretation
    let isLine := fun operation : Operation I =>
      operation.declaration.key == (QuodLibrary.Transport.hash 1 1).key
    let use := fun operation : Operation I => HashRule.owner owned operation.declaration.key
    let input := fun operation : Operation I => (use operation).bind (HashRule.input I · operation)
    let reply := fun operation : Operation I =>
      match (input operation).bind (List.lookup · replies) with
      | some reply => some reply
      | none => (use operation).bind (HashRule.output I · operation)
    let answer : AnswerFunction I := fun operation =>
      if isLine operation then (reply operation).bind (HashRule.reply I.carrier operation.reply)
      else catalogue.answers whole.deployment I operation
    match readValue I.formats choices.format type claim with
    | some (stated, []) => do
      let given := encodeAll I.carrier [.bytes, type, .bytes]
        (⟨tag.toArray⟩, stated, ⟨proof.toArray⟩, ())
      let ended ← (meaning I whole.verifier whole.naturals given).logged.answered answer
      let (ending, log) ← ended.toOption
      let questions := (log.map (·.1)).filter isLine
      guard (questions.length ≤ line.blocks.length)
      let asked ← (questions.zip line.blocks).mapM fun (operation, _, types) => do
        let reply ← reply operation
        return ⟨← input operation, reply, ← coins I line.slot types reply⟩
      return (Demonstrandum.verdict ending, asked)
    | _ => some (none, [])
  | _, _ => none

/-- The tag of the runs of an instance. -/
def Line.tag (line : Line) : List UInt8 := (runTag line.released.whole.digest []).write

/-- The lines of an example. An error where its verdict is not one of those that it is to have, and
where the run has another verdict than the instance, there or at the replies that have the coins and
nothing else. -/
def Line.lines (line : Line) (verdicts : List (Option Bool)) (name : String)
    (claim proof : List UInt8) : Except String (List String) := do
  let some (verdict, asked) := line.run line.tag claim proof | throw s!"{name}: there is no run"
  unless verdicts.contains verdict do throw s!"{name}: the verdict is not the one of its name"
  unless verdict == line.released.verdict claim proof do
    throw s!"{name}: the run has another verdict than the instance"
  let bare := asked.map fun one => (one.input, one.bare line.slot)
  unless (line.run line.tag claim proof bare).map (·.1) == some verdict do
    throw s!"{name}: the verdict rests on more of a reply than its coins"
  return [s!"example {name}", s!"claim {hex claim}", s!"proof {hex proof}"] ++
    asked.flatMap (fun one => [s!"asked {hex one.input}", s!"reply {hex one.reply}",
      s!"drawn {commas (one.coins.map toString)}"]) ++
    ["verdict " ++ match verdict with
      | some true => "accepted" | some false => "rejected" | none => "none"]

/-- Whether a proof is accepted and rests on the coins: at another tag, where each question is
another one, it is rejected. -/
def Line.restsOnCoins (line : Line) (one : Proved) : Bool :=
  one.accepted &&
    (line.run (line.tag.modify 0 (· ^^^ 1)) one.claim one.proof).any (·.1 == some false)

/-! ## Proofs that are damaged -/

/-- The chunks at the front of bytes, up to a number of them. -/
def chunks : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | more + 1, bytes => match Bytes.bytes.run bytes with
    | .ok (chunk, rest) => chunk :: chunks more rest
    | .error _ => []

/-- A proof with a bit of its first message turned, the lowest of the first byte. Where this is a
message too, the line is another one, and so are the coins. -/
def turned (proof : List UInt8) : List UInt8 :=
  let chunks := chunks proof.length proof
  Bytes.writeBytes ((chunks.headD []).modify 0 (· ^^^ 1)) ++
    (chunks.drop 1).flatMap Bytes.writeBytes

/-- **A proof with its form damaged**, by what is done to it:

* `chunk-added`: a chunk of no bytes at the end;
* `chunk-cut`: the last chunk left out;
* `no-chunk`: no byte at all;
* `value-byte-added`: a byte of zero after the value in the last chunk;
* `value-byte-cut`: the last byte of the value in the last chunk left out;
* `byte-cut`: the last byte left out, and the length of its chunk as it was;
* `length-too-large`: the length of the last chunk one more than its bytes;
* `length-past-a-word`: the length of the first chunk with 2^64 added to it, so that 64 bits hold
  the right one;
* `length-in-long-form`: the length of the first chunk with a digit of zero after its own. -/
def damaged (proof : List UInt8) : List (String × List UInt8) :=
  let chunks := chunks proof.length proof
  let first := chunks.headD []
  let last := chunks.getLastD []
  let before := chunks.dropLast.flatMap Bytes.writeBytes
  let after := first ++ (chunks.drop 1).flatMap Bytes.writeBytes
  [("chunk-added", proof ++ [0]), ("chunk-cut", before), ("no-chunk", []),
    ("value-byte-added", before ++ Bytes.writeBytes (last ++ [0])),
    ("value-byte-cut", before ++ Bytes.writeBytes last.dropLast), ("byte-cut", proof.dropLast),
    ("length-too-large", before ++ Bytes.writeNatural (last.length + 1) ++ last),
    ("length-past-a-word", Bytes.writeNatural (first.length + 2 ^ 64) ++ after),
    ("length-in-long-form", ReleaseCases.longer (Bytes.writeNatural first.length) ++ after)]

/-! ## The examples -/

/-- **The examples at an instance** of a scheme: the claims that its prover gives a proof of, each
with it; the first claim with this proof and a bit of its first message turned; bytes that are wrong
for this scheme alone; the first claim with this proof damaged; and the first proof with bytes that
are no claim, the first one with a byte after it and without its last byte. An error where the
protocol of the scheme has a branch, where the first proof is not accepted, where no proof rests on
the coins, and where what is refused by its name is not. -/
def examples (tested : Tested) : Except String (List String) := do
  let released := tested.released
  let whole := released.whole
  let .line purpose use := whole.deployment.choices.carrier | throw "an instance has no line"
  let [slot] := use.arguments | throw "a line has another number of arguments than one"
  let some blocks := blocks (released.text.checkedAt released.naturals)
    | throw "a scheme has no blocks that are the same at each run"
  let line : Line := ⟨released, blocks, slot⟩
  let some sizes := blocks.mapM line.sizes | throw "a coin has no number of values"
  let (_, first) :: _ := tested.proofs | throw "an instance has no proof"
  unless first.accepted do throw "the first proof of an instance is not accepted"
  let proofs ← tested.proofs.mapM fun (name, one) =>
    line.lines [some one.accepted] name one.claim one.proof
  unless tested.proofs.any (line.restsOnCoins ·.2) do
    throw "an instance has no proof that rests on the coins"
  let turned ← line.lines [some true, some false] "bit-turned" first.claim (turned first.proof)
  let refused ← tested.refused.mapM fun one =>
    line.lines [one.verdict] one.name one.claim one.proof
  let damaged ← (damaged first.proof).mapM fun (name, proof) =>
    line.lines [some false] name first.claim proof
  let added ← line.lines [none] "claim-byte-added" (first.claim ++ [0]) first.proof
  let cut ← line.lines [none] "claim-byte-cut" first.claim.dropLast first.proof
  return [s!"instance {digestText whole.digest}", s!"purpose {hex purpose}", useLine use,
    s!"coins {whole.deployment.capacity}", s!"naturals {commas (whole.naturals.map toString)}",
    s!"tag {digestText (runTag whole.digest [])}"] ++
    (blocks.zip sizes).map (fun ((heard, _), sizes) =>
      s!"block {heard} {commas (sizes.map toString)}") ++
    proofs.flatten ++ turned ++ refused.flatten ++ damaged.flatten ++ added ++ cut

/-- **The examples of a release**: those at the instance that its record makes at each of its
naturals. An error where the record makes none there, and where the instance is not among those that
are tried. -/
def ofRelease (tested : List Tested) (text : Scheme) (naturals : List (List Nat)) :
    Except String (List String) := do
  let parts ← naturals.mapM fun naturals => do
    let some (whole, _) := text.made naturals QuodLibrary.catalogue QuodLibrary.provers
      | throw s!"the record makes no instance at the naturals {naturals}"
    match tested.find? (·.released.whole.digest == whole.digest) with
    | some tested => examples tested
    | none => throw "a released instance has no proof that is tried"
  return parts.flatten

/-- Write the examples at every instance of the release of the cases, in the order of the instances,
beside its other files. -/
def write (folder : System.FilePath) : IO Unit := do
  let tested ← IO.ofExcept ReleaseCases.instances
  ReaderCases.writeLines (folder / "release" / "examples.txt")
    (← IO.ofExcept (tested.mapM examples)).flatten

end

end QuodSchemesTests.Support.LineExamples
