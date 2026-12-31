module

import Quod.Codec.Instance

/-!
# Tests of the bytes of a deployment and of an instance

The bytes of a small closed deployment, written out by hand field by field, and of the record of an
instance of it. Bytes that end early, that hold an unknown carrier, or that go on, are read as no
whole deployment. Changing a pin, a purpose, a natural or the number of the language changes the
digest of the record.

Closing is tried at records of a transport, of two commitments, and of a unit that would declare the
same at any arguments, so that only the names of its arguments say how many a use gives. A
commitment holds the kind that it serves. The commitments of two kinds at each other's kind are
another deployment, with another digest, and so is one commitment at another kind of the same key. A
kind is refused twice, out of order, under the key of another use, over a type that no unit
declares, and where its reader is not declared or takes or gives other types. Units that do not
stand together are refused: two that declare one function, two under one name, one that says of
another's declaration what that one does not, one that is not written over what it declares, and one
that declares a kind. The items of a deployment are what its
units declare, in the order of its pins, and those of an instance have them between its record and
its verifier. The laws hold at every list of records; the test of sum-check's deployment tries them
at the units of the library (`QuodSchemesTests.SumCheck.Closed`).

Two things close as they are given, a capacity and the name of a function. The cases say so beside
the refusals.
-/

namespace QuodTests.Codec.Deployment

open Quod.Datum Quod.Datum.Bytes

/-- A line at the purpose of one byte, over one use. -/
def choices : DeploymentChoices :=
  ⟨0, .line [2] ⟨key% "a", ⟨key% "b", 1⟩, [5], [.named key% "c"]⟩, [], []⟩

def deployment : ClosedDeployment := ⟨choices, 3, [⟨258, 300⟩]⟩

/-- The bytes: the format; a line, its purpose and its use (key, unit with version, one argument,
one named implementation); no commitment; no other use; the capacity; one pin, of two digests of 32
bytes. -/
def written : List UInt8 :=
  [0] ++ [2, 1, 2] ++ [1, 97, 1, 98, 1, 1, 5, 1, 0, 1, 99] ++ [0] ++ [0] ++ [3] ++
    [1] ++ List.replicate 30 0 ++ [1, 2] ++ List.replicate 30 0 ++ [1, 44]

example : deployment.write = written := by decide +kernel

/-- What bytes are read as, where nothing is left. -/
def whole (bytes : List UInt8) : Option ClosedDeployment :=
  match ClosedDeployment.read.run bytes with
  | .ok (deployment, []) => some deployment
  | _ => none

example : whole written = some deployment := by
  have back := ClosedDeployment.read_write deployment []
  rw [List.append_nil, show deployment.write = written by decide +kernel] at back
  rw [whole, back]
example : whole written.dropLast = none := by decide +kernel
example : whole (written ++ [0]) = none := by decide +kernel
example : whole ([0, 3] ++ written.drop 2) = none := by decide +kernel

/-! ## The record of an instance -/

def record : InstanceRecord := ⟨0, deployment, [2, 3], 1⟩

example : record.write = [0] ++ written ++ [2, 2, 3] ++ List.replicate 31 0 ++ [1] := by
  decide +kernel

/-- The digest of the record is that of the version, the byte 4 and the bytes. -/
example : record.digest.val = Sha256.packed (.of ([0, 4] ++ record.write)) := by decide +kernel
example : DigestNumber.write record.digest =
    (Sha256.hash ⟨([0, 4] ++ record.write).toArray⟩).data.toList :=
  write_partDigest 4 record.pieces

example : { record with language := 1 }.digest ≠ record.digest := by decide +kernel
example : { record with naturals := [3, 2] }.digest ≠ record.digest := by decide +kernel
example : { record with verifier := 2 }.digest ≠ record.digest := by decide +kernel
example : { record with deployment := ⟨choices, 3, [⟨258, 301⟩]⟩ }.digest ≠ record.digest := by
  decide +kernel

/-- The deployment at another purpose, with the same transport and the same pin. -/
def elsewhere : ClosedDeployment :=
  ⟨{ choices with carrier := .line [3] ⟨key% "a", ⟨key% "b", 1⟩, [5], [.named key% "c"]⟩ }, 3,
    [⟨258, 300⟩]⟩

example : { record with deployment := elsewhere }.digest ≠ record.digest := by decide +kernel

/-! ## The tag of a run -/

-- SHA-256 of the version, the byte 6, the 32 bytes of the number one, and two bytes of a setup,
-- computed by another program.
example : runTag 1 [2, 3] =
    0x2950906873de8699e2d1af424c6dec383e98113c9c6454e8b51011e7e4499a03 := by decide +kernel
-- Without a setup no byte follows the instance's digest, and another setup is another run.
example : runTag record.digest [] = partDigest 6 (DigestNumber.pieces record.digest) :=
  Bytes.Pieces.digest_congr (congrArg (partInput 6) (List.append_nil _))
example : runTag 1 [2] ≠ runTag 1 [2, 3] ∧ runTag 1 [] ≠ runTag 1 [0] ∧
    runTag 1 [2] ≠ runTag 2 [2] := by decide +kernel

/-! ## Closing -/

/-- The function that a unit declares under the key of a use, at an argument and a capacity. -/
def called (key : Key) (size capacity : Nat) : Vocabulary :=
  ⟨[], [⟨key, ⟨0, []⟩, [.bounded (.literal size)], .sequence .nat (.literal capacity), false,
    false⟩], [], []⟩

/-- A record of a unit that takes one argument and leaves a function open: it declares one function
under the key of the use, at the argument and the capacity, and counts the queries of a class. -/
def unit (name : Key) (part : UnitPart) : UnitRecord where
  name := ⟨name, 1⟩
  part := part
  opens := [.bytes]
  settings := [key% "size"]
  classes := [key% "queries"]
  declares := fun use arguments capacity => match arguments with
    | [size] => if size = 0 then none else
        some ⟨⟨use.within name, 1⟩, called (use.within name) size capacity,
          called (use.within name) size capacity⟩
    | _ => none
  meaning := 7

/-- A record that names one argument and declares nothing, whatever the arguments are. -/
def loose : UnitRecord := { unit key% "loose" .protocol with
  declares := fun use _ _ =>
    some ⟨⟨use.within key% "loose", 1⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩ }

/-- A function at the key `f` from a natural to a type. -/
def function (result : Ty) : Vocabulary :=
  ⟨[], [⟨key% "f", ⟨0, []⟩, [.nat], result, false, false⟩], [], []⟩

/-- A record of a unit that declares a vocabulary under one name, whatever the key of the use is,
and that is written over another. -/
def fixed (name : Key) (owned over : Vocabulary) : UnitRecord := { loose with
  name := ⟨name, 1⟩
  declares := fun _ _ _ => some ⟨⟨name, 1⟩, over, owned⟩ }

/-- A kind of messages at a key: four naturals, read at a position. -/
def kind (key : Key) : KindDecl :=
  ⟨key, ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat, Core.sequenceItem.key,
    ⟨[.literal 4], [.nat]⟩⟩

def records : List UnitRecord :=
  [{ unit key% "b" .transport with classes := [key% "lines"] }, unit key% "hash" .commitment,
    unit key% "tree" .commitment, loose,
    fixed key% "fixed" (function .nat) (function .nat),
    fixed key% "again" (function .nat) (function .nat),
    fixed key% "dead" (function (.bounded (.literal 0))) (function (.bounded (.literal 0))),
    fixed key% "empty" ⟨[], [], [], []⟩ ⟨[], [], [], []⟩,
    fixed key% "over" ⟨[], [], [], []⟩ (function .nat),
    fixed key% "other" ⟨[], [], [], []⟩ (function .bytes),
    fixed key% "bare" (function .nat) ⟨[], [], [], []⟩,
    fixed key% "kinds" ⟨[], [], [], [kind key% "left"]⟩ ⟨[], [], [], [kind key% "left"]⟩,
    fixed key% "sides" ⟨[⟨key% "side", false⟩], [], [], []⟩ ⟨[⟨key% "side", false⟩], [], [], []⟩]

/-- A use at the argument 5, with a name for the function. -/
def named (key unit : Key) : UnitUse := ⟨key, ⟨unit, 1⟩, [5], [.named key% "c"]⟩

/-- A commitment of a unit to a kind, at the argument 5, with a name for the function. -/
def committed (kind : KindDecl) (unit : Key) : CommitmentUse :=
  ⟨kind, ⟨unit, 1⟩, [5], [.named key% "c"]⟩

/-- The choices with the given commitments and units of the protocol. -/
def beside (commitments : List CommitmentUse) (uses : List UnitUse) : DeploymentChoices :=
  { choices with commitments := commitments, uses := uses }

/-- Whether choices with the given commitments and units of the protocol close. -/
def closes (commitments : List CommitmentUse) (uses : List UnitUse) : Bool :=
  ((beside commitments uses).close records 3).isSome

example : closes [] [] = true := by decide +kernel
example : closes [] [named key% "e" key% "loose", named key% "f" key% "loose"] = true := by
  decide +kernel
-- The keys out of order, one key twice, and the key of the transport.
example : closes [] [named key% "f" key% "loose", named key% "e" key% "loose"] = false := by
  decide +kernel
example : closes [] [named key% "e" key% "loose", named key% "e" key% "loose"] = false := by
  decide +kernel
example : closes [] [named key% "a" key% "loose"] = false := by decide +kernel
-- The empty key, of a unit of the protocol and of the transport.
example : closes [] [named key% "" key% "loose"] = false := by decide +kernel
example : ({ choices with carrier := .line [2] (named key% "" key% "b") }.close records 3).isSome =
    false := by decide +kernel
-- A profile of formats that is not known.
example : [0, 1, 99].map (fun format => ({ choices with format }.close records 3).isSome) =
    [true, false, false] := by decide +kernel

/-- The use of the unit that declares nothing with arguments. -/
def taking (arguments : List Nat) : UnitUse := { named key% "h" key% "loose" with
  arguments := arguments }

-- An argument is given for each that the record names: not one more, and not one less.
example : closes [] [taking [5]] = true := by decide +kernel
example : closes [] [taking [5, 5]] = false := by decide +kernel
example : closes [] [taking []] = false := by decide +kernel
-- A name is given for what the unit leaves open, and any name is taken.
example : closes [] [{ taking [5] with implementations := [] }] = false := by decide +kernel
example : [key% "sha2-256.mgf1", key% "no such function", key% ""].map (fun name =>
    closes [] [{ taking [5] with implementations := [.named name] }]) = [true, true, true] := by
  decide +kernel
-- One is given for each function that the unit leaves open, where it leaves two too.
example : [[], [.named key% "c"], [.named key% "c", .named key% "d"]].map (fun implementations =>
    ((beside [] [{ taking [5] with implementations }]).close
      ({ loose with opens := [.bytes, .bytes] } :: records) 3).isSome) =
        [false, false, true] := by decide +kernel
-- The records have the unit, at the version that the use names.
example : closes [] [{ taking [5] with unit := ⟨key% "absent", 1⟩ }] = false := by decide +kernel
example : closes [] [{ taking [5] with unit := ⟨key% "loose", 2⟩ }] = false := by decide +kernel

/-- Whether the choices close where the unit of the line is given an argument. -/
def sized (size : Nat) : Bool :=
  ({ choices with carrier := .line [2] { named key% "a" key% "b" with arguments := [size] } }.close
    records 3).isSome

-- The unit takes the arguments: that of the line declares nothing at 0.
example : sized 5 = true ∧ sized 0 = false := by decide +kernel

-- Any capacity is taken.
example : [0, 1, 1000].map (fun capacity => (choices.close records capacity).isSome) =
    [true, true, true] := by decide +kernel

-- What closing writes has a pin for each use, with the digest of the meaning that the record has,
-- and the deployment above has other pins.
example : (choices.close records 3).map (·.pins.map (·.meaning)) = some [7] := by decide +kernel
example : deployment.closed records = false := by decide +kernel

/-! ### What the units declare, as it is hashed -/

/-- The item of a unit that declares a vocabulary and is written over one: the version, the byte 5,
and the bytes of the two. -/
def item (owned over : Vocabulary) : List UInt8 := [0, 5] ++ owned.write ++ over.write

/-- The items of the deployment that some choices close to at the capacity 3. -/
def itemsOf (choices : DeploymentChoices) : Option (List (List UInt8)) :=
  (choices.close records 3).bind (·.items records)

-- Of the transport alone. Beside it are a unit that declares a function and one that declares
-- nothing and is written over that function, in the order of their keys.
example : itemsOf choices =
    some [item (called key% "a/b" 5 3) (called key% "a/b" 5 3)] := by decide +kernel
example : itemsOf (beside [] [named key% "e" key% "over", named key% "f" key% "fixed"]) =
    some [item (called key% "a/b" 5 3) (called key% "a/b" 5 3),
      item ⟨[], [], [], []⟩ (function .nat), item (function .nat) (function .nat)] := by
  decide +kernel

-- Their digests are the first of the pins, one by one: at every closed deployment, and not at the
-- one above, whose pin has another.
example {closed : ClosedDeployment} (closes : choices.close records 3 = some closed) :
    ∃ items, closed.items records = some items ∧
      items.map (fun item => (Bytes.Pieces.raw item).digest) = closed.pins.map (·.declarations) :=
  ClosedDeployment.items_of_closed (DeploymentChoices.closed_of_close closes)
example : (deployment.items records).map (·.map fun item => Sha256.packed (.of item)) ≠
    some (deployment.pins.map (·.declarations.val)) := by decide +kernel

-- There are none where the records do not have a unit, and where a unit does not take the use.
example : deployment.items [] = none := by decide +kernel
example : ({ deployment with choices := { choices with
    carrier := .line [2] { named key% "a" key% "b" with arguments := [0] } } } :
      ClosedDeployment).items records = none := by decide +kernel

-- Those of an instance begin with its record and end with what is hashed for its verifier.
example (code : Resolved) : (⟨0, deployment, [2, 3], code⟩ : Quod.Datum.Instance).items records =
    some (([0, 4] ++ (⟨0, deployment, [2, 3], code.digestNumber⟩ : InstanceRecord).write) ::
      item (called key% "a/b" 5 3) (called key% "a/b" 5 3) :: code.inputs) := by
  rw [Quod.Datum.Instance.items, show deployment.items records =
    some [item (called key% "a/b" 5 3) (called key% "a/b" 5 3)] by decide +kernel]
  rfl

/-! ### Units that stand together -/

/-- Whether the choices close with a use of each of some units, under one key after another. -/
def standing (units : List Key) : Bool :=
  closes [] ((units.zip [key% "e", key% "f"]).map fun (unit, key) => named key unit)

-- Two units that declare one function, and a function that no value can come out of: what the uses
-- declare together is no vocabulary.
example : [key% "fixed", key% "again"].map (standing [·]) = [true, true] := by decide +kernel
example : standing [key% "fixed", key% "again"] = false := by decide +kernel
example : standing [key% "dead"] = false := by decide +kernel

-- A unit that declares under one name at every use is used once, though it declares nothing.
example : standing [key% "empty"] = true := by decide +kernel
example : standing [key% "empty", key% "empty"] = false := by decide +kernel
example : standing [key% "empty", key% "loose"] = true := by decide +kernel

-- What a unit is written over is declared by a unit of the deployment, in the same words: with
-- another result it is not that function, and with no other unit nothing declares it.
example : standing [key% "fixed", key% "over"] = true := by decide +kernel
example : standing [key% "over", key% "fixed"] = true := by decide +kernel
example : standing [key% "fixed", key% "other"] = false := by decide +kernel
example : standing [key% "over"] = false := by decide +kernel
-- What a unit declares stands in what it is written over.
example : standing [key% "bare"] = false := by decide +kernel

/-! ## A commitment holds its kind -/

/-- Two kinds, the left one with the tree and the right one with the hash. -/
def paired : DeploymentChoices :=
  beside [committed (kind key% "left") key% "tree", committed (kind key% "right") key% "hash"] []

/-- The two commitments at each other's kinds. -/
def swapped : DeploymentChoices :=
  beside [committed (kind key% "left") key% "hash", committed (kind key% "right") key% "tree"] []

example : (paired.close records 3).map (·.pins.length) = some 3 := by decide +kernel
example : paired.kinds = [kind key% "left", kind key% "right"] ∧
    paired.all.map (·.key) = [key% "a", key% "left", key% "right"] := by decide +kernel

-- A commitment is written before the units of the protocol: its kind, whose bytes begin with the
-- key, its unit, its arguments and its implementations.
example : (beside [⟨kind key% "k", ⟨key% "t", 1⟩, [5], []⟩]
      [⟨key% "u", ⟨key% "v", 2⟩, [], []⟩]).write =
    [0] ++ choices.carrier.write ++ [1] ++ (kind key% "k").write ++ [1, 116, 1, 1, 5, 0] ++
      [1] ++ [1, 117, 1, 118, 2, 0, 0] := by decide +kernel
example : (kind key% "k").write.take 2 = [1, 107] := by decide +kernel

/-- The digest of an instance of closed choices. -/
def digest (choices : DeploymentChoices) : Option DigestNumber :=
  (choices.close records 3).map fun closed => { record with deployment := closed }.digest

-- **Which commitment serves which kind is in the digest.**
example : (digest paired).isSome = true ∧ (digest swapped).isSome = true ∧
    digest paired ≠ digest swapped := by decide +kernel

/-- Five naturals under the key of the left kind. -/
def longer : KindDecl := { kind key% "left" with
  payload := .sequence .nat (.literal 5), index := .bounded (.literal 5)
  readArgs := ⟨[.literal 5], [.nat]⟩ }

-- **What a kind is, is in the digest**: another kind under the key, at the same commitment.
example : (digest (beside [committed (kind key% "left") key% "tree"] [])).isSome = true ∧
    (digest (beside [committed longer key% "tree"] [])).isSome = true ∧
    digest (beside [committed (kind key% "left") key% "tree"] []) ≠
      digest (beside [committed longer key% "tree"] []) := by decide +kernel

-- One commitment can serve two kinds, each at a use of its own.
example : closes [committed (kind key% "left") key% "tree",
    committed (kind key% "right") key% "tree"] [] = true := by decide +kernel
-- One kind twice, two kinds out of order, and a kind under the key of the line.
example : closes [committed (kind key% "left") key% "tree",
    committed (kind key% "left") key% "hash"] [] = false := by decide +kernel
example : closes [committed (kind key% "right") key% "hash",
    committed (kind key% "left") key% "tree"] [] = false := by decide +kernel
-- The choices tell the order of two kinds by themselves, before a unit is looked up.
example : ([[key% "left", key% "right"], [key% "right", key% "left"]].map fun keys =>
    (beside (keys.map fun key => committed (kind key) key% "tree") []).ordered) =
      [true, false] := by decide +kernel
example : closes [committed (kind key% "a") key% "tree"] [] = false := by decide +kernel
-- A unit where another part stands: a transport as a commitment, and a commitment as a unit of the
-- protocol.
example : closes [committed (kind key% "left") key% "b"] [] = false := by decide +kernel
example : closes [] [named key% "tree" key% "tree"] = false := by decide +kernel

/-- Whether a kind closes at the tree, beside a unit of a type or without it. -/
def served (kind : KindDecl) : Bool × Bool :=
  (closes [committed kind key% "tree"] [], closes [committed kind key% "tree"]
    [named key% "e" key% "sides"])

-- **A kind is one of what the deployment declares.** Its type is a unit's, and without that unit no
-- type.
example : served (kind key% "left") = (true, true) := by decide +kernel
example : served { kind key% "left" with
    payload := .sequence (.primitive key% "side") (.literal 4), answer := .primitive key% "side"
    readArgs := ⟨[.literal 4], [.primitive key% "side"]⟩ } = (false, true) := by decide +kernel
-- Its reader is declared, at these static arguments, and takes the payload and the index and gives
-- the answer.
example : [{ kind key% "left" with read := key% "no reader" },
    { kind key% "left" with readArgs := ⟨[.literal 5], [.nat]⟩ },
    { kind key% "left" with payload := .sequence .nat (.literal 5) },
    { kind key% "left" with index := .nat },
    { kind key% "left" with answer := .bytes }].map served =
    List.replicate 5 (false, false) := by decide +kernel
-- No unit declares a kind, whether a commitment holds it too or not.
example : closes [] [named key% "e" key% "kinds"] = false ∧
    closes [committed (kind key% "left") key% "tree"] [named key% "e" key% "kinds"] = false := by
  decide +kernel

/-! A key names one use, whatever the part of its unit, and a class of queries has one name. -/

-- A unit of the protocol under the key of a kind, and so under that of its commitment.
example : closes [committed (kind key% "left") key% "tree"] [named key% "right" key% "loose"] =
    true := by decide +kernel
example : closes [committed (kind key% "left") key% "tree"] [named key% "left" key% "loose"] =
    false := by decide +kernel

/-- A unit that counts one class, whose name has a full stop. -/
def dotted : UnitRecord := { loose with
  name := ⟨key% "dotted", 1⟩
  classes := [key% "low.queries"] }

/-- Whether that unit closes under the key `e`, beside another unit under a key. -/
def apart (key : Key) : Bool :=
  ((beside [] [named key% "e" key% "dotted", named key key% "loose"]).close (dotted :: records)
    3).isSome

example : apart key% "high" = true := by decide +kernel
-- Both would count their queries as `e.low.queries`.
example : apart key% "e.low" = false := by decide +kernel

end QuodTests.Codec.Deployment
