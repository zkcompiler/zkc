module

import Quod.Codec.Instance

/-!
# Tests of the bytes of a deployment and of an instance

The bytes of a small closed deployment, written out by hand field by field, and of the record of an
instance of it. Bytes that end early, that hold an unknown carrier, or that go on, are read as no
whole deployment. Changing a pin, a purpose, a natural or the number of the language changes the
digest of the record.

Closing is tried at records of three units that take one argument and leave a function open. The
third would declare the same at any arguments, so only the names of its arguments say how many a use
gives. The laws hold at every list of records; the two schemes over a line try them at the units of
the library.
-/

namespace QuodTests.Codec.Deployment

open Quod.Datum Quod.Datum.Bytes

/-- A line at the purpose of one byte, over one use. -/
def choices : DeploymentChoices :=
  ⟨0, .line [2] ⟨key% "a", ⟨key% "b", 1⟩, [5], [.named key% "c"]⟩, []⟩

def deployment : ClosedDeployment := ⟨choices, 3, [⟨258, 300⟩]⟩

/-- The bytes: the format; a line, its purpose and its use (key, unit with version, one argument,
one named implementation); no other use; the capacity; one pin, of 32 bytes and a natural. -/
def written : List UInt8 :=
  [0] ++ [2, 1, 2] ++ [1, 97, 1, 98, 1, 1, 5, 1, 0, 1, 99] ++ [0] ++ [3] ++
    [1] ++ List.replicate 30 0 ++ [1, 2] ++ [172, 2]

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

/-! ## Closing at three records -/

/-- A record that declares one function at one argument, over nothing. -/
def unit (name : Key) (part : UnitPart) : UnitRecord where
  name := ⟨name, 1⟩
  part := part
  opens := [.bytes]
  settings := [key% "size"]
  classes := []
  declares := fun _ arguments capacity => match arguments with
    | [size] => if size = 0 then none else some ⟨⟨name, 1⟩, ⟨[], [], [], []⟩,
        ⟨[], [⟨name, ⟨0, []⟩, [.bounded (.literal size)],
          .bounded (.literal capacity), false, false⟩], [], []⟩⟩
    | _ => none
  meaning := 7

/-- A record that names one argument and declares nothing, whatever the arguments are. -/
def loose : UnitRecord := { unit key% "g" .protocol with
  declares := fun _ _ _ => some ⟨⟨key% "g", 1⟩, ⟨[], [], [], []⟩, ⟨[], [], [], []⟩⟩ }

def records : List UnitRecord :=
  [unit key% "b" .transport, unit key% "d" .commitment, loose]

/-- The use of the second unit under a key. -/
def second (key : Key) : UnitUse := ⟨key, ⟨key% "d", 1⟩, [5], [.named key% "c"]⟩

/-- Whether choices with the given uses close. -/
def closes (uses : List UnitUse) : Bool :=
  ({ choices with uses := uses }.close records 3).isSome

example : closes [] = true := by decide +kernel
example : closes [second key% "e", second key% "f"] = true := by decide +kernel
example : closes [second key% "f", second key% "e"] = false := by decide +kernel
example : closes [second key% "e", second key% "e"] = false := by decide +kernel
example : closes [second key% "a"] = false := by decide +kernel
-- The unit refuses its argument, and no other place gives a pin for it.
example : closes [{ second key% "e" with arguments := [0] }] = false := by decide +kernel

/-- The use of the third unit with arguments. -/
def third (arguments : List Nat) : UnitUse :=
  ⟨key% "h", ⟨key% "g", 1⟩, arguments, [.named key% "c"]⟩

-- An argument is given for each that the record names: not one more, and not one less.
example : closes [third [5]] = true := by decide +kernel
example : closes [third [5, 5]] = false := by decide +kernel
example : closes [third []] = false := by decide +kernel
-- What closing writes has a pin for each use, and the deployment above has other pins.
example : (choices.close records 3).map (·.pins.length) = some 1 := by decide +kernel
example : deployment.closed records = false := by decide +kernel

end QuodTests.Codec.Deployment
