module

import QuodLibrary.Transport.Line
import QuodLibraryTests.Support.VectorStage
import QuodLibraryTests.Transport.Programs
import DemonstrandumTests.Support.Sources

/-! What admission compares at the registry of an assembly whose units supply the reader of the
line at a width and a capacity of the seed (`lineDeployments`): the widest block of coins that
the claim's hearer draws at the scheme's naturals against the capacity of the seed, and each
coin type that it draws against the bytes of a slot.

The widest block is the most coins with nothing heard between them, not the count of coins: two
adjacent coins overflow a seed of one slot, and three rounds of one coin each, heard between,
do not. The coin types that the line supports at a width are those that the reader of a slot
reduces its bytes to, paired here with the reader itself: from one byte a coin below 256 and a
coin below 16 are read, a coin below 17, below 255 and below 257 are not, and a coin below zero
is never read. A primitive type is read where the registry has the number of its values, by the
same rule at that number. A sequence and a tuple are not reduced from a slot, so the line does
not support them.

Then the programs that a registry generates at the line's reader (`generated_lineVerifier`,
`generated_lineProver`), at every registry that reads the deployment with it, and last the
deployment over the line that an author's choices ask for (`lineDeployment?`). -/

namespace QuodLibraryTests.Transport.Deployment

open Demonstrandum Quod.Datum QuodLibrary.Transport
open DemonstrandumTests.Sources (alone twoCoins rounds equal)
open QuodLibraryTests.Transport.Programs (lineDeployments)

/-- A scheme whose claim's stage is a description, deployed over the line at a capacity and a
width of slot, at naturals. Its relation is any code: what is compared reads the stage alone. -/
def overLine (description : Description) (naturals : List Nat) (width capacity : Nat) :
    CheckedScheme :=
  ⟨[alone description], .mk equal 0 [] [] [] [], lineDeployment [] 0 width capacity, naturals,
    []⟩

/-! ## The widest block against the capacity -/

-- Two adjacent coins are one block of two, and the third coin a block of its own.
example : (overLine twoCoins [] 1 1).needs.map (·.1) = some 2 := by decide +kernel
example : (overLine twoCoins [] 1 1).coinsPermitted (lineDeployments 1 1) = false := by decide +kernel
example : (overLine twoCoins [] 1 2).coinsPermitted (lineDeployments 1 2) = true := by decide +kernel

-- The reader of the line reads the line at the width and the capacity of its unit's seed alone,
-- so a registry of a seed of one slot gives no coin to a deployment of two.
example : (overLine twoCoins [] 1 2).coinsPermitted (lineDeployments 1 1) = false := by
  decide +kernel

-- Three rounds draw three coins, a block a round: a seed of one slot is enough.
example : (overLine rounds [3] 1 1).needs.map (·.1) = some 1 := by decide +kernel
example : (overLine rounds [3] 1 1).coinsPermitted (lineDeployments 1 1) = true := by decide +kernel

-- The reader of the transcript has no source of coins for either; the reader of the channel
-- gives coins of every type, with no bound on a block.
example : { overLine rounds [3] 1 1 with deployment := .direct }.coinsPermitted
    .transcriptAndChannel = false := by decide +kernel
example : { overLine twoCoins [] 1 1 with deployment := .channel }.coinsPermitted
    .transcriptAndChannel = true := by decide +kernel

/-! ## The coin types against the bytes of a slot

The line's reader decodes a coin of a type from a slot where the bytes of the slot reduce to
it (`coinReduces`), which is what the admission of a scheme reads. -/

example : (lineReader 1 1).decodes (lineDeployment [1] 0 1 1) (fun _ => none) .bool =
    coinReduces (fun _ => none) 1 .bool := rfl

example : coinReduces (fun _ => none) 1 .bool = true := by decide +kernel
example : coinReduces (fun _ => none) 0 .bool = false := by decide +kernel

-- A size that divides the number of values of the slot, whatever its magnitude.
example : coinReduces (fun _ => none) 1 (.bounded 256) = true := by decide +kernel
example : coinReduces (fun _ => none) 1 (.bounded 32) = true := by decide +kernel
example : coinReduces (fun _ => none) 2 (.bounded 65536) = true := by decide +kernel

-- A size that does not divide: up to the number of values of half of the slot's bits.
example : coinReduces (fun _ => none) 1 (.bounded 16) = true := by decide +kernel
example : coinReduces (fun _ => none) 1 (.bounded 15) = true := by decide +kernel
example : coinReduces (fun _ => none) 1 (.bounded 17) = false := by decide +kernel
example : coinReduces (fun _ => none) 1 (.bounded 255) = false := by decide +kernel
example : coinReduces (fun _ => none) 2 (.bounded 255) = true := by decide +kernel
example : coinReduces (fun _ => none) 2 (.bounded 257) = false := by decide +kernel
example : coinReduces (fun _ => none) 3 (.bounded 257) = true := by decide +kernel

-- No coin is below zero, and a coin below one needs no byte.
example : coinReduces (fun _ => none) 8 (.bounded 0) = false := by decide +kernel
example : coinReduces (fun _ => none) 0 (.bounded 1) = true := by decide +kernel

-- A tuple, a sequence, a primitive type with no number of values, a natural and bytes have no
-- coin from a slot at any width.
example : coinReduces (fun _ => none) 2 (.tuple [.bool, .bool]) = false := by decide +kernel
example : coinReduces (fun _ => none) 3 (.sequence 3 fun _ => .bool) = false := by decide +kernel
example : coinReduces (fun _ => none) 64 (.primitive (key% "field")) = false := by decide +kernel
example : coinReduces (fun _ => none) 64 .nat = false := by decide +kernel
example : coinReduces (fun _ => none) 64 .bytes = false := by decide +kernel

/-! ## The programs that a registry generates

The three rounds, at every registry that reads their deployment with the line's reader: the verifier
is the wrapper around the hearer and the decision that projection gives, and the prover the sender
around the program of the one role that speaks. The controls: a registry with the reader of another
width gives neither, nor does the reader of the line for a scheme with a setup stage. -/

/-- The three rounds, over the line at one slot of one byte. -/
def three : CheckedScheme := overLine rounds [3] 1 1

/-- Their hearer. -/
def hearer : Resolved := (three.hearer (vocabulary 1 1)).get (by decide +kernel)
/-- Their decision. -/
def decision : Resolved := (three.decision (vocabulary 1 1)).get (by decide +kernel)
/-- The program of the role that speaks in them. -/
def speaker : Resolved := (three.speaker (vocabulary 1 1)).get (by decide +kernel)

example {deployments : Deployments}
    (read : deployments.reader? (lineDeployment [] 0 1 1) = some (lineReader 1 1)) :
    three.verifier (vocabulary 1 1) deployments = some (lineEntry [] 0 1 1 hearer decision 1
        [rounds.signature.claim, rounds.signature.transcript, rounds.signature.output] []) ∧
      three.prover (vocabulary 1 1) deployments = lineProver [] 0 1 1 rounds.signature speaker :=
  ⟨generated_lineVerifier three rfl read rfl rfl (Option.some_get _).symm (Option.some_get _).symm,
    generated_lineProver three rfl read rfl rfl (decision := decision) (Option.some_get _).symm
      (Option.some_get _).symm⟩
example : (lineProver [] 0 1 1 rounds.signature speaker).isSome = true := by decide +kernel

example : three.verifier (vocabulary 1 1) (lineDeployments 2 1) = none ∧
    three.prover (vocabulary 1 1) (lineDeployments 2 1) = none := by decide +kernel
example : let setup := { three with stages := alone rounds :: three.stages }
    setup.verifier (vocabulary 1 1) (lineDeployments 1 1) = none ∧
      setup.prover (vocabulary 1 1) (lineDeployments 1 1) = none := by decide +kernel

/-! ## The deployment that choices ask for -/

/-- Choices of the line in the format 3, with a transport at these numbers. -/
def asking (numbers : List Nat) : DeploymentChoices :=
  ⟨3, .line [7] ⟨key% "line", record.name, numbers, []⟩, [], []⟩

-- The purpose, the format, the bytes of a slot and the capacity, each in its place.
example : lineDeployment? (asking [2]) 5 = some (lineDeployment [7] 3 2 5) := rfl

-- The transport takes one number.
example : lineDeployment? (asking []) 5 = none := rfl
example : lineDeployment? (asking [2, 2]) 5 = none := rfl

-- Another carrier, and a commitment, which this data has no place for.
example : lineDeployment? { asking [2] with carrier := .channel } 5 = none := rfl
example : lineDeployment? { asking [2] with carrier := .transcript } 5 = none := rfl
example : lineDeployment? { asking [2] with
    commitments := [⟨VectorStage.vectorOf 3, record.name, [2], []⟩] } 5 = none := rfl

end QuodLibraryTests.Transport.Deployment
