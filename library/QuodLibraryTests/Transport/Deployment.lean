module

import Quod.Datum.Equality
import QuodLibrary.Provers
import QuodLibrary.Transport.Chosen
import QuodLibrary.Transport.Generated
import QuodLibrary.Transport.Opening.Generated
import QuodLibraryTests.Support.VectorStage
import DemonstrandumTests.Support.Sources

/-! What is compared at the deployment over the line at a width and a capacity of the seed
(`lineDeployment`): the widest block of coins that the claim's hearer draws at the scheme's naturals
against the capacity of the seed, which admission asks (`CheckedScheme.blocksFit`), and each coin
type that it draws against the bytes of a slot, which the coverage of a goal asks at the numbers of
values of a model (`CheckedScheme.coinsDrawn`).

The widest block is the most coins with nothing heard between them, not the count of coins: two
adjacent coins overflow a seed of one slot, and three rounds of one coin each, heard between,
do not. The coin types that the line supports at a width are those that the reader of a slot
reduces its bytes to, paired here with the reader itself: from one byte a coin below 256 and a
coin below 16 are read, a coin below 17, below 255 and below 257 are not, and a coin below zero
is never read. A primitive type is read where it has a number of values, by the same rule at that
number. A sequence and a tuple are not reduced from a slot, so the line does not support them.

Then the programs that the deployment makes of a scheme (`generated_lineVerifier`,
`generated_lineProver`), and last that the library's catalogue makes this deployment of an author's
choices over the line (`deployment_of_line`). -/

namespace QuodLibraryTests.Transport.Deployment

open Demonstrandum Quod.Datum QuodLibrary QuodLibrary.Transport
open DemonstrandumTests.Sources (alone twoCoins rounds equal)

/-- A scheme whose claim's stage is a description, at naturals. Its relation is any code: what is
compared reads the stage alone. -/
def schemeOf (description : Description) (naturals : List Nat) : CheckedScheme :=
  ⟨[alone description], .mk equal 0 [] [] [] [], naturals, []⟩

/-- The deployment over the line at a width and a capacity of the seed. -/
def overLine (width capacity : Nat) : Deployment := lineDeployment [] 0 width capacity

/-! ## The widest block against the capacity -/

-- Two adjacent coins are one block of two, and the third coin a block of its own.
example : (schemeOf twoCoins []).needs.map (·.1) = some 2 := by decide +kernel
example : (schemeOf twoCoins []).blocksFit (overLine 1 1) = false := by decide +kernel
example : (schemeOf twoCoins []).blocksFit (overLine 1 2) = true := by decide +kernel

-- Three rounds draw three coins, a block a round: a seed of one slot is enough.
example : (schemeOf rounds [3]).needs.map (·.1) = some 1 := by decide +kernel
example : (schemeOf rounds [3]).blocksFit (overLine 1 1) = true := by decide +kernel

-- The deployment whose proof is the transcript has no source of coins for either; the one over a
-- channel has no bound on a block.
example : (schemeOf rounds [3]).blocksFit .transcript = false := by decide +kernel
example : (schemeOf twoCoins []).blocksFit .channel = true := by decide +kernel

/-! ## The coin types against the bytes of a slot

The deployment over the line draws a coin of a type where the bytes of a slot reduce to it
(`coinReduces`), given how many values each primitive type has. -/

example (purpose : List UInt8) (profile width capacity : Nat) (sizes : Key → Option Nat)
    (type : GroundTy) : (lineDeployment purpose profile width capacity).decodes sizes type =
      coinReduces sizes width type := rfl

-- The Boolean coins of the stage are drawn from a slot of one byte, not from one of none, and not
-- where the proof is the transcript. The channel gives coins of every type.
example : [overLine 0 2, overLine 1 2, .transcript, .channel].map
    ((schemeOf twoCoins []).coinsDrawn · fun _ => none) = [false, true, false, true] := by
  decide +kernel
-- Of a stage that does not stand at the naturals neither is so, at any deployment.
example : (schemeOf rounds []).needs = none ∧ (schemeOf rounds []).blocksFit .channel = false ∧
    (schemeOf rounds []).coinsDrawn .channel (fun _ => none) = false := by decide +kernel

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

/-! ## The programs that the deployment makes

Of the three rounds, at every purpose, profile, width and capacity: the verifier is the wrapper
around the hearer and the decision that projection gives, and the prover the sender around the
program of the one role that speaks. The controls: at slots of another width the verifier is
another, and of a scheme with a setup stage neither program is made. Nor is one made by the
deployment with commitments at no use (`not_generated_of_no_use`): where nothing is committed to,
this is the one deployment over the line. -/

/-- The three rounds. -/
def three : CheckedScheme := schemeOf rounds [3]

/-- Their hearer. -/
def hearer : Resolved := (three.hearer (vocabulary 1 1)).get (by decide +kernel)
/-- Their decision. -/
def decision : Resolved := (three.decision (vocabulary 1 1)).get (by decide +kernel)
/-- The program of the role that speaks in them. -/
def speaker : Resolved := (three.speaker (vocabulary 1 1)).get (by decide +kernel)

example (purpose : List UInt8) (profile width capacity : Nat) :
    let deployment := lineDeployment purpose profile width capacity
    three.verifier (vocabulary 1 1) deployment = some (lineInstance (lineRoot purpose) profile width
        capacity hearer decision 1 [rounds.signature.claim, rounds.signature.transcript,
          rounds.signature.output]) ∧
      three.prover (vocabulary 1 1) deployment =
        lineProver purpose profile width capacity rounds.signature speaker :=
  ⟨generated_lineVerifier three rfl rfl (Option.some_get _).symm (Option.some_get _).symm,
    generated_lineProver three rfl rfl (decision := decision) (Option.some_get _).symm
      (Option.some_get _).symm⟩
example : (lineProver [] 0 1 1 rounds.signature speaker).isSome = true := by decide +kernel

example : three.verifier (vocabulary 1 1) (overLine 2 1) ≠
    three.verifier (vocabulary 1 1) (overLine 1 1) := by decide +kernel
example : let setup := { three with stages := alone rounds :: three.stages }
    setup.verifier (vocabulary 1 1) (overLine 1 1) = none ∧
      setup.prover (vocabulary 1 1) (overLine 1 1) = none := by decide +kernel
example (purpose : List UInt8) (profile width capacity : Nat) :
    let deployment := committedDeployment (vocabulary 1 1) [] purpose profile width capacity
    three.verifier (vocabulary 1 1) deployment = none ∧
      three.prover (vocabulary 1 1) deployment = none :=
  not_generated_of_no_use _ _ three purpose profile width capacity

/-! ## The deployment that choices ask for -/

/-- Choices of the line in the format 3, with a transport at these numbers. -/
def asking (numbers : List Nat) : DeploymentChoices :=
  ⟨3, .line [7] ⟨key% "line", record.name, numbers, [.named key% "shake128"]⟩, [], []⟩

-- The purpose, the format, the bytes of a slot and the capacity, each in its place.
example : catalogue.deployment provers (asking [2]) 5 = lineDeployment [7] 3 2 5 :=
  deployment_of_line rfl rfl rfl rfl (by decide +kernel) rfl rfl

/-- Whether the library's catalogue makes of choices a verifier and a prover of the three rounds. -/
def makes (choices : DeploymentChoices) : Bool × Bool :=
  let deployment := catalogue.deployment provers choices 5
  ((three.verifier (vocabulary 2 5) deployment).isSome,
    (three.prover (vocabulary 2 5) deployment).isSome)

-- The transport takes one number, of some bytes.
example : [[2], [], [2, 2], [0]].map (makes <| asking ·) =
    [(true, true), (false, false), (false, false), (false, false)] := by decide +kernel
-- Another carrier.
example : [Carrier.channel, .transcript].map (fun carrier => makes { asking [2] with carrier }) =
    [(false, false), (false, false)] := by decide +kernel
-- With a commitment the deployment commits to its kind, which the one over the line alone does not.
example : (catalogue.deployment provers { asking [2] with
      commitments := [⟨VectorStage.vectorOf 3, Clear.record.name, [], []⟩] } 5).kinds =
        [(VectorStage.vectorOf 3).key] ∧ (lineDeployment [7] 3 2 5).kinds = [] :=
  ⟨rfl, rfl⟩

end QuodLibraryTests.Transport.Deployment
