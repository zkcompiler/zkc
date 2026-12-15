module

import QuodLibrary.Transport.Line
import DemonstrandumTests.Support.Sources

/-! What admission compares at the registry of an assembly whose units supply the reader of the
line at a width and a capacity of the seed (`lineDeployments`): the widest block of coins that the claim's hearer draws at the
scheme's naturals against the capacity of the seed, and each coin type that it draws against
the bytes of a slot.

The widest block is the most coins with nothing heard between them, not the count of coins: two
adjacent coins overflow a seed of one slot, and three rounds of one coin each, heard between,
do not. The bytes that the line counts for a coin type are those that the reader of a slot
takes, paired here with the reader itself: a coin below 257 takes two bytes and is not read
from one, a coin below 256 is read from one, and a coin below zero is never read. A primitive
coin type is read by a format that the deployment does not name, so the line does not support
it. -/

namespace QuodLibraryTests.Transport.Deployment

open Demonstrandum Quod.Datum QuodLibrary.Transport
open DemonstrandumTests.Sources (alone twoCoins rounds equal)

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

/-! ## The coin types against the bytes of a slot -/

example : lineSupports 1 .bool = true := by decide +kernel
example : lineSupports 0 .bool = false := by decide +kernel

-- A coin below 257 takes two bytes: the reader reads none from one byte, and one from two.
example : lineSupports 1 (.bounded 257) = false := by decide +kernel
example : readBelow 257 [5] = none := by decide +kernel
example : lineSupports 2 (.bounded 257) = true := by decide +kernel
example : (readBelow 257 [5, 0]).isSome = true := by decide +kernel

-- A coin below 256 takes one byte.
example : lineSupports 1 (.bounded 256) = true := by decide +kernel
example : (readBelow 256 [5]).isSome = true := by decide +kernel

-- No coin is below zero.
example : lineSupports 8 (.bounded 0) = false := by decide +kernel
example : readBelow 0 [5, 0, 0, 0, 0, 0, 0, 0] = none := by decide +kernel

-- A tuple of coins takes the bytes of each, one after another, from one slot.
example : lineSupports 1 (.tuple [.bool, .bool]) = false := by decide +kernel
example : lineSupports 2 (.tuple [.bool, .bool]) = true := by decide +kernel
example : lineSupports 3 (.sequence 3 fun _ => .bool) = true := by decide +kernel
example : lineSupports 2 (.sequence 3 fun _ => .bool) = false := by decide +kernel

-- A primitive coin type, a natural and bytes are not supported at any width.
example : lineSupports 64 (.primitive (key% "field")) = false := by decide +kernel
example : lineSupports 64 .nat = false := by decide +kernel
example : lineSupports 64 .bytes = false := by decide +kernel

end QuodLibraryTests.Transport.Deployment
