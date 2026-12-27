module

import Demonstrandum.Statement.Catalogue.Verifier
import Demonstrandum.Statement.Scheme
import DemonstrandumTests.Support.Sources
import QuodLibrary.Provers
import QuodLibraryTests.Transport.Programs
import Quod.Datum.Check.Total

/-!
# Which verifiers a deployment over a line carries

A deployment over a line that commits to nothing carries the wrapper of the line around two
programs, at the purpose, the format, the slot and the capacity that it was made at and at no other.
It carries neither the sender, nor a program alone, nor checked code around the same two programs
that accepts at once and hashes nothing. The registry of a deployment gives a scheme with a setup no
program, and beside no list of provers it gives a scheme its verifier and no prover.

The unit takes one number, the bytes of a slot, and slots of no bytes it does not take: there it
declares nothing and means nothing.
-/

namespace QuodLibraryTests.Transport.Unit

open Quod.Datum Demonstrandum QuodLibrary QuodLibrary.Transport
open QuodLibraryTests.Transport.Programs (heardType hearing decision accept)

/-- A use of the transport, at a number of bytes of a slot. -/
def use (width : Nat) : UnitUse := ⟨key% "line", record.name, [width], [.named key% "shake128"]⟩

/-- A deployment over a line and nothing beside. -/
def over (purpose : List UInt8) (format width : Nat) : DeploymentChoices :=
  ⟨format, .line purpose (use width), [], []⟩

/-- The hearing program and the decision of the tests, as a scheme gives them to a transport. -/
def programs : Programs :=
  ⟨0, .bool, heardType, Core.unit, .mk hearing 0 [] [] [] [], .mk decision 0 [] [] [] []⟩

/-- The line around the two programs. -/
def made (purpose : List UInt8) (format width capacity : Nat) : Resolved :=
  lineEntry purpose format width capacity programs.hearer programs.decision 0
    [.bool, heardType, Core.unit] []

/-- Whether a deployment at the purpose of one byte 7, in the first format, with slots of one byte
and blocks of two coins, carries a verifier. -/
def carried (verifier : Resolved) : Bool := catalogue.carries (over [7] 0 1) 2 verifier

/-- **A deployment over a line makes the line around the programs of a scheme**, at each purpose,
format, slot and capacity at which the transport's words are a vocabulary. -/
theorem makes (purpose : List UInt8) (format : Nat) {width : Nat} (positive : width ≠ 0)
    (capacity : Nat) (programs : Programs) :
    catalogue.verifier (over purpose format width) capacity programs =
      some (lineEntry purpose format width capacity programs.hearer programs.decision
        programs.naturals [programs.claim, programs.transcript, programs.output] []) := by
  have places : catalogue.place capacity (use width) =
      some (placed width capacity (use width).key) :=
    (ite_eq_right positive : unit.meaning (use width) capacity = _)
  have here : [use width].mapM (catalogue.place capacity) =
      some [placed width capacity (use width).key] := by
    simp [places]
  exact Catalogue.verifier_of_placed (choices := over purpose format width) rfl here rfl places rfl
    programs

example (purpose : List UInt8) (format : Nat) {width : Nat} (positive : width ≠ 0)
    (capacity : Nat) :
    catalogue.carries (over purpose format width) capacity (made purpose format width capacity) =
      true :=
  Catalogue.carries_iff.mpr ⟨programs, makes purpose format positive capacity programs⟩

/-- **What is made at one purpose and in one format is carried at no other.** -/
example {purpose purpose' : List UInt8} {format format' width capacity : Nat} (positive : width ≠ 0)
    (carries : catalogue.carries (over purpose' format' width) capacity
      (made purpose format width capacity) = true) : purpose' = purpose ∧ format' = format :=
  have both := Catalogue.carries_told (choices := over purpose' format' width)
    (other := over purpose format width) rfl rfl carries
    (Catalogue.carries_iff.mpr ⟨programs, makes purpose format positive capacity programs⟩)
  ⟨both.1, both.2.1⟩

example : carried (made [7] 0 1 2) = true := by decide +kernel
-- Another purpose, format, slot and capacity.
example : carried (made [8] 0 1 2) = false := by decide +kernel
example : carried (made [7] 1 1 2) = false := by decide +kernel
example : carried (made [7] 0 2 2) = false := by decide +kernel
example : carried (made [7] 0 1 3) = false := by decide +kernel

/-- Code that takes what a verifier of the line takes, has the same types and the same two programs
in its first two slots, and accepts at once. -/
def idle : Resolved :=
  .mk {
    vocabulary := ⟨[], [], [], []⟩
    families := [⟨0, .data⟩, ⟨0, .any⟩, ⟨0, .any⟩]
    interfaces := [.queries]
    slots := [hearing.signature, decision.signature]
    packages := []
    signature := ⟨0, [.bytes, .bool, .bytes], Core.unit, ⟨[], [.direct 0]⟩⟩
    body := accept } 0 [.bool, heardType, Core.unit] [[]]
    [(programs.hearer, []), (programs.decision, [])] []

-- It is checked code that cannot stop, the transport finds the two programs in it, and it is no
-- line.
example : idle.checked (vocabulary 1 2) = true ∧ idle.stopFree = true := by decide +kernel
example : unwrapped idle = some programs := rfl
example : carried idle = false := by decide +kernel

-- The sender at the same root, and a decision alone.
example : carried (senderInstance (lineRoot [7]) 0 1 2 (.mk hearing 0 [] [] [] []) 0 1
    [.bool, heardType, Core.unit] []) = false := by decide +kernel
example : carried programs.decision = false := by decide +kernel

-- A proof that is the transcript, and one that is heard as it is said, have no transport, so
-- nothing is carried.
example : [Carrier.line [7] (use 1), .transcript, .channel].map (fun carrier =>
    catalogue.carries { over [7] 0 1 with carrier := carrier } 2 (made [7] 0 1 2)) =
      [true, false, false] := by decide +kernel

/-! ## The programs of a scheme -/

/-- Three rounds of a message and a coin. What it says of a deployment is not read. -/
def three : CheckedScheme :=
  ⟨[DemonstrandumTests.Sources.alone DemonstrandumTests.Sources.rounds],
    .mk DemonstrandumTests.Sources.equal 0 [] [] [] [], .direct, [3], []⟩

/-- Whether the registry of a deployment over a line, beside a list of provers, gives a scheme a
verifier and a prover. -/
def generates (provers : Provers) (scheme : CheckedScheme) : Bool × Bool :=
  let deployments := catalogue.registry provers (over [7] 0 1) 1 fun _ => none
  ((scheme.verifier (vocabulary 1 1) deployments).isSome,
    (scheme.prover (vocabulary 1 1) deployments).isSome)

-- The rounds, and the rounds after a setup of the same rounds.
example : [three, { three with stages := three.stages ++ three.stages }].map (generates provers) =
    [(true, true), (false, false)] := by decide +kernel
-- With nothing that makes provers.
example : generates [] three = (true, false) := by decide +kernel

/-! ## The arguments that the unit takes -/

-- In its record and in its meaning.
example : [[1], [2], [0], [1, 2], []].map (fun arguments =>
    ((record.declares key% "line" arguments 2).isSome,
      (meaning { use 1 with arguments := arguments } 2).isSome)) =
    [(true, true), (true, true), (false, false), (false, false), (false, false)] := by
  decide +kernel

/-! ## The coins that the line draws -/

/-- The number of values of a primitive type that a coin is drawn of. -/
def sizes (key : Key) : Option Nat := if key = key% "field" then some 3 else none

-- A slot of one byte reduces to three values and to two, and to no more than 16 that do not divide
-- 256. No coin is a type that nothing ranks, or a tuple.
example : [GroundTy.primitive key% "field", .bool, .bounded 17, .primitive key% "group",
    .tuple [.bool]].map (provers.decodes (over [7] 0 1) 2 sizes) =
      [true, true, false, false, false] := by decide +kernel

end QuodLibraryTests.Transport.Unit
