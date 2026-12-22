module

public import QuodLibrary.Transport.Wrapper
import Quod.Datum.Check.Code

/-! The hearing program and the decision of the tests of the transport, written by hand, shared
by the run of the verifier on concrete proofs and the goal of a scheme deployed over the line.

The hearing program hears a Boolean, draws a Boolean coin and hears a second Boolean only where
the coin is true, so the coin selects what is heard next; it gives the first Boolean, the coin
and the second Boolean if heard. One decision accepts where the first Boolean is true, and
reads nothing of the claim; the other accepts where the claim is `true` or the first Boolean
is the coin. All pass the check of code. The registry of an assembly whose units supply the reader
of the line alone (`lineDeployments`) is shared here too. -/

namespace QuodLibraryTests.Transport.Programs

open Quod.Datum QuodLibrary.Transport

@[expose] public section

/-- The registry of an assembly whose units supply the reader of the line at a width and a
capacity, and no other: the statement layer's readers and the line's. -/
def lineDeployments (width capacity : Nat) : Demonstrandum.Deployments :=
  .ofReaders [lineReader width capacity]

/-- What the program gives: the first Boolean, the coin and the second Boolean if heard. -/
def heardType : Ty := .tuple [.bool, .bool, .variant [Core.unit, .bool]]

/-- The program hears a Boolean. -/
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

/-- A body that accepts: the unit value. -/
def accept : Body := .mk [.compute Core.unit (.tuple [])] 0

/-- Accepts where the claim is `true`; otherwise where the guess is the coin, by a branch on
the guess and one on the coin, and rejects at the other two. -/
def claimDecision : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, heardType], Core.unit, ⟨[], []⟩⟩
  body := .mk [
    .branch Core.unit .boolean 1 [
      .mk [
        .compute .bool (.project 0 0),
        .compute .bool (.project 1 1),
        .branch Core.unit .boolean 1 [
          .mk [.branch Core.unit .boolean 0 [accept, ending .reject Core.unit]] 0,
          .mk [.branch Core.unit .boolean 0 [ending .reject Core.unit, accept]] 0]] 0,
      accept]] 0

/-- The root that the line of the verifier starts with, in the tests of its run. -/
def root : ByteArray := ⟨#[7]⟩

/-- The tag of the claim in the tests of the run. -/
def tag : ByteArray := ⟨#[9, 7]⟩

end

example : hearing.check = .ok () := by decide +kernel
example : decision.check = .ok () := by decide +kernel
example : claimDecision.check = .ok () := by decide +kernel

end QuodLibraryTests.Transport.Programs
