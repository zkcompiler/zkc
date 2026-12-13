module

public import Quod.Description.Check

/-!
# Calling a description

Use two roles with equal witness and result types. A type check alone cannot detect a
permutation. Test the actual instructions, static sites and child requests separately.
-/

namespace QuodTests.Description.Calls

open Quod.Datum

@[expose] public section

def words : Vocabulary := ⟨[], [], [], []⟩
def quiet : Interface := ⟨[], []⟩
def message : Ty := .tuple [.bool]
def sender : Role := ⟨false, .bool, .bool, quiet, [Core.send.key], []⟩
def receiver (verifier : Bool) : Role := ⟨verifier, .bool, .bool, quiet, [], []⟩

def requests : List Request :=
  [.decide, .live [], .live [0], .live [1], .live [0, 1], .live [1, 0], .live [1, 0, 1]]

def vector (length : Size) : Ty := .sequence .bool length

def signature (n : Nat) (length : Size) (verifier : Bool := true) : DescriptionSignature :=
  ⟨n, [sender, receiver verifier], vector length, vector length, message, quiet⟩

def child (verifier : Bool := true) : Description where
  vocabulary := words
  slots := []
  interfaces := []
  families := []
  packages := []
  protocols := []
  signature := signature 1 (.parameter 0) verifier
  body := .mk [.send 0 .bool 1] [3, 2, 1]

def two : Size := .literal 2
def three : Size := .literal 3

/-- Two slots and three sites. At the second site the players swap. At the third the
same player supplies both witnesses and receives both results. -/
def parent : Description := { child true with
  signature := ⟨0, [sender, sender], Core.unit, Core.unit,
    .tuple [message, message, message], quiet⟩
  protocols := [signature 0 two, signature 0 three]
  body := .mk [
    .shared (.compute .bool (.boolean true)),
    .shared (.compute (vector two) (.sequence [0, 0])),
    .shared (.compute (vector three) (.sequence [1, 1, 1])),
    .invoke 0 [] [0, 1] 1 [4, 3] (vector two) [.bool, .bool] message,
    .invoke 1 [] [1, 0] 4 [7, 8] (vector three) [.bool, .bool] message,
    .invoke 0 [] [0, 0] 9 [12, 12] (vector two) [.bool, .bool] message] [17, 0, 5] }

def sendBit : Description := { child true with
  signature := ⟨0, [sender], .bool, .bool, message, quiet⟩
  body := .mk [.send 0 .bool 0] [2, 1] }

/-- Both positions 2 and 3 after the invocation have the same type. Read the child's
message at 2 or the caller's earlier copy of the claim at 3. -/
def readAfterCall (position : Nat) : Description := { sendBit with
  protocols := [sendBit.signature]
  signature := { sendBit.signature with transcript := .tuple [message] }
  body := .mk [
    .shared (.compute message (.tuple [1])),
    .invoke 0 [] [0] 2 [1] .bool [.bool] message,
    .shared (.compute .bool (.project position 0))] [0, 1] }

end

end QuodTests.Description.Calls
