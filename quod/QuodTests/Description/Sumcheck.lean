module

public import Quod.Description.Check
public import QuodTests.Description.Thread

/-!
# A product sumcheck with a replaceable last protocol

The first natural counts rounds and the second controls message length. The prover carries
a private table, the public computation carries a field element, and the decision checks
each message. At the end an abstract protocol consumes the point and the reduced claim.
One implementation evaluates a public table. Another sends an oracle message and asks
the decision to read it. The arithmetic primitives have signatures here. The tests check
typing and linking, without assuming algebraic properties of those primitives.
-/

namespace QuodTests.Description.Sumcheck

open Quod.Datum

@[expose] public section

def unit := Core.unit
def field : Ty := .primitive key% "field"
def n : Size := .parameter 0
def q : Size := .parameter 1
def degree := q.add (.literal 1)
def g : Ty := .sequence field (q.add (.literal 2))
def row : Ty := .sequence field degree
def table (k : Size) : Ty := .sequence row (.two k)
def roundTy : Ty := .tuple [g, field]
def two : Size := .literal 2
def handle : Ty := .handle key% "codeword" [two] [field]
def query : OperationKey := .ofKind key% "codeword" .query
def send : OperationKey := .ofKind key% "codeword" .send
def vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [
    QuodTests.Description.Thread.function key% "field.eq" [field, field] .bool,
    QuodTests.Description.Thread.function key% "field.add" [field, field] field,
    QuodTests.Description.Thread.function key% "field.mul" [field, field] field,
    QuodTests.Description.Thread.function key% "field.sub" [field, field] field,
    ⟨key% "poly.eval", ⟨2, []⟩, [g, field], field, false, false⟩,
    QuodTests.Description.Thread.function key% "field.ofNat" [.nat] field,
    ⟨key% "sequence.pairs", ⟨1, [⟨0, .data⟩]⟩, [.sequence (.parameter 0 []) (.two (n.add (.literal 1)))],
      .sequence (.tuple [.parameter 0 [], .parameter 0 []]) (.two n), false, false⟩]
  operations := []
  kinds := [QuodTests.Description.Thread.codeword]

def checkRound : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [field, g], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute field (.function Core.sequenceGet.key ⟨[.literal 0, degree], [field]⟩ [0]),
    .compute field (.function Core.sequenceGet.key ⟨[.literal 1, q], [field]⟩ [1]),
    .compute field (.function key% "field.add" ⟨[], []⟩ [1, 0]),
    .compute .bool (.function key% "field.eq" ⟨[], []⟩ [0, 4])] 0

def num (v : NatExpr) : Statement := .compute .nat (.natural v)
def toField : Statement := .compute field (.function key% "field.ofNat" ⟨[], []⟩ [0])
def applyPair (key : Key) (x y : Nat) : Statement :=
  .compute field (.function key ⟨[], []⟩ [x, y])

/-- Pair corresponding positions from the two halves. Its interpretation remains an obligation.
A get at the two binders inside a different loop fails even for extensionally equal lengths. -/
def pairs (pos : Nat) : Statement :=
  .compute (.sequence (.tuple [row, row]) (.two n))
    (.function key% "sequence.pairs" ⟨[n], [row]⟩ [pos])

def low : Statement := .compute row (.project 1 0)
def high : Statement := .compute row (.project 2 1)

/-- For each of 0 through the degree, sum the product of the paired interpolations. -/
def message : Def := { checkRound with
  signature := ⟨2, [table (n.add (.literal 1))], g, ⟨[], []⟩⟩
  body := .mk [
    pairs 0, .compute unit (.tuple []),
    .loop (.tuple [unit, g]) (q.add (.literal 2)) unit 0 [] field (.mk [
      num (.index 0), toField, num (.literal 0), toField, num (.literal 1), toField,
      .loop (.tuple [field, .sequence unit (.two n)]) (.two n) field 2 [8] unit (.mk [
        low, high,
        .loop (.tuple [field, .sequence unit degree]) degree field 4 [1, 0] unit (.mk [
          applyPair key% "field.sub" 1 2,
          applyPair key% "field.mul" 12 0,
          applyPair key% "field.add" 4 0,
          applyPair key% "field.mul" 3 0,
          .compute unit (.tuple []),
          .compute (.tuple [field, unit]) (.tuple [1, 0])] 0),
        .compute field (.project 0 0),
        applyPair key% "field.add" 4 0,
        .compute unit (.tuple []),
        .compute (.tuple [field, unit]) (.tuple [1, 0])] 0),
      .compute field (.project 0 0),
      .compute (.tuple [unit, field]) (.tuple [8, 0])] 0),
    .compute g (.project 0 1)] 0 }

def fold : Def := { checkRound with
  signature := ⟨2, [table (n.add (.literal 1)), field], table n, ⟨[], []⟩⟩
  body := .mk [
    pairs 1, .compute unit (.tuple []),
    .loop (.tuple [unit, table n]) (.two n) unit 0 [1] row (.mk [
      low, high,
      .compute unit (.tuple []),
      .loop (.tuple [unit, row]) degree unit 0 [2, 1] field (.mk [
        applyPair key% "field.sub" 1 2,
        applyPair key% "field.mul" 11 0,
        applyPair key% "field.add" 4 0,
        .compute (.tuple [unit, field]) (.tuple [3, 0])] 0),
      .compute row (.project 0 1),
      .compute (.tuple [unit, row]) (.tuple [5, 0])] 0),
    .compute (table n) (.project 0 1)] 0 }

def challenges : Def := { checkRound with
  signature := ⟨2, [.sequence roundTy n], .sequence field n, ⟨[], []⟩⟩
  body := .mk [
    .compute unit (.tuple []),
    .loop (.tuple [unit, .sequence field n]) n unit 0 [1] field (.mk [
      .compute field (.project 1 1),
      .compute (.tuple [unit, field]) (.tuple [1, 0])] 0),
    .compute (.sequence field n) (.project 0 1)] 0 }

def ask : Def := { checkRound with
  signature := ⟨0, [handle, .bounded two, field], .bool, ⟨[query], []⟩⟩
  body := .mk [
    .op field query ⟨[two], [field]⟩ [2, 1],
    .compute .bool (.function key% "field.eq" ⟨[], []⟩ [0, 1])] 0 }

def family (position : Nat) : Ty := .parameter position [n, q]
def terminalClaim : Ty := .tuple [family 0, .sequence field n, field]

def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

def terminalSignature : DescriptionSignature where
  naturals := 2
  roles := [⟨false, family 1, unit, ⟨[], [.direct 1]⟩, [.sends 2], []⟩, verifier]
  claim := terminalClaim
  output := family 3
  transcript := family 2
  decisionInterface := ⟨[], [.direct 0]⟩

def helpers := [checkRound, message, fold, challenges]

def sumcheck (own : InterfaceBound) : Description where
  vocabulary := vocabulary
  families := [⟨2, .any⟩, ⟨2, .any⟩, ⟨2, .any⟩, ⟨2, .any⟩]
  interfaces := [.queries, own, .sent]
  slots := helpers.map (·.signature)
  packages := []
  protocols := [terminalSignature]
  signature := {
    naturals := 2
    roles := [⟨false, .tuple [table n, family 1], unit, ⟨[], [.direct 1]⟩, [.fixed Core.send.key, .sends 2], []⟩,
      verifier]
    claim := .tuple [field, family 0]
    output := family 3
    transcript := .tuple [.sequence roundTy n, family 2]
    decisionInterface := ⟨[], [.direct 0]⟩ }
  body := .mk [
    .shared (.compute field (.project 2 0)),
    .own 0 (.compute (table n) (.project 2 0)),
    .own 0 (.compute (family 1) (.project 3 1)),
    .loop n [⟨.everyone, field, 2⟩, ⟨.roles [0], table (.index 1), 1⟩] []
      (.mk [
        .own 0 (.call g 1 [.index 1, q] [0]),
        .send 0 g 0,
        .coin 1 field,
        .tell 0 [n, q] [4, 1],
        .shared (.compute field (.function key% "poly.eval" ⟨[n, q], []⟩ [1, 0])),
        .own 0 (.call (table (.index 1)) 2 [.index 1, q] [4, 1])] [1, 0]),
    .shared (.call (.sequence field n) 3 [n, q] [0]),
    .shared (.compute (family 0) (.project 9 1)),
    .shared (.compute terminalClaim (.tuple [0, 1, 4])),
    .invoke 0 [n, q] [0, 1] 0 [6, 9] (family 3) [unit, unit] (family 2)] [2, 1, 0]

def terminal (sample : Bool) : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [ask.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 2
    roles := [⟨false, field, unit, ⟨if sample then [Core.sample.key] else [], []⟩,
      [.fixed send], []⟩, verifier]
    claim := .tuple [unit, .sequence field n, field]
    output := field
    transcript := .tuple [handle, .bounded two]
    decisionInterface := ⟨[query], []⟩ }
  body := .mk ([
    .own 0 (.compute (.sequence field two) (.sequence [1, 1])),
    .sendOracle 0 (key% "codeword") ⟨[two], [field]⟩ 0,
    .coin 1 (.bounded two),
    .shared (.compute field (.project 5 2)),
    .tell 0 [] [2, 1, 0]] ++
    (if sample then [.perform 0 field Core.sample.key ⟨[], [field]⟩ []] else []) ++
    [.shared (.compute unit (.tuple []))]) [if sample then 2 else 1, 0, 0]

def directClaim : Ty := .tuple [table n, .sequence field n, field]

/-- The verifier folds the public table along the point and multiplies its remaining row. -/
def evaluate : Def := { checkRound with
  slots := [fold.signature]
  signature := ⟨2, [directClaim], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute (table n) (.project 0 0),
    .compute (.sequence field n) (.project 1 1),
    .compute field (.project 2 2),
    .loop (.tuple [table (.literal 0), .sequence unit n]) n (table (.index 1)) 2 [1] unit (.mk [
      .call (table (.index 1)) 0 [.index 1, q] [0, 1],
      .compute unit (.tuple []),
      .compute (.tuple [table (.index 1), unit]) (.tuple [1, 0])] 0),
    .compute (table (.literal 0)) (.project 0 0),
    .compute row (.function Core.sequenceGet.key ⟨[.literal 0, .literal 0], [row]⟩ [0]),
    num (.literal 1), toField,
    .loop (.tuple [field, .sequence unit degree]) degree field 0 [2] unit (.mk [
      applyPair key% "field.mul" 0 1,
      .compute unit (.tuple []),
      .compute (.tuple [field, unit]) (.tuple [1, 0])] 0),
    .compute field (.project 0 0),
    .compute .bool (.function key% "field.eq" ⟨[], []⟩ [0, 7])] 0 }

def direct : Description := { terminal false with
  slots := [evaluate.signature]
  signature := {
    naturals := 2
    roles := [⟨false, unit, unit, ⟨[], []⟩, [], []⟩, { verifier with says := [] }]
    claim := directClaim
    output := unit
    transcript := unit
    decisionInterface := ⟨[], []⟩ }
  body := .mk [.tell 0 [n, q] [2], .shared (.compute unit (.tuple []))] [0, 2, 1] }

def installation (sample : Bool) : List (List OperationKey) :=
  [[query], if sample then [Core.sample.key] else [], [send]]

def families : List Ty := [unit, field, (terminal false).signature.transcript, field]

def directArgs : List Ty :=
  [.sequence (.sequence field ((Size.index 2).add (.literal 1))) (.two (.index 1)), unit, unit, unit]

end

end QuodTests.Description.Sumcheck
