module

public import Quod.Datum.Check.Code
public import QuodTests.Description.Thread
import QuodTests.Support.KernelRfl

/-!
An item written once under a caller whose types mention a natural that the item does not
have, and whose code performs an operation that the item does not know. The check of a
proximity test asks its first oracle at an index, by a slot; it has one natural, the length,
and one parameter of its interfaces, what a query of the first oracle asks. Under a caller
that batches `m` codewords, the first oracle is the codewords and a coin, and a query of it
is the caller's code, which asks the caller's kind. The check's instance has `m` of its own,
and binds the parameter to the query of that kind.

Linking reads headers and signatures, so the bodies here are the smallest of their type. Every
definition here passes its check, so where an instance is refused, it is for what it binds.
-/

namespace QuodTests.Datum.Instance

open Quod.Datum QuodTests.Description.Thread

@[expose] public section

/-- A handle of a codeword of field elements of a length. -/
def codewordAt (length : Size) : Ty := .handle key% "codeword" [length] [field]

def queryCodeword : OperationKey := .ofKind key% "codeword" .query

def withCodeword : Vocabulary :=
  ⟨[⟨key% "field", true⟩], [function key% "field.zero" [] field], [], [codeword]⟩

/-- No kind: what an item that is written once for every caller declares. -/
def fieldOnly : Vocabulary := ⟨[⟨key% "field", true⟩], [], [], []⟩

/-- What a query of the first oracle asks: a parameter, bound at linking. -/
def firstOracle : Interface := ⟨[], [.direct 0]⟩

/-- The check, written once: one natural, the length; one family, its first oracle at a
length; one parameter of its interfaces, which may be bound to queries; one slot, a query of
the first oracle at an index. It declares no kind. -/
def check : Def where
  vocabulary := fieldOnly
  families := [⟨1, .any⟩]
  interfaces := [.queries]
  slots := [⟨1, [.parameter 0 [.parameter 0], .bounded (.parameter 0)], field, firstOracle⟩]
  packages := []
  signature := ⟨1, [.parameter 0 [.parameter 0], .bounded (.parameter 0)], .bool, firstOracle⟩
  body := .mk [.call field 0 [.parameter 0] [1, 0], .compute .bool (.boolean true)] 0

/-- The first oracle of a batch of `m` codewords of length `n`: the codewords and the coin.
`m` is the instance's natural. `n` is the family's argument: the innermost public natural
outside the sequence, and the third inside it, which binds two. -/
def batchOracle : Ty := .tuple [.sequence (codewordAt (.index 2)) (.parameter 0), field]

/-- The batch's query code, with two naturals, `m` and `n`. -/
def batchQuery : Def where
  vocabulary := withCodeword
  families := []
  interfaces := []
  slots := []
  packages := []
  signature :=
    ⟨2, [.tuple [.sequence (codewordAt (.parameter 1)) (.parameter 0), field],
      .bounded (.parameter 1)], field, [queryCodeword]⟩
  body := .mk [.compute field (.project 1 1)] 0

/-- The check under the batch: one natural of its own, `m`; its parameter bound to the query
of a codeword; its slot filled by the batch's query at `m`. -/
def checkUnderBatch : Resolved :=
  .mk check 1 [batchOracle] [[queryCodeword]] [(.mk batchQuery 0 [] [] [] [], [.parameter 0])] []

example : checkUnderBatch.checked withCodeword = true := by decide +kernel

-- An instance is judged in the vocabulary of whoever uses it. The item declares no kind and
-- is linked under a caller that does: its family is bound to a type of the caller's kind,
-- which the item never mentions. Where the vocabulary of the use does not declare the kind,
-- the same instance does not fit.
example : check.toHeader.fits fieldOnly 1 [batchOracle] [[queryCodeword]]
    [(.mk batchQuery 0 [] [] [] [], [.parameter 0])] [] = false := by decide

-- A family of data: an instance binds it to a type that holds no handle. The batch's first
-- oracle holds handles, so the check's family is of any type: the same instance with the
-- family of data does not fit.
example : (Resolved.mk { check with families := [⟨1, .data⟩] } 1 [batchOracle] [[queryCodeword]]
    [(.mk batchQuery 0 [] [] [] [], [.parameter 0])] []).checked withCodeword = false := by
  decide +kernel
example : (Header.mk withCodeword [⟨0, .data⟩] [] [] []).fits withCodeword 0
    [.tuple [.bool, field]] [] [] [] = true := by decide
example : (Header.mk withCodeword [⟨0, .data⟩] [] [] []).fits withCodeword 0
    [.sequence (codewordAt (.literal 2)) (.literal 3)] [] [] [] = false := by decide
example : (Header.mk withCodeword [⟨0, .any⟩] [] [] []).fits withCodeword 0
    [.sequence (codewordAt (.literal 2)) (.literal 3)] [] [] [] = true := by decide
-- A type that fills a family is well formed in the vocabulary of the use: a handle has the
-- naturals and the types of its kind, each type of the class that the kind declares, and
-- every size is in normal form.
example : [Ty.handle key% "codeword" [.literal 2] [], .handle key% "codeword" [] [field],
    .handle key% "codeword" [.literal 2] [.handle key% "codeword" [.literal 2] [field]],
    .handle key% "word" [.literal 2] [field], .primitive key% "group",
    .bounded (.mk [.mk 2 [] (.mk []), .mk 3 [] (.mk [])])].map
      (fun type => (Header.mk withCodeword [⟨0, .any⟩] [] [] []).fits withCodeword 0 [type] []
        [] []) = [false, false, false, false, false, false] := by decide
-- A type that fills a family has a value by its form, whatever the family's class is.
example : [Ty.variant [], .bounded (.parameter 0), .tuple [.bool, .bounded (.literal 0)]].map
    (fun type => (Header.mk withCodeword [⟨0, .any⟩] [] [] []).fits withCodeword 1 [type] []
      [] []) = [false, false, false] := by decide
example : (Header.mk withCodeword [⟨0, .any⟩] [] [] []).fits withCodeword 1
    [.bounded ((Size.parameter 0).add (.literal 1))] [] [] [] = true := by decide
-- A kind is one of data where what it holds, is asked at and answers are written with no
-- handle, over type parameters of a class of data.
example : (KindDecl.mk key% "word" ⟨1, [.data]⟩ (.sequence (.parameter 0 []) (.parameter 0))
    (.bounded (.parameter 0)) (.parameter 0 []) Core.sequenceItem.key
    ⟨[.parameter 0], [.parameter 0 []]⟩).isData = true := rfl
example : (KindDecl.mk key% "word" ⟨1, [.coin]⟩ (.sequence (.parameter 0 []) (.parameter 0))
    (.bounded (.parameter 0)) (.parameter 0 []) Core.sequenceItem.key
    ⟨[.parameter 0], [.parameter 0 []]⟩).isData = true := rfl
example : (KindDecl.mk key% "word" ⟨1, [.any]⟩ (.sequence (.parameter 0 []) (.parameter 0))
    (.bounded (.parameter 0)) (.parameter 0 []) Core.sequenceItem.key
    ⟨[.parameter 0], [.parameter 0 []]⟩).isData = false := rfl
example : (KindDecl.mk key% "nest" ⟨0, []⟩ (.handle key% "word" [.literal 2] []) .bool
    .bool Core.sequenceItem.key ⟨[], []⟩).isData = false := rfl
example : (KindDecl.mk key% "nest" ⟨0, []⟩ .bool .bool
    (.handle key% "word" [.literal 2] []) Core.sequenceItem.key ⟨[], []⟩).isData = false := rfl

-- A family of coin types is bound to a coin type: a primitive type is one where the
-- vocabulary of the use declares it so, whatever the header's own vocabulary says of the key.
example : (Header.mk withCodeword [⟨0, .coin⟩] [] [] []).fits withCodeword 0
    [.tuple [.bool, field]] [] [] [] = true := by decide
example : (Header.mk withCodeword [⟨0, .coin⟩] [] [] []).fits withCodeword 0 [.bytes] [] [] [] =
    false := by decide
example : (Header.mk withCodeword [⟨0, .coin⟩] [] [] []).fits
    { withCodeword with types := [⟨key% "field", false⟩] } 0 [.tuple [.bool, field]] [] [] [] =
    false := by decide
example : (Header.mk { withCodeword with types := [⟨key% "field", false⟩] } [⟨0, .coin⟩] [] []
    []).fits withCodeword 0 [.tuple [.bool, field]] [] [] [] = true := by decide
example : (Header.mk withCodeword [⟨0, .coin⟩] [] [] []).fits withCodeword 0
    [.primitive key% "group"] [] [] [] = false := by decide

-- What a caller sees: two naturals, `m` and then `n`, the first oracle's type at them, and
-- keys alone in the interface.
example : checkUnderBatch.signature =
    ⟨2, [.tuple [.sequence (codewordAt (.parameter 1)) (.parameter 0), field],
      .bounded (.parameter 1)], .bool, [queryCodeword]⟩ := rfl

-- The filler at another natural than the instance's: the batch would have another length.
example : (Resolved.mk check 1 [batchOracle] [[queryCodeword]]
    [(.mk batchQuery 0 [] [] [] [], [.literal 2])] []).checked withCodeword = false := by
  decide +kernel

-- More leading naturals than the filler has, and a leading natural that is no natural of
-- the instance.
example : (Resolved.mk check 1 [batchOracle] [[queryCodeword]]
    [(.mk batchQuery 0 [] [] [] [], [.parameter 0, .parameter 0, .parameter 0])] []).checked
      withCodeword = false := by decide +kernel
example : (Resolved.mk check 1 [batchOracle] [[queryCodeword]]
    [(.mk batchQuery 0 [] [] [] [], [.parameter 1])] []).checked withCodeword = false := by
  decide +kernel

-- A family that mentions a natural which the instance does not have.
example : (Resolved.mk check 0 [batchOracle] [[queryCodeword]]
    [(.mk batchQuery 0 [] [] [] [], [])] []).checked withCodeword = false := by decide +kernel

-- The parameter bound to what is no query, and not bound: the filler asks a codeword, which
-- the slot then does not list.
example : [[[Core.sample.key]], [[]], []].map (fun bindings =>
    (Resolved.mk check 1 [batchOracle] bindings
      [(.mk batchQuery 0 [] [] [] [], [.parameter 0])] []).checked withCodeword) =
    [false, false, false] := by decide +kernel

/-- A query of a first oracle that is one codeword: with the interface and the body given. -/
def ofOne (interface : List OperationKey) (body : Body) : Def where
  vocabulary := withCodeword
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [codewordAt (.parameter 0), .bounded (.parameter 0)], field, interface⟩
  body := body

/-- It asks the codeword at the index. -/
def asks : Body := .mk [.op field queryCodeword ⟨[.parameter 0], [field]⟩ [1, 0]] 0

/-- It asks nothing. -/
def constant : Body := .mk [.compute field (.function key% "field.zero" ⟨[], []⟩ [])] 0

-- The same check under one codeword, with no natural of its own: the item is not changed.
example : (Resolved.mk check 0 [codewordAt (.index 0)] [[queryCodeword]]
    [(.mk (ofOne [queryCodeword] asks) 0 [] [] [] [], [])] []).checked withCodeword = true := by
  decide +kernel

-- A filler may leave unbound less than its slot lists, and no more. One that asks nothing
-- fills the slot whatever the parameter is bound to.
example : [[queryCodeword], []].map (fun bound =>
    (Resolved.mk check 0 [codewordAt (.index 0)] [bound]
      [(.mk (ofOne [] constant) 0 [] [] [] [], [])] []).checked withCodeword) = [true, true] := by
  decide +kernel
example : (Resolved.mk check 0 [codewordAt (.index 0)] [[queryCodeword]]
    [(.mk (ofOne [queryCodeword, Core.sample.key] asks) 0 [] [] [] [], [])] []).checked
      withCodeword = false := by decide +kernel

/-! ## Two levels -/

/-- A caller written once: one natural, the length; a family, what its check reads; a
parameter of its own for what its check asks; a slot, the check. -/
def caller : Def where
  vocabulary := fieldOnly
  families := [⟨1, .any⟩]
  interfaces := [.queries]
  slots := [⟨1, [.parameter 0 [.parameter 0], .bounded (.parameter 0)], .bool, firstOracle⟩]
  packages := []
  signature := ⟨1, [.parameter 0 [.parameter 0], .bounded (.parameter 0)], .bool, firstOracle⟩
  body := .mk [.call .bool 0 [.parameter 0] [1, 0]] 0

/-- What the check reads under `j` pairs of codewords. -/
def pairsOracle : Ty :=
  .tuple [.sequence (codewordAt (.index 2)) ((Size.literal 2).mul (.parameter 0)), field]

/-- The caller under `j` pairs of codewords: one natural of its own, `j`, and the check's
instance at twice `j`. Both levels have leading naturals, and each binds its own parameter
to keys: no instance is open in its interface. -/
def callerUnderPairs : Resolved :=
  .mk caller 1 [pairsOracle] [[queryCodeword]]
    [(checkUnderBatch, [(Size.literal 2).mul (.parameter 0)])] []

example : callerUnderPairs.checked withCodeword = true := by decide +kernel

-- The check's instance at `j` and not at twice `j`: refused.
example : (Resolved.mk caller 1 [pairsOracle] [[queryCodeword]]
    [(checkUnderBatch, [.parameter 0])] []).checked withCodeword = false := by decide +kernel

/-- The check with its own filler at a literal and not at the check's natural. Its signature does
not show it. -/
def misfilled : Resolved :=
  .mk check 1 [batchOracle] [[queryCodeword]] [(.mk batchQuery 0 [] [] [] [], [.literal 2])] []

-- What the caller binds fits with it, and the whole tree is not checked code.
example : (caller.toHeader.fits withCodeword 1 [pairsOracle] [[queryCodeword]]
      [(misfilled, [(Size.literal 2).mul (.parameter 0)])] [],
    (Resolved.mk caller 1 [pairsOracle] [[queryCodeword]]
      [(misfilled, [(Size.literal 2).mul (.parameter 0)])] []).checked withCodeword) =
    (true, false) := by decide +kernel

/-! ## A description written once

The test as a description: the claim is the first oracle, the verifier draws an index, and
the check is told. Its decision leaves unbound what the check does, which is the parameter;
the verifier's program, which calls no check, leaves unbound the coin alone. -/

def unit : Ty := .tuple []

/-- The length: one more than the description's natural, so that an index below it is of a
coin type by its form. -/
def length : Size := (Size.parameter 0).add (.literal 1)

/-- At the start the values in scope are the claim and the two empty witnesses. -/
def steps : Protocol := .mk [
  .coin 1 (.bounded length),
  .tell 0 [length] [3, 0],
  .shared (.compute unit (.tuple []))] [0, 0, 0]

def test : Description where
  vocabulary := fieldOnly
  families := [⟨1, .any⟩]
  interfaces := [.queries]
  slots := [check.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 1
    roles := [⟨false, unit, unit, ⟨[], []⟩, [], []⟩,
      ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩]
    claim := .parameter 0 [length]
    output := unit
    transcript := .tuple [.bounded length]
    decisionInterface := firstOracle }
  body := steps

example : (project test [1]).toOption.map (·.signature.interface) =
    some ⟨[Core.coin.key], []⟩ := by decide +kernel

example : (decision test).toOption.map (fun code => (code.interfaces, code.signature.interface)) =
    some ([.queries], firstOracle) := by decide +kernel

-- The decision under the batch: its parameter is bound as its check's is, and its slot is
-- filled by the check's instance at the decision's own natural. What is left unbound is the
-- query of a codeword.
example : (decision test).toOption.map (fun code =>
    let under : Resolved :=
      .mk code 1 [batchOracle] [[queryCodeword]] [(checkUnderBatch, [.parameter 0])] []
    (under.checked withCodeword, under.signature.interface)) =
    some (true, ⟨[queryCodeword], []⟩) := by decide +kernel

-- Bound to nothing, the decision's slot does not list what the check's instance asks.
example : (decision test).toOption.map (fun code =>
    (Resolved.mk code 1 [batchOracle] [[]] [(checkUnderBatch, [.parameter 0])] []).checked
      withCodeword) = some false := by decide +kernel

end

end QuodTests.Datum.Instance
