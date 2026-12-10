module

public import Quod.Datum.Link
public import QuodTests.Datum.Thread

/-!
An item written once under a caller whose types mention a natural that the item does not
have. The check of a proximity test asks its first oracle at an index, by a slot; it has one
natural, the length. Under a caller that batches `m` codewords, the first oracle is the
codewords and a coin, and a query of it is the caller's code. The check's instance has `m`
of its own.

Linking reads headers and signatures, so the bodies here are the smallest of their type.
-/

namespace QuodTests.Datum.Instance

open Quod.Datum QuodTests.Datum.Thread

@[expose] public section

def codewordAt (length : NatExpr) : Ty := .handle key% "codeword" [length] [field]

def queryCodeword : OperationKey := .ofKind key% "codeword" .query

def withCodeword : Vocabulary :=
  ⟨[⟨key% "field", true⟩], [function key% "field.zero" [] field], [], [codeword]⟩

/-- The check, written once: one natural, the length; one family, its first oracle at a
length; one slot, a query of the first oracle at an index. -/
def check : Def where
  vocabulary := withCodeword
  families := [⟨1, false⟩]
  slots := [⟨1, [.parameter 0 [.parameter 0], .bounded (.parameter 0)], field, [queryCodeword]⟩]
  packages := []
  signature := ⟨1, [.parameter 0 [.parameter 0], .bounded (.parameter 0)], .bool, [queryCodeword]⟩
  body := .mk [.call field 0 [.parameter 0] [1, 0], .compute .bool (.boolean true)] 0

/-- The first oracle of a batch of `m` codewords of length `n`: the codewords and the coin.
`m` is the instance's natural. `n` is the family's argument: the innermost public natural
outside the sequence, and the second inside it. -/
def batchOracle : Ty := .tuple [.sequence (codewordAt (.index 1)) (.parameter 0), field]

/-- The batch's query code, with two naturals, `m` and `n`. -/
def batchQuery : Def where
  vocabulary := withCodeword
  families := []
  slots := []
  packages := []
  signature :=
    ⟨2, [.tuple [.sequence (codewordAt (.parameter 1)) (.parameter 0), field],
      .bounded (.parameter 1)], field, [queryCodeword]⟩
  body := .mk [.compute field (.project 1 1)] 0

/-- The check under the batch: one natural of its own, `m`, and its slot filled by the
batch's query at `m`. -/
def checkUnderBatch : Resolved :=
  .mk check 1 [batchOracle] [(.mk batchQuery 0 [] [] [], [.parameter 0])] []

example : checkUnderBatch.fits = true := by decide

-- What a caller sees: two naturals, `m` and then `n`, and the first oracle's type at them.
example : checkUnderBatch.signature =
    ⟨2, [.tuple [.sequence (codewordAt (.parameter 1)) (.parameter 0), field],
      .bounded (.parameter 1)], .bool, [queryCodeword]⟩ := rfl

-- The filler at another natural than the instance's: the batch would have another length.
example : (Resolved.mk check 1 [batchOracle] [(.mk batchQuery 0 [] [] [], [.literal 2])] []).fits
    = false := by decide

-- More leading naturals than the filler has, and a leading natural that is no natural of
-- the instance.
example : (Resolved.mk check 1 [batchOracle]
    [(.mk batchQuery 0 [] [] [], [.parameter 0, .parameter 0, .parameter 0])] []).fits = false := by
  decide
example : (Resolved.mk check 1 [batchOracle] [(.mk batchQuery 0 [] [] [], [.parameter 1])] []).fits
    = false := by decide

-- A family that mentions a natural which the instance does not have. This is the batch's
-- first oracle as a closed family, which is all that a linked item could hold before.
example : (Resolved.mk check 0 [batchOracle] [(.mk batchQuery 0 [] [] [], [])] []).fits = false := by
  decide

/-- A query of a first oracle that is one codeword: with the interface and the body given. -/
def ofOne (interface : List OperationKey) (body : Body) : Def where
  vocabulary := withCodeword
  families := []
  slots := []
  packages := []
  signature := ⟨1, [codewordAt (.parameter 0), .bounded (.parameter 0)], field, interface⟩
  body := body

/-- It asks the codeword at the index. -/
def asks : Body := .mk [.op field queryCodeword ⟨[.parameter 0], [field]⟩ [1, 0]] 0

/-- It asks nothing. -/
def constant : Body := .mk [.compute field (.function key% "field.zero" ⟨[], []⟩ [])] 0

-- The same check under one codeword, with no natural of its own: the item is not changed.
example : (Resolved.mk check 0 [codewordAt (.index 0)]
    [(.mk (ofOne [queryCodeword] asks) 0 [] [] [], [])] []).fits = true := by decide

-- A filler may leave unbound less than its slot lists, and no more.
example : (Resolved.mk check 0 [codewordAt (.index 0)]
    [(.mk (ofOne [] constant) 0 [] [] [], [])] []).fits = true := by decide
example : (Resolved.mk check 0 [codewordAt (.index 0)]
    [(.mk (ofOne [queryCodeword, Core.sample.key] asks) 0 [] [] [], [])] []).fits = false := by
  decide

/-! ## Two levels -/

/-- A caller written once: one natural, the length; a family, what its check reads; a slot,
the check. -/
def caller : Def where
  vocabulary := withCodeword
  families := [⟨1, false⟩]
  slots := [⟨1, [.parameter 0 [.parameter 0], .bounded (.parameter 0)], .bool, [queryCodeword]⟩]
  packages := []
  signature := ⟨1, [.parameter 0 [.parameter 0], .bounded (.parameter 0)], .bool, [queryCodeword]⟩
  body := .mk [.call .bool 0 [.parameter 0] [1, 0]] 0

/-- The caller under `j` pairs of codewords: one natural of its own, `j`, and the check's
instance at twice `j`. Both levels have leading naturals. -/
def callerUnderPairs : Resolved :=
  .mk caller 1 [.tuple [.sequence (codewordAt (.index 1)) (.mul (.literal 2) (.parameter 0)), field]]
    [(checkUnderBatch, [.mul (.literal 2) (.parameter 0)])] []

example : callerUnderPairs.fits = true := by decide

-- The check's instance at `j` and not at twice `j`: refused.
example : (Resolved.mk caller 1
    [.tuple [.sequence (codewordAt (.index 1)) (.mul (.literal 2) (.parameter 0)), field]]
    [(checkUnderBatch, [.parameter 0])] []).fits = false := by decide

end

end QuodTests.Datum.Instance
