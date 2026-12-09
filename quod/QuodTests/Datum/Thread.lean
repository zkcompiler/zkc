module

import Quod.Datum.Scheme
import Quod.Datum.Project

/-!
Examples that go through every boundary of the datum: a three-move protocol with its check;
a generic loop whose slot's type mentions a family of the definition, with a concrete
definition that fills it at a family whose items halve.
-/

namespace QuodTests.Datum.Thread

open Quod.Datum

def field : Ty := .primitive ⟨"field"⟩
def group : Ty := .primitive ⟨"group"⟩
def noStatics : StaticArgs := ⟨[], []⟩

def function (name : String) (parameters : List Ty) (result : Ty) : FunctionDecl :=
  ⟨⟨name⟩, ⟨0, []⟩, parameters, result, false⟩

def vocabulary : Vocabulary where
  types := [⟨⟨"field"⟩⟩, ⟨⟨"group"⟩⟩]
  functions := [function "field.add" [field, field] field, function "field.mul" [field, field] field,
    function "group.eq" [group, group] .bool, function "group.exp" [group, field] group,
    function "group.generator" [] group, function "group.mul" [group, group] group]
  operations := [Core.coin, Core.getCoin, Core.receive, Core.sample, Core.send, Core.tell]
  kinds := []

/-! ## A three-move protocol -/

/-- `g ^ z = a * h ^ c`, of the claim `h`, the commitment `a`, the coin `c` and the response
`z`. -/
def check : Def where
  vocabulary := vocabulary
  families := []
  slots := []
  packages := []
  signature := ⟨0, [group, group, field, field], .bool, []⟩
  body := .mk [
    .compute group (.function ⟨"group.generator"⟩ noStatics []),
    .compute group (.function ⟨"group.exp"⟩ noStatics [0, 1]),
    .compute group (.function ⟨"group.exp"⟩ noStatics [5, 3]),
    .compute group (.function ⟨"group.mul"⟩ noStatics [5, 0]),
    .compute .bool (.function ⟨"group.eq"⟩ noStatics [2, 0])] 0

/-- The prover (role 0) knows `x` with `h = g ^ x`; the public verifier is role 1. At the
start the values in scope are the claim `h`, the prover's witness `x` and the verifier's
empty witness. -/
def schnorr : Description where
  vocabulary := vocabulary
  families := []
  slots := [check.signature]
  packages := []
  protocols := []
  signature := ⟨0, [⟨false⟩, ⟨true⟩], group, [field, .tuple []], .tuple []⟩
  body := .mk [
    .own 0 (.op field ⟨"sample"⟩ ⟨[], [field]⟩ []),
    .own 0 (.compute group (.function ⟨"group.generator"⟩ noStatics [])),
    .own 0 (.compute group (.function ⟨"group.exp"⟩ noStatics [0, 1])),
    .send 0 [] group 0,
    .coin field,
    .own 0 (.compute field (.function ⟨"field.mul"⟩ noStatics [0, 6])),
    .own 0 (.compute field (.function ⟨"field.add"⟩ noStatics [5, 0])),
    .send 0 [] field 0,
    .tell 0 [] [10, 4, 3, 0]] 0

/-- The verifier's program is a definition. -/
def verifier : Def := project schnorr [1]

/-! ## A slot whose type mentions a family -/

/-- The state at step `i` of a run of size `n`: the family's two arguments. -/
def stateAt (size step : NatExpr) : Ty := .parameter 0 [size, step]

/-- `rounds` steps from a state, one coin a step. The step is a slot; its type mentions the
family of states. Naturals: the size and the number of rounds. -/
def iterate : Def where
  vocabulary := ⟨[⟨⟨"field"⟩⟩], [], [], []⟩
  families := [2]
  slots := [⟨2, [stateAt (.parameter 0) (.parameter 1), field],
    stateAt (.parameter 0) (.add (.parameter 1) (.literal 1)), []⟩]
  packages := []
  signature := ⟨2, [stateAt (.parameter 0) (.literal 0), .sequence field (.parameter 1)],
    stateAt (.parameter 0) (.parameter 1), []⟩
  body := .mk [
    .loop (.tuple [stateAt (.parameter 0) (.parameter 1), .sequence (.tuple []) (.parameter 1)])
      (.parameter 1) (stateAt (.parameter 0) (.index 0)) 1 (.tuple [])
      (.mk [
        .compute field (.function ⟨"sequence.get"⟩ ⟨[.parameter 1], [field]⟩ [1]),
        .call (stateAt (.parameter 0) (.add (.index 0) (.literal 1))) 0
          [.parameter 0, .index 0] [1, 0],
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [stateAt (.parameter 0) (.add (.index 0) (.literal 1)), .tuple []])
          (.tuple [1, 0])] 0),
    .compute (stateAt (.parameter 0) (.parameter 1)) (.project 0 0)] 0

/-- `n / 2 ^ i` field elements. -/
def table (size step : NatExpr) : Ty := .sequence field (.div size (.pow (.literal 2) step))

/-- A step that halves a table. The primitive gives `(n / 2 ^ i) / 2` items; the result's type
says `n / 2 ^ (i + 1)`, so the value is recast. -/
def halve : Def where
  vocabulary := ⟨[⟨⟨"field"⟩⟩],
    [⟨⟨"table.fold"⟩, ⟨1, []⟩, [.sequence field (.parameter 0), field],
      .sequence field (.div (.parameter 0) (.literal 2)), false⟩], [], []⟩
  families := []
  slots := []
  packages := []
  signature := ⟨2, [table (.parameter 0) (.parameter 1), field],
    table (.parameter 0) (.add (.parameter 1) (.literal 1)), []⟩
  body := .mk [
    .compute (.sequence field (.div (.div (.parameter 0) (.pow (.literal 2) (.parameter 1))) (.literal 2)))
      (.function ⟨"table.fold"⟩ ⟨[.div (.parameter 0) (.pow (.literal 2) (.parameter 1))], []⟩ [1, 0]),
    .compute (table (.parameter 0) (.add (.parameter 1) (.literal 1))) (.recast 0)] 0

/-- The family that the generic loop is linked at: its arguments are the innermost public
naturals, the first outermost. -/
def tables : Ty := table (.index 1) (.index 0)

-- Owed with `Ty.instantiate`: the slot's type at that family equals, as data, the type of the
-- definition that fills it.

/-- The linked loop: the generic definition at the family of tables, its step filled. -/
def linked (iterateDigest halveLinked : Digest) : Linked :=
  ⟨iterateDigest, [tables], [halveLinked], [], []⟩

end QuodTests.Datum.Thread
