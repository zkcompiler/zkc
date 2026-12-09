module

public import Quod.Datum.Scheme
public import Quod.Datum.Project

/-!
Examples that go through every boundary of the datum: a three-move protocol with its check;
a generic loop whose slot's type mentions a family of the definition, with a concrete
definition that fills it at a family whose items halve.
-/

namespace QuodTests.Datum.Thread

open Quod.Datum

@[expose] public section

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
  operations := [Core.coin, Core.getCoin, Core.receive, Core.reject, Core.sample, Core.send]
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
  signature := ⟨0, [⟨false⟩, ⟨true⟩], group, [field, .tuple []], .tuple [], [.tuple [], .tuple []]⟩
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
  results := [0, 0]

/-! What the three functions of `Quod.Datum.Project` must return for this description. Until
they are real, these are written by hand and nothing compares them. -/

def unit : Ty := .tuple []

/-- The public transcript: the commitment, the coin, the response. -/
def transcript : Ty := .tuple [group, field, field]

/-- The result of a role's program: the transcript and the role's own result. -/
def result : Ty := .tuple [transcript, .tuple [unit]]

/-- The prover's program, of the claim `h` and the witness `x`. -/
def proverProgram : Def where
  vocabulary := vocabulary
  families := []
  slots := []
  packages := []
  signature := ⟨0, [group, field], result, [⟨"getCoin"⟩, ⟨"sample"⟩, ⟨"send"⟩]⟩
  body := .mk [
    .op field ⟨"sample"⟩ ⟨[], [field]⟩ [],
    .compute group (.function ⟨"group.generator"⟩ noStatics []),
    .compute group (.function ⟨"group.exp"⟩ noStatics [0, 1]),
    .op unit ⟨"send"⟩ ⟨[], [group]⟩ [0],
    .op field ⟨"getCoin"⟩ ⟨[], [field]⟩ [],
    .compute field (.function ⟨"field.mul"⟩ noStatics [0, 5]),
    .compute field (.function ⟨"field.add"⟩ noStatics [5, 0]),
    .op unit ⟨"send"⟩ ⟨[], [field]⟩ [0],
    .compute transcript (.tuple [5, 3, 1]),
    .compute unit (.tuple []),
    .compute (.tuple [unit]) (.tuple [0]),
    .compute result (.tuple [2, 0])] 0

/-- The verifier's program, of the claim `h` and its empty witness. -/
def verifierProgram : Def where
  vocabulary := vocabulary
  families := []
  slots := []
  packages := []
  signature := ⟨0, [group, unit], result, [⟨"coin"⟩, ⟨"receive"⟩]⟩
  body := .mk [
    .op group ⟨"receive"⟩ ⟨[], [group]⟩ [],
    .op field ⟨"coin"⟩ ⟨[], [field]⟩ [],
    .op field ⟨"receive"⟩ ⟨[], [field]⟩ [],
    .compute transcript (.tuple [2, 1, 0]),
    .compute unit (.tuple []),
    .compute (.tuple [unit]) (.tuple [0]),
    .compute result (.tuple [2, 0])] 0

/-- The decision, of the claim `h` and the transcript: the check is called on the transcript's
parts, and a false result is a rejection. The result is the output claim. -/
def decision : Def where
  vocabulary := vocabulary
  families := []
  slots := [check.signature]
  packages := []
  signature := ⟨0, [group, transcript], unit, []⟩
  body := .mk [
    .compute group (.project 0 0),
    .compute field (.project 1 1),
    .compute field (.project 2 2),
    .call .bool 0 [] [4, 2, 1, 0],
    .branch unit .boolean 0 [
      .mk [.op unit ⟨"reject"⟩ noStatics []] 0,
      .mk [.compute unit (.tuple [])] 0]] 0

/-! ## A slot whose type mentions a family -/

/-- The state at step `i` of a run of size `n`: the family's two arguments. -/
def stateAt (size step : NatExpr) : Ty := .parameter 0 [size, step]

/-- `rounds` steps from a state. The step is a slot; its type mentions the family of states.
Naturals: the size and the number of rounds. The step's naturals: the size and the round. -/
def iterate : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := [2]
  slots := [⟨2, [stateAt (.parameter 0) (.parameter 1)],
    stateAt (.parameter 0) (.add (.parameter 1) (.literal 1)), []⟩]
  packages := []
  signature := ⟨2, [stateAt (.parameter 0) (.literal 0)], stateAt (.parameter 0) (.parameter 1), []⟩
  body := .mk [
    .loop (.tuple [stateAt (.parameter 0) (.parameter 1), .sequence (.tuple []) (.parameter 1)])
      (.parameter 1) (stateAt (.parameter 0) (.index 0)) 0 (.tuple [])
      (.mk [
        .call (stateAt (.parameter 0) (.add (.index 0) (.literal 1))) 0
          [.parameter 0, .index 0] [0],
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
    [⟨⟨"table.fold"⟩, ⟨1, []⟩, [.sequence field (.parameter 0)],
      .sequence field (.div (.parameter 0) (.literal 2)), false⟩], [], []⟩
  families := []
  slots := []
  packages := []
  signature := ⟨2, [table (.parameter 0) (.parameter 1)],
    table (.parameter 0) (.add (.parameter 1) (.literal 1)), []⟩
  body := .mk [
    .compute (.sequence field (.div (.div (.parameter 0) (.pow (.literal 2) (.parameter 1))) (.literal 2)))
      (.function ⟨"table.fold"⟩ ⟨[.div (.parameter 0) (.pow (.literal 2) (.parameter 1))], []⟩ [0]),
    .compute (table (.parameter 0) (.add (.parameter 1) (.literal 1))) (.recast 0)] 0

/-- The family that the generic loop is linked at: its arguments are the innermost public
naturals, the first outermost. -/
def tables : Ty := table (.index 1) (.index 0)

/-- The slot's type at the family is, as data, the type of the definition that fills it: the
parameters and the result. The slot's own naturals stay. -/
example :
    iterate.slots.map (fun slot =>
        (slot.parameters.map (Ty.instantiate [.parameter 0, .parameter 1] [tables]),
          Ty.instantiate [.parameter 0, .parameter 1] [tables] slot.result)) =
      [(halve.signature.parameters, halve.signature.result)] := rfl

/-- In `halve`, the primitive's declared result at the static argument of the use is the type
that the first statement binds; it is not the declared result of `halve`, which is why the
second statement recasts. -/
example :
    Ty.instantiate [.div (.parameter 0) (.pow (.literal 2) (.parameter 1))] []
        (.sequence field (.div (.parameter 0) (.literal 2))) =
      .sequence field (.div (.div (.parameter 0) (.pow (.literal 2) (.parameter 1))) (.literal 2)) :=
  rfl

/-- The linked loop: the generic definition at the family of tables, its step filled. -/
def linked (iterateDigest halveLinked : Digest) : Linked :=
  ⟨iterateDigest, [tables], [halveLinked], [], []⟩

end

end QuodTests.Datum.Thread
