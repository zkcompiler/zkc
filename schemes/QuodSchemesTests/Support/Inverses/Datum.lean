module

public import Quod.Description.Scheme

/-!
# The data of the text `inverses`

`just data` writes this module from `inverses.quod`, the text beside it, and nothing here is written
by hand. A test says that the text gives these values.
-/

namespace QuodSchemesTests.Support.Inverses

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `inverses.quod`. -/
def fileDigest : Nat := 0x443cf342b531b9c4cf287d4bdb3663952064e400871fc5fe47be41d60be748f0

/-- What the units in use declare. -/
def inverses.vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [
    ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
    ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "field.inv", ⟨0, []⟩, [.primitive key% "field"], .primitive key% "field", false, false⟩,
    ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "field.sub", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩]
  operations := []
  kinds := []

/-- The definition `taken(values, factors, element)`. -/
def taken.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.tuple [.primitive key% "field", .primitive key% "field"],
    .tuple [.primitive key% "field", .primitive key% "field"], .primitive key% "field"], .bool,
    ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "field") (.project 2 0),
    .compute (.primitive key% "field") (.project 2 0),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [1, 0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [0, 3]),
    .compute (.primitive key% "field") (.project 6 1),
    .compute (.primitive key% "field") (.project 6 1),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [1, 0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [0, 7]),
    .compute .bool (.function key% "bool.and" ⟨[], []⟩ [4, 0])] 0

/-- `taken` with everything that it calls. -/
def taken.linked : Resolved := .mk taken.code 0 [] [] [] []

/-- The protocol `Divides(values, inverses)` of the roles `P`, `V`. -/
def Divides.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [taken.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .tuple [.primitive key% "field", .primitive key% "field"], .tuple [],
        ⟨[.declared key% "sample"], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.primitive key% "field", .primitive key% "field"],
    output := .tuple [],
    transcript := .tuple [.primitive key% "field", .primitive key% "field",
      .tuple [.primitive key% "field", .primitive key% "field"]],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .perform 0 (.primitive key% "field") (.declared key% "sample") ⟨[], [.primitive key% "field"]⟩
      [],
    .send 0 (.primitive key% "field") 0,
    .coin 1 (.primitive key% "field"),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [2, 0])),
    .own 0 (.compute (.primitive key% "field") (.project 5 0)),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 1])),
    .own 0 (.compute (.primitive key% "field") (.project 7 1)),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 3])),
    .own 0 (.compute (.tuple [.primitive key% "field", .primitive key% "field"]) (.tuple [2, 0])),
    .send 0 (.tuple [.primitive key% "field", .primitive key% "field"]) 0,
    .shared (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [8, 7])),
    .tell 0 [] [13, 1, 0],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Divides` with everything that it calls. -/
def Divides.linked : ResolvedDescription :=
  .mk Divides.description 0 [] [] [(taken.linked, [])] [] []

/-- The relation `Inverse` of `Divides`. -/
def Inverse.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [taken.code.signature]
  packages := []
  signature := ⟨0, [.tuple [.primitive key% "field", .primitive key% "field"],
    .tuple [.primitive key% "field", .primitive key% "field"]], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 1)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .call .bool 0 [] [3, 2, 0]] 0

/-- `Inverse` with everything that it calls. -/
def Inverse.linked : Resolved := .mk Inverse.code 0 [] [] [(taken.linked, [])] []

/-- The stages of the scheme `Nonzero`, the last of `Divides`. -/
def Nonzero.stages : List ResolvedDescription := [Divides.linked]

/-- The relation of the scheme `Nonzero`, `Inverse`. -/
def Nonzero.relation : Resolved := Inverse.linked

/-- What is chosen of the deployment of the scheme `Nonzero`. -/
def Nonzero.choices : DeploymentChoices where
  format := 0
  carrier := .line [5] ⟨key% "line", ⟨key% "transport", 1⟩, [64], [.named key% "sha2-256.mgf1"]⟩
  commitments := []
  uses := [⟨key% "arithmetic", ⟨key% "arithmetic", 1⟩,
    [57896044618658097711785492504343953926634992332820282019728792003956564819949, 32], []⟩]

/-- The goals of the scheme `Nonzero`. -/
def Nonzero.goals : List (Goal Resolved) := [
  {
    property := key% "soundness",
    construction := .none,
    reductions := [],
    error := .mul (.add (.count key% "line.queries") (.ratio (.literal 1) (.literal 1))) (.mul
      (.ratio (.add (.pow (.literal 2) (.literal 256)) (.literal 1))
        (.pow (.literal 2) (.literal 256))) (.ratio (.literal 1) (.literal
          57896044618658097711785492504343953926634992332820282019728792003956564819949))) },
  {
    property := key% "completeness",
    construction := .none,
    reductions := [],
    error := .ratio (.literal 0) (.literal 1) }]

/-- The scheme `Nonzero`. -/
def Nonzero.scheme : Scheme where
  stages := Nonzero.stages
  relation := Nonzero.relation
  choices := Nonzero.choices
  numbers := []
  goals := Nonzero.goals

end

end QuodSchemesTests.Support.Inverses
