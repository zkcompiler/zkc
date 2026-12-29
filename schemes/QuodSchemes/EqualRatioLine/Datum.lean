module

public import Quod.Description.Scheme

/-!
# The data of the text `equal_ratio_line`

`just data` writes this module from `equal_ratio_line.quod`, the text beside it, and nothing here is
written by hand. A test says that the text gives these values.
-/

namespace QuodSchemes.EqualRatioLine

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `equal_ratio_line.quod`. -/
def fileDigest : Nat := 0x44a2be5fa3c60456bc22c8abc1d1374c791a168f1b1ca02e65f330dc343967d2

/-- What the units in use declare. -/
def equal_ratio_line.vocabulary : Vocabulary where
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

/-- The definition `check(claim, commitment, c, z)`. -/
def check.code : Def where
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
  slots := []
  packages := []
  signature := ⟨0, [.tuple [.primitive key% "field", .primitive key% "field",
    .primitive key% "field", .primitive key% "field"],
    .tuple [.primitive key% "field", .primitive key% "field"], .primitive key% "field",
    .primitive key% "field"], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "field") (.project 2 0),
    .compute (.primitive key% "field") (.project 3 1),
    .compute (.primitive key% "field") (.project 5 0),
    .compute (.primitive key% "field") (.project 6 1),
    .compute (.primitive key% "field") (.project 7 2),
    .compute (.primitive key% "field") (.project 8 3),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [6, 3]),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [8, 2]),
    .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [7, 0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [2, 0]),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [10, 6]),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [12, 5]),
    .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [10, 0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [2, 0]),
    .compute .bool (.function key% "bool.and" ⟨[], []⟩ [4, 0])] 0

/-- `check` with everything that it calls. -/
def check.linked : Resolved := .mk check.code 0 [] [] [] []

/-- The protocol `Exchange(claim, x)` of the roles `P`, `V`. -/
def Exchange.description : Description where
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
  slots := [check.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .primitive key% "field", .tuple [], ⟨[.declared key% "sample"], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.primitive key% "field", .primitive key% "field", .primitive key% "field",
      .primitive key% "field"],
    output := .tuple [],
    transcript := .tuple [.tuple [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", .primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .perform 0 (.primitive key% "field") (.declared key% "sample") ⟨[], [.primitive key% "field"]⟩
      [],
    .own 0 (.compute (.primitive key% "field") (.project 3 0)),
    .own 0 (.compute (.primitive key% "field") (.project 4 1)),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [2, 1])),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [3, 1])),
    .own 0 (.compute (.tuple [.primitive key% "field", .primitive key% "field"]) (.tuple [1, 0])),
    .send 0 (.tuple [.primitive key% "field", .primitive key% "field"]) 0,
    .coin 1 (.primitive key% "field"),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 9])),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [8, 0])),
    .send 0 (.primitive key% "field") 0,
    .tell 0 [] [13, 4, 3, 0],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Exchange` with everything that it calls. -/
def Exchange.linked : ResolvedDescription :=
  .mk Exchange.description 0 [] [] [(check.linked, [])] [] []

/-- The relation `SameRatio` of `Exchange`. -/
def SameRatio.code : Def where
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
  signature := ⟨0, [.tuple [.primitive key% "field", .primitive key% "field",
    .primitive key% "field", .primitive key% "field"], .primitive key% "field"], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "field") (.project 1 0),
    .compute (.primitive key% "field") (.project 2 1),
    .compute (.primitive key% "field") (.project 3 2),
    .compute (.primitive key% "field") (.project 4 3),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [4, 3]),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [5, 3]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [3, 1]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [3, 1]),
    .compute .bool (.function key% "bool.and" ⟨[], []⟩ [1, 0])] 0

/-- `SameRatio` with everything that it calls. -/
def SameRatio.linked : Resolved := .mk SameRatio.code 0 [] [] [] []

/-- The stages of the scheme `Line`, the last of `Exchange`. -/
def Line.stages : List ResolvedDescription := [Exchange.linked]

/-- The relation of the scheme `Line`, `SameRatio`. -/
def Line.relation : Resolved := SameRatio.linked

/-- What is chosen of the deployment of the scheme `Line`. -/
def Line.choices : DeploymentChoices where
  format := 0
  carrier := .line [4] ⟨key% "line", ⟨key% "transport", 1⟩, [64], [.named key% "sha2-256.mgf1"]⟩
  commitments := []
  uses := [⟨key% "arithmetic", ⟨key% "arithmetic", 1⟩,
    [57896044618658097711785492504343953926634992332820282019728792003956564819949, 32], []⟩]

/-- The goals of the scheme `Line`. -/
def Line.goals : List (Goal Resolved) := [
  {
    property := key% "soundness",
    construction := .none,
    reductions := [],
    error := .mul (.add (.count key% "line.queries") (.ratio (.literal 1) (.literal 1))) (.mul
      (.ratio
        (.literal 115792089237316195423570985008687907853269984665640564039457584007913129639937)
        (.literal 115792089237316195423570985008687907853269984665640564039457584007913129639936))
      (.ratio (.literal 1) (.literal
        57896044618658097711785492504343953926634992332820282019728792003956564819949))) },
  {
    property := key% "completeness",
    construction := .none,
    reductions := [],
    error := .ratio (.literal 0) (.literal 1) }]

/-- The scheme `Line`. -/
def Line.scheme : Scheme where
  stages := Line.stages
  relation := Line.relation
  choices := Line.choices
  numbers := []
  goals := Line.goals

end

end QuodSchemes.EqualRatioLine
