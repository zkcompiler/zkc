module

public import Quod.Description.Scheme

/-!
# The data of the text `uneven_blocks`

`just data` writes this module from `uneven_blocks.quod`, the text beside it, and nothing here is
written by hand. A test says that the text gives these values.
-/

namespace QuodSchemesTests.Support.UnevenBlocks

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `uneven_blocks.quod`. -/
def fileDigest : Nat := 0xe79486dee064c666e51ec97c956669e2441d8f33bcdc44281e55e8cf949d61c7

/-- What the units in use declare. -/
def uneven_blocks.vocabulary : Vocabulary where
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

/-- The definition `compare<bits>(claim, first, again, known, three, said, last, repeated)`. -/
def compare.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.primitive key% "field", .bool, .bool, .primitive key% "field",
    .tuple [.bounded (.two (.parameter 0)), .primitive key% "field", .bool],
    .tuple [.bounded (.two (.parameter 0)), .primitive key% "field", .bool],
    .bounded (.literal 200), .bounded (.literal 200)], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute .bool (.function key% "data.eq" ⟨[], [.bool]⟩ [5, 6]),
    .compute .bool (.function key% "data.eq" ⟨[], [.bounded (.literal 200)]⟩ [1, 2]),
    .compute .bool (.function key% "bool.and" ⟨[], []⟩ [1, 0]),
    .compute (.bounded (.two (.parameter 0))) (.project 5 0),
    .compute (.bounded (.two (.parameter 0))) (.project 7 0),
    .compute .bool (.function key% "data.eq" ⟨[], [.bounded (.two (.parameter 0))]⟩ [1, 0]),
    .compute (.primitive key% "field") (.project 8 1),
    .compute (.primitive key% "field") (.project 10 1),
    .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [12, 0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [2, 0]),
    .compute .bool (.project 12 2),
    .compute .bool (.project 14 2),
    .compute .bool (.function key% "data.eq" ⟨[], [.bool]⟩ [1, 0]),
    .compute .bool (.function key% "bool.and" ⟨[], []⟩ [3, 0]),
    .compute .bool (.function key% "bool.and" ⟨[], []⟩ [8, 0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [19, 22]),
    .compute .bool (.function key% "bool.and" ⟨[], []⟩ [13, 1]),
    .compute .bool (.function key% "bool.and" ⟨[], []⟩ [1, 0])] 0

/-- `compare` with everything that it calls. -/
def compare.linked : Resolved := .mk compare.code 0 [] [] [] []

/-- The protocol `Uneven<bits>(claim, known)` of the roles `P`, `V`. -/
def Uneven.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [compare.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .primitive key% "field", .tuple [], ⟨[], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .primitive key% "field",
    output := .tuple [],
    transcript := .tuple [.bool, .bool, .primitive key% "field", .bounded (.two (.parameter 0)),
      .primitive key% "field", .bool,
      .tuple [.bounded (.two (.parameter 0)), .primitive key% "field", .bool],
      .bounded (.literal 200), .bounded (.literal 200)],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .coin 1 .bool,
    .send 0 .bool 0,
    .send 0 (.primitive key% "field") 3,
    .coin 1 (.bounded (.two (.parameter 0))),
    .coin 1 (.primitive key% "field"),
    .coin 1 .bool,
    .own 0 (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [7, 1])),
    .own 0 (.compute (.tuple [.bounded (.two (.parameter 0)), .primitive key% "field", .bool])
      (.tuple [3, 0, 1])),
    .send 0 (.tuple [.bounded (.two (.parameter 0)), .primitive key% "field", .bool]) 0,
    .coin 1 (.bounded (.literal 200)),
    .send 0 (.bounded (.literal 200)) 0,
    .shared (.compute (.tuple [.bounded (.two (.parameter 0)), .primitive key% "field", .bool])
      (.tuple [7, 6, 5])),
    .tell 0 [.parameter 0] [14, 11, 10, 9, 0, 3, 2, 1],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Uneven` with everything that it calls. -/
def Uneven.linked : ResolvedDescription :=
  .mk Uneven.description 0 [] [] [(compare.linked, [])] [] []

/-- The relation `Same` of `Uneven`. -/
def Same.code : Def where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.primitive key% "field", .primitive key% "field"], .bool, ⟨[], []⟩⟩
  body := .mk [.compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [1, 0])] 0

/-- `Same` with everything that it calls. -/
def Same.linked : Resolved := .mk Same.code 0 [] [] [] []

/-- The stages of the scheme `Line<bits>`, the last of `Uneven`. -/
def Line.stages : List ResolvedDescription := [Uneven.linked]

/-- The relation of the scheme `Line<bits>`, `Same`. -/
def Line.relation : Resolved := Same.linked

/-- What is chosen of the deployment of the scheme `Line<bits>`. -/
def Line.choices : DeploymentChoices where
  format := 0
  carrier := .line [0, 255, 99, 111, 105, 110, 115, 32, 105, 110, 32, 98, 108, 111, 99, 107, 115,
    32, 111, 102, 32, 111, 110, 101, 44, 32, 116, 104, 114, 101, 101, 32, 97, 110, 100, 32, 111,
    110, 101, 44, 32, 97, 110, 100, 32, 97, 110, 32, 105, 110, 100, 101, 120, 32, 111, 102, 32, 116,
    104, 101, 32, 116, 104, 114, 101, 101, 32, 104, 97, 115, 32, 109, 111, 114, 101, 32, 116, 104,
    97, 110, 32, 53, 49, 50, 32, 98, 105, 116, 115]
    ⟨key% "heard", ⟨key% "transport", 1⟩, [129], [.named key% "sha2-256.mgf1"]⟩
  commitments := []
  uses := [⟨key% "arithmetic", ⟨key% "arithmetic", 1⟩, [97, 15], []⟩]

/-- The goals of the scheme `Line<bits>`. -/
def Line.goals : List (Goal Resolved) := []

/-- The scheme `Line<bits>`. -/
def Line.scheme : Scheme where
  stages := Line.stages
  relation := Line.relation
  choices := Line.choices
  numbers := []
  goals := Line.goals

end

end QuodSchemesTests.Support.UnevenBlocks
