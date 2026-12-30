module

public import Quod.Description.Scheme

/-!
# The data of the text `random_multiple`

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand. A test says that the text gives these values.
-/

namespace QuodSchemesTests.Support.RandomMultiple

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `random_multiple.quod`. -/
def fileDigest : Nat := 0x69d475dff3bc87a9343f51916766f868abc45eb8063d10667083c3788a4c0292

/-- What the units in use declare. -/
def random_multiple.vocabulary : Vocabulary where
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

/-- The definition `is_zero(value)`. -/
def is_zero.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.primitive key% "field"], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 0)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [2, 0])] 0

/-- `is_zero` with everything that it calls. -/
def is_zero.linked : Resolved := .mk is_zero.code 0 [] [] [] []

/-- The protocol `Multiple(value)` of the roles `P`, `V`. -/
def Multiple.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [⟨0, [.primitive key% "field", .primitive key% "field"], .bool, ⟨[], []⟩⟩]
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .primitive key% "field",
    output := .primitive key% "field",
    transcript := .tuple [.primitive key% "field", .primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .send 0 (.primitive key% "field") 2,
    .tell 0 [] [3, 0],
    .coin 1 (.primitive key% "field"),
    .shared (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [1, 0])),
    .shared (.compute (.tuple []) (.tuple []))] [1, 0, 0]

/-- `Multiple` with everything that it calls. -/
def Multiple.linked : ResolvedDescription := .mk Multiple.description 0 [] [] [(.mk {
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] },
  families := [],
  interfaces := [],
  slots := [],
  packages := [],
  signature := ⟨0, [.primitive key% "field", .primitive key% "field"], .bool, ⟨[], []⟩⟩,
  body := .mk [.compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [0, 1])] 0 }
  0 [] [] [] [], [])] [] []

/-- The protocol `Multiples<n>(value)` of the roles `P`, `V`. -/
def Multiples.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [is_zero.code.signature]
  packages := []
  protocols := [Multiple.description.signature]
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .primitive key% "field",
    output := .tuple [],
    transcript := .tuple [.sequence
      (.tuple [.tuple [.primitive key% "field", .primitive key% "field"]]) (.parameter 0)],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .loop (.parameter 0) [⟨.everyone, .primitive key% "field", 2⟩] [] (.mk [
      .invoke 0 [] [0, 1] 0 [2, 1] (.primitive key% "field") [.tuple [], .tuple []]
        (.tuple [.primitive key% "field", .primitive key% "field"])] [2]),
    .tell 0 [] [1],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Multiples` with everything that it calls. -/
def Multiples.linked : ResolvedDescription :=
  .mk Multiples.description 0 [] [] [(is_zero.linked, [])] [] [(Multiple.linked, [])]

/-- The relation `Zero` of `Multiples`. -/
def Zero.code : Def where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [is_zero.code.signature]
  packages := []
  signature := ⟨1, [.primitive key% "field", .tuple []], .bool, ⟨[], []⟩⟩
  body := .mk [.call .bool 0 [] [1]] 0

/-- `Zero` with everything that it calls. -/
def Zero.linked : Resolved := .mk Zero.code 0 [] [] [(is_zero.linked, [])] []

/-- The stages of the scheme `Line<n>`, the last of `Multiples`. -/
def Line.stages : List ResolvedDescription := [Multiples.linked]

/-- The relation of the scheme `Line<n>`, `Zero`. -/
def Line.relation : Resolved := Zero.linked

/-- What is chosen of the deployment of the scheme `Line<n>`. -/
def Line.choices : DeploymentChoices where
  format := 0
  carrier := .line [3] ⟨key% "line", ⟨key% "transport", 1⟩, [64], [.named key% "sha2-256.mgf1"]⟩
  commitments := []
  uses := [⟨key% "arithmetic", ⟨key% "arithmetic", 1⟩,
    [57896044618658097711785492504343953926634992332820282019728792003956564819949, 32], []⟩]

/-- The goals of the scheme `Line<n>`. -/
def Line.goals : List (Goal Resolved) := [
  {
    property := key% "soundness",
    construction := .none,
    reductions := [],
    error := .mul (.add (.count key% "line.queries") (.ratio (.parameter 0) (.literal 1))) (.mul
      (.ratio (.add (.pow (.literal 2) (.literal 256)) (.literal 1))
        (.pow (.literal 2) (.literal 256))) (.ratio (.literal 1) (.literal
          57896044618658097711785492504343953926634992332820282019728792003956564819949))) },
  {
    property := key% "completeness",
    construction := .none,
    reductions := [],
    error := .ratio (.literal 0) (.literal 1) }]

/-- The scheme `Line<n>`. -/
def Line.scheme : Scheme where
  stages := Line.stages
  relation := Line.relation
  choices := Line.choices
  numbers := []
  goals := Line.goals

end

end QuodSchemesTests.Support.RandomMultiple
