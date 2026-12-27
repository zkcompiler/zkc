module

public import Quod.Description.Scheme

/-!
# The data of the text `row`

`just data` writes this module from `row.quod`, the text beside it, and nothing here is written by
hand. A test says that the text gives these values.
-/

namespace QuodTests.Cli.Row

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `row.quod`. -/
def fileDigest : Nat := 0x5163318aee5c87d49a44f96450b1d1cfdf7bb62382881735ab17e410db88d8f6

/-- The kind of oracle message `row`, which `sequence::item` reads. -/
def row.kind : KindDecl := ⟨key% "row", ⟨1, []⟩,
  .sequence (.primitive key% "field") (.two (.parameter 0)), .bounded (.two (.parameter 0)),
  .primitive key% "field", key% "sequence.item", ⟨[.two (.parameter 0)], [.primitive key% "field"]⟩⟩

/-- What the units in use declare, and the kinds of the text. -/
def row.vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [
    ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩]
  operations := []
  kinds := [
    ⟨key% "row", ⟨1, []⟩, .sequence (.primitive key% "field") (.two (.parameter 0)),
      .bounded (.two (.parameter 0)), .primitive key% "field", key% "sequence.item",
      ⟨[.two (.parameter 0)], [.primitive key% "field"]⟩⟩]

/-- The definition `same<k>(sent, at, value)`. -/
def same.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [],
    operations := [],
    kinds := [
      ⟨key% "row", ⟨1, []⟩, .sequence (.primitive key% "field") (.two (.parameter 0)),
        .bounded (.two (.parameter 0)), .primitive key% "field", key% "sequence.item",
        ⟨[.two (.parameter 0)], [.primitive key% "field"]⟩⟩] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1,
    [.handle key% "row" [.parameter 0] [], .bounded (.two (.parameter 0)), .primitive key% "field"],
    .bool, ⟨[.ofKind key% "row" .query], []⟩⟩
  body := .mk [
    .op (.primitive key% "field") (.ofKind key% "row" .query) ⟨[.parameter 0], []⟩ [2, 1],
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [0, 1])] 0

/-- `same` with everything that it calls. -/
def same.linked : Resolved := .mk same.code 0 [] [] [] []

/-- The protocol `Read(value, x)` of the roles `P`, `V`. -/
def Read.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [],
    operations := [],
    kinds := [
      ⟨key% "row", ⟨1, []⟩, .sequence (.primitive key% "field") (.two (.parameter 0)),
        .bounded (.two (.parameter 0)), .primitive key% "field", key% "sequence.item",
        ⟨[.two (.parameter 0)], [.primitive key% "field"]⟩⟩] }
  families := []
  interfaces := []
  slots := [same.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .sequence (.primitive key% "field") (.literal 4), .tuple [], ⟨[], []⟩,
        [.fixed (.ofKind key% "row" .send)], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .primitive key% "field",
    output := .tuple [],
    transcript := .tuple [.handle key% "row" [.literal 2] [], .bounded (.literal 4)],
    decisionInterface := ⟨[.ofKind key% "row" .query], []⟩ }
  body := .mk [
    .sendOracle 0 key% "row" ⟨[.literal 2], []⟩ 1,
    .coin 1 (.bounded (.literal 4)),
    .tell 0 [.literal 2] [1, 0, 4],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Read` with everything that it calls. -/
def Read.linked : ResolvedDescription := .mk Read.description 0 [] [] [(same.linked, [])] [] []

/-- The relation `All` of `Read`. -/
def All.code : Def where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.primitive key% "field", .sequence (.primitive key% "field") (.literal 4)],
    .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute (.sequence (.primitive key% "field") (.literal 4)) (.sequence [1, 1, 1, 1]),
    .compute .bool
      (.function key% "data.eq" ⟨[], [.sequence (.primitive key% "field") (.literal 4)]⟩ [1, 0])] 0

/-- `All` with everything that it calls. -/
def All.linked : Resolved := .mk All.code 0 [] [] [] []

/-- The stages of the scheme `Four`, the last of `Read`. -/
def Four.stages : List ResolvedDescription := [Read.linked]

/-- The relation of the scheme `Four`, `All`. -/
def Four.relation : Resolved := All.linked

/-- What is chosen of the deployment of the scheme `Four`. -/
def Four.choices : DeploymentChoices where
  format := 0
  carrier := .transcript
  commitments := [⟨⟨key% "row", ⟨1, []⟩, .sequence (.primitive key% "field") (.two (.parameter 0)),
    .bounded (.two (.parameter 0)), .primitive key% "field", key% "sequence.item",
    ⟨[.two (.parameter 0)], [.primitive key% "field"]⟩⟩, ⟨key% "tree", 2⟩, [32, 8], []⟩]
  uses := []

/-- The goals of the scheme `Four`. -/
def Four.goals : List (Goal Resolved) := [
  {
    property := key% "completeness",
    construction := .none,
    reductions := [],
    error := .ratio (.literal 0) (.literal 1) }]

/-- The scheme `Four`. -/
def Four.scheme : Scheme where
  stages := Four.stages
  relation := Four.relation
  choices := Four.choices
  numbers := []
  goals := Four.goals

end

end QuodTests.Cli.Row
