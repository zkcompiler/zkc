module

public import Quod.Description.Scheme

/-!
# The data of the text `late_openings`

`just data` writes this module from `late_openings.quod`, the text beside it, and nothing here is
written by hand. A test says that the text gives these values.
-/

namespace QuodSchemesTests.Support.LateOpenings

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `late_openings.quod`. -/
def fileDigest : Nat := 0xdf7ce9fefb8a11cb60f973ef425aaba255a87600625d8901ebe84fdd9ec17597

/-- The kind of oracle message `entries`, which `sequence::item` reads. -/
def entries.kind : KindDecl := ⟨key% "entries", ⟨0, []⟩, .sequence .nat (.literal 4),
  .bounded (.literal 4), .nat, key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩

/-- What the units in use declare, and the kinds of the text. -/
def late_openings.vocabulary : Vocabulary where
  types := []
  functions := []
  operations := []
  kinds := [
    ⟨key% "entries", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
      key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩]

/-- The definition `above(values, place, claim)`. -/
def above.code : Def where
  vocabulary := late_openings.vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.handle key% "entries" [] [], .bounded (.literal 4), .nat], .bool,
    ⟨[.ofKind key% "entries" .query], []⟩⟩
  body := .mk [
    .op .nat (.ofKind key% "entries" .query) ⟨[], []⟩ [2, 1],
    .compute .bool (.function key% "nat.lt" ⟨[], []⟩ [1, 0])] 0

/-- `above` with everything that it calls. -/
def above.linked : Resolved := .mk above.code 0 [] [] [] []

/-- The definition `adds(rest, values, place)`. -/
def adds.code : Def where
  vocabulary := late_openings.vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0,
    [.handle key% "entries" [] [], .handle key% "entries" [] [], .bounded (.literal 4)], .bool,
    ⟨[.ofKind key% "entries" .query], []⟩⟩
  body := .mk [
    .op .nat (.ofKind key% "entries" .query) ⟨[], []⟩ [2, 0],
    .op .nat (.ofKind key% "entries" .query) ⟨[], []⟩ [2, 1],
    .compute .nat (.natural (.literal 128)),
    .compute .nat (.function key% "nat.add" ⟨[], []⟩ [0, 2]),
    .compute .bool (.function key% "data.eq" ⟨[], [.nat]⟩ [2, 0])] 0

/-- `adds` with everything that it calls. -/
def adds.linked : Resolved := .mk adds.code 0 [] [] [] []

/-- The protocol `Above(claim, values, rest)` of the roles `P`, `V`. -/
def Above.description : Description where
  vocabulary := late_openings.vocabulary
  families := []
  interfaces := []
  slots := [above.code.signature, adds.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .tuple [.sequence .nat (.literal 4), .sequence .nat (.literal 4)], .tuple [],
        ⟨[], []⟩, [.fixed (.ofKind key% "entries" .send)], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .nat,
    output := .tuple [],
    transcript := .tuple [.handle key% "entries" [] [], .bounded (.literal 4),
      .handle key% "entries" [] [], .bounded (.literal 4)],
    decisionInterface := ⟨[.ofKind key% "entries" .query], []⟩ }
  body := .mk [
    .own 0 (.compute (.sequence .nat (.literal 4)) (.project 1 0)),
    .sendOracle 0 key% "entries" ⟨[], []⟩ 0,
    .coin 1 (.bounded (.literal 4)),
    .tell 0 [] [1, 0, 5],
    .own 0 (.compute (.sequence .nat (.literal 4)) (.project 4 1)),
    .sendOracle 0 key% "entries" ⟨[], []⟩ 0,
    .coin 1 (.bounded (.literal 4)),
    .tell 1 [] [1, 4, 0],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Above` with everything that it calls. -/
def Above.linked : ResolvedDescription :=
  .mk Above.description 0 [] [] [(above.linked, []), (adds.linked, [])] [] []

/-- The relation `Over` of `Above`. -/
def Over.code : Def where
  vocabulary := { types := [], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.nat, .tuple [.sequence .nat (.literal 4), .sequence .nat (.literal 4)]], .bool,
    ⟨[], []⟩⟩
  body := .mk [
    .compute .bool (.boolean true),
    .compute (.sequence .nat (.literal 4)) (.project 1 0),
    .compute (.sequence .nat (.literal 4)) (.project 2 1),
    .loop (.tuple [.bool, .sequence (.tuple []) (.literal 4)]) (.literal 4) .bool 2 [1, 0]
      (.tuple []) (.mk [
        .compute .bool (.function key% "nat.lt" ⟨[], []⟩ [7, 2]),
        .compute .nat (.natural (.literal 128)),
        .compute .nat (.function key% "nat.add" ⟨[], []⟩ [0, 3]),
        .compute .bool (.function key% "data.eq" ⟨[], [.nat]⟩ [5, 0]),
        .compute .bool (.function key% "bool.and" ⟨[], []⟩ [3, 0]),
        .compute .bool (.function key% "bool.and" ⟨[], []⟩ [5, 0]),
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [.bool, .tuple []]) (.tuple [1, 0])] 0),
    .compute .bool (.project 0 0)] 0

/-- `Over` with everything that it calls. -/
def Over.linked : Resolved := .mk Over.code 0 [] [] [] []

/-- The stages of the scheme `Line`, the last of `Above`. -/
def Line.stages : List ResolvedDescription := [Above.linked]

/-- The relation of the scheme `Line`, `Over`. -/
def Line.relation : Resolved := Over.linked

/-- What is chosen of the deployment of the scheme `Line`. -/
def Line.choices : DeploymentChoices where
  format := 0
  carrier := .line [108, 97, 116, 101, 32, 111, 112, 101, 110, 105, 110, 103, 115]
    ⟨key% "line", ⟨key% "transport", 1⟩, [32], [.named key% "sha2-256.mgf1"]⟩
  commitments := [⟨⟨key% "entries", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4),
    .nat, key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩, ⟨key% "tree", 1⟩, [16],
    [.named key% "sha2-256.mgf1"]⟩]
  uses := []

/-- The goals of the scheme `Line`. -/
def Line.goals : List (Goal Resolved) := []

/-- The scheme `Line`. -/
def Line.scheme : Scheme where
  stages := Line.stages
  relation := Line.relation
  choices := Line.choices
  numbers := []
  goals := Line.goals

end

end QuodSchemesTests.Support.LateOpenings
