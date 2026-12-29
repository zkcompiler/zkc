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
def fileDigest : Nat := 0x4005f8c9d8c3528352aac21c8b9f93fc5fd2379cbc40ad75c365feca9b538501

/-- The kind of oracle message `entries`, which `sequence::item` reads. -/
def entries.kind : KindDecl := ⟨key% "entries", ⟨0, []⟩, .sequence .nat (.literal 4),
  .bounded (.literal 4), .nat, key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩

/-- The kind of oracle message `rests`, which `sequence::item` reads. -/
def rests.kind : KindDecl := ⟨key% "rests", ⟨0, []⟩, .sequence .nat (.literal 4),
  .bounded (.literal 4), .nat, key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩

/-- What the units in use declare, and the kinds of the text. -/
def late_openings.vocabulary : Vocabulary where
  types := []
  functions := []
  operations := []
  kinds := [
    ⟨key% "rests", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
      key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩,
    ⟨key% "entries", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
      key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩]

/-- The definition `above(values, place, claim)`. -/
def above.code : Def where
  vocabulary := {
    types := [],
    functions := [],
    operations := [],
    kinds := [
      ⟨key% "entries", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
        key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩] }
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

/-- The definition `adds(rest, values, place, base)`. -/
def adds.code : Def where
  vocabulary := late_openings.vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0,
    [.handle key% "rests" [] [], .handle key% "entries" [] [], .bounded (.literal 4), .nat], .bool,
    ⟨[.ofKind key% "rests" .query, .ofKind key% "entries" .query], []⟩⟩
  body := .mk [
    .op .nat (.ofKind key% "rests" .query) ⟨[], []⟩ [3, 1],
    .op .nat (.ofKind key% "entries" .query) ⟨[], []⟩ [3, 2],
    .compute .nat (.function key% "nat.add" ⟨[], []⟩ [2, 1]),
    .compute .bool (.function key% "data.eq" ⟨[], [.nat]⟩ [1, 0])] 0

/-- `adds` with everything that it calls. -/
def adds.linked : Resolved := .mk adds.code 0 [] [] [] []

/-- The protocol `Above(claim, values, rest, least)` of the roles `P`, `V`. -/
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
      ⟨false, .tuple [.sequence .nat (.literal 4), .sequence .nat (.literal 4), .nat], .tuple [],
        ⟨[], []⟩, [.fixed (.ofKind key% "entries" .send), .fixed (.declared key% "send"),
          .fixed (.ofKind key% "rests" .send)], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .nat,
    output := .tuple [],
    transcript := .tuple [.handle key% "entries" [] [], .bounded (.literal 4), .nat,
      .handle key% "rests" [] [], .bounded (.literal 4)],
    decisionInterface := ⟨[.ofKind key% "entries" .query, .ofKind key% "rests" .query], []⟩ }
  body := .mk [
    .own 0 (.compute (.sequence .nat (.literal 4)) (.project 1 0)),
    .sendOracle 0 key% "entries" ⟨[], []⟩ 0,
    .coin 1 (.bounded (.literal 4)),
    .tell 0 [] [1, 0, 5],
    .own 0 (.compute .nat (.project 4 2)),
    .send 0 .nat 0,
    .own 0 (.compute (.sequence .nat (.literal 4)) (.project 6 1)),
    .sendOracle 0 key% "rests" ⟨[], []⟩ 0,
    .coin 1 (.bounded (.literal 4)),
    .tell 1 [] [1, 6, 0, 3],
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
  signature := ⟨0, [.nat, .tuple [.sequence .nat (.literal 4), .sequence .nat (.literal 4), .nat]],
    .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute .bool (.boolean true),
    .compute (.sequence .nat (.literal 4)) (.project 1 0),
    .compute (.sequence .nat (.literal 4)) (.project 2 1),
    .loop (.tuple [.bool, .sequence (.tuple []) (.literal 4)]) (.literal 4) .bool 2 [1, 0]
      (.tuple []) (.mk [
        .compute .bool (.function key% "nat.lt" ⟨[], []⟩ [7, 2]),
        .compute .nat (.project 7 2),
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
  commitments := [⟨⟨key% "rests", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
    key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩, ⟨key% "flat", 1⟩, [32],
    [.named key% "sha2-256.mgf1"]⟩, ⟨⟨key% "entries", ⟨0, []⟩, .sequence .nat (.literal 4),
      .bounded (.literal 4), .nat, key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩, ⟨key% "tree", 1⟩,
      [16], [.named key% "sha2-256.mgf1"]⟩]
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
