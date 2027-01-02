module

public import Quod.Description.Scheme

/-!
# The data of the text `two_rows`

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand. A test says that the text gives these values.
-/

namespace QuodSchemesTests.Support.TwoRows

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `two_rows.quod`. -/
def fileDigest : Nat := 0x0f3af5b6a3de6dc1e7c2b878c28662db864a28d10b45ea1bd1acbc341447b08f

/-- What the units in use declare. -/
def two_rows.vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "group", false⟩]
  functions := [
    ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "group.add", ⟨0, []⟩, [.primitive key% "group", .primitive key% "group"],
      .primitive key% "group", false, false⟩,
    ⟨key% "group.scale", ⟨0, []⟩, [.primitive key% "field", .primitive key% "group"],
      .primitive key% "group", false, false⟩]
  operations := []
  kinds := []

/-- The definition `added<n>(row)`. -/
def added.code : Def where
  vocabulary := {
    types := [⟨key% "group", false⟩],
    functions := [
      ⟨key% "group.add", ⟨0, []⟩, [.primitive key% "group", .primitive key% "group"],
        .primitive key% "group", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1,
    [.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
    .primitive key% "group", ⟨[], []⟩⟩
  body := .mk [
    .compute (.sequence (.primitive key% "group") (.parameter 0)) (.project 0 1),
    .compute (.primitive key% "group") (.project 1 0),
    .loop (.tuple [.primitive key% "group", .sequence (.tuple []) (.parameter 0)]) (.parameter 0)
      (.primitive key% "group") 0 [1] (.tuple []) (.mk [
        .compute (.primitive key% "group") (.function key% "group.add" ⟨[], []⟩ [0, 1]),
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [.primitive key% "group", .tuple []]) (.tuple [1, 0])] 0),
    .compute (.primitive key% "group") (.project 0 0)] 0

/-- `added` with everything that it calls. -/
def added.linked : Resolved := .mk added.code 0 [] [] [] []

/-- The definition `folded<n>(xs, ys, point)`. -/
def folded.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [
      ⟨key% "group.add", ⟨0, []⟩, [.primitive key% "group", .primitive key% "group"],
        .primitive key% "group", false, false⟩,
      ⟨key% "group.scale", ⟨0, []⟩, [.primitive key% "field", .primitive key% "group"],
        .primitive key% "group", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.tuple
    [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
    .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
    .primitive key% "field"],
    .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)], ⟨[], []⟩⟩
  body := .mk [
    .compute (.sequence (.primitive key% "group") (.parameter 0)) (.project 2 1),
    .compute (.sequence (.primitive key% "group") (.parameter 0)) (.project 2 1),
    .compute (.tuple []) (.tuple []),
    .loop (.tuple [.tuple [], .sequence (.primitive key% "group") (.parameter 0)]) (.parameter 0)
      (.tuple []) 0 [2, 1] (.primitive key% "group") (.mk [
        .compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [6, 1]),
        .compute (.primitive key% "group") (.function key% "group.add" ⟨[], []⟩ [3, 0]),
        .compute (.tuple [.tuple [], .primitive key% "group"]) (.tuple [2, 0])] 0),
    .compute (.primitive key% "group") (.project 6 0),
    .compute (.primitive key% "group") (.project 6 0),
    .compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [6, 0]),
    .compute (.primitive key% "group") (.function key% "group.add" ⟨[], []⟩ [2, 0]),
    .compute (.sequence (.primitive key% "group") (.parameter 0)) (.project 4 1),
    .compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.tuple [1, 0])] 0

/-- `folded` with everything that it calls. -/
def folded.linked : Resolved := .mk folded.code 0 [] [] [] []

/-- The protocol `Folded<n>(total, xs, ys)` of the roles `P`, `V`. -/
def Folded.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "group.add", ⟨0, []⟩, [.primitive key% "group", .primitive key% "group"],
        .primitive key% "group", false, false⟩,
      ⟨key% "group.scale", ⟨0, []⟩, [.primitive key% "field", .primitive key% "group"],
        .primitive key% "group", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [
    added.code.signature,
    ⟨1, [.tuple [.primitive key% "group",
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
      .tuple [.primitive key% "group", .primitive key% "group", .primitive key% "field"]], .bool,
      ⟨[], []⟩⟩]
  packages := []
  protocols := []
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .tuple [], .tuple [], ⟨[.declared key% "sample"], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.primitive key% "group",
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
    output := .tuple [.primitive key% "group", .primitive key% "field"],
    transcript := .tuple [.tuple
      [.primitive key% "group", .primitive key% "group", .primitive key% "field"],
      .primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .perform 0 (.primitive key% "field") (.declared key% "sample") ⟨[], [.primitive key% "field"]⟩
      [],
    .own 0 (.compute
      (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 3 1)),
    .own 0 (.call (.primitive key% "group") 0 [.parameter 0] [0]),
    .own 0 (.compute
      (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 5 2)),
    .own 0 (.call (.primitive key% "group") 0 [.parameter 0] [0]),
    .own 0 (.compute
      (.tuple [.primitive key% "group", .primitive key% "group", .primitive key% "field"])
      (.tuple [2, 0, 4])),
    .send 0 (.tuple [.primitive key% "group", .primitive key% "group", .primitive key% "field"]) 0,
    .tell 1 [.parameter 0] [9, 0],
    .coin 1 (.primitive key% "field"),
    .shared (.compute (.primitive key% "field") (.project 1 2)),
    .shared (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [0, 1])),
    .shared (.compute (.primitive key% "group") (.project 3 0)),
    .shared (.compute (.primitive key% "group") (.project 4 1)),
    .shared (.compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [2, 0])),
    .shared (.compute (.primitive key% "group") (.function key% "group.add" ⟨[], []⟩ [2, 0])),
    .shared (.compute (.tuple [.primitive key% "group", .primitive key% "field"]) (.tuple [0, 4])),
    .shared (.compute (.tuple []) (.tuple []))] [1, 0, 0]

/-- `Folded` with everything that it calls. -/
def Folded.linked : ResolvedDescription := .mk Folded.description 0 [] [] [(added.linked, []), (.mk
  {
    vocabulary := {
      types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
      functions := [
        ⟨key% "group.add", ⟨0, []⟩, [.primitive key% "group", .primitive key% "group"],
          .primitive key% "group", false, false⟩],
      operations := [],
      kinds := [] },
    families := [],
    interfaces := [],
    slots := [],
    packages := [],
    signature := ⟨1, [.tuple [.primitive key% "group",
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
      .tuple [.primitive key% "group", .primitive key% "group", .primitive key% "field"]], .bool,
      ⟨[], []⟩⟩,
    body := .mk [
      .compute (.primitive key% "group") (.project 0 0),
      .compute (.primitive key% "group") (.project 1 1),
      .compute (.primitive key% "group") (.function key% "group.add" ⟨[], []⟩ [1, 0]),
      .compute (.primitive key% "group") (.project 4 0),
      .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "group"]⟩ [1, 0])] 0 } 0 [] []
  [] [], [])] [] []

/-- The protocol `Sums<n>(total, xs, ys)` of the roles `P`, `V`. -/
def Sums.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [
    ⟨1, [.tuple [.primitive key% "group",
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
      .tuple [.primitive key% "group", .primitive key% "field"]], .bool, ⟨[], []⟩⟩]
  packages := []
  protocols := [Folded.description.signature]
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .tuple [], .tuple [], ⟨[.declared key% "sample"], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.primitive key% "group",
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
    output := .tuple [],
    transcript := .tuple [.tuple [.tuple
      [.primitive key% "group", .primitive key% "group", .primitive key% "field"],
      .primitive key% "field"]],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .shared (.compute (.primitive key% "group") (.project 2 0)),
    .shared (.compute
      (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 3 1)),
    .shared (.compute
      (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 4 2)),
    .shared (.compute (.tuple [.primitive key% "group",
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]])
      (.tuple [2, 1, 0])),
    .invoke 0 [.parameter 0] [0, 1] 0 [5, 4]
      (.tuple [.primitive key% "group", .primitive key% "field"]) [.tuple [], .tuple []] (.tuple
        [.tuple [.primitive key% "group", .primitive key% "group", .primitive key% "field"],
          .primitive key% "field"]),
    .tell 0 [.parameter 0] [10, 2],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Sums` with everything that it calls. -/
def Sums.linked : ResolvedDescription := .mk Sums.description 0 [] [] [(.mk {
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [],
    operations := [],
    kinds := [] },
  families := [],
  interfaces := [],
  slots := [folded.code.signature, added.code.signature],
  packages := [],
  signature := ⟨1, [.tuple [.primitive key% "group",
    .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
    .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
    .tuple [.primitive key% "group", .primitive key% "field"]], .bool, ⟨[], []⟩⟩,
  body := .mk [
    .compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 1 1),
    .compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 2 2),
    .compute (.primitive key% "field") (.project 2 1),
    .call (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]) 0
      [.parameter 0] [2, 1, 0],
    .call (.primitive key% "group") 1 [.parameter 0] [0],
    .compute (.primitive key% "group") (.project 5 0),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "group"]⟩ [1, 0])] 0 } 0 [] [] [
  (folded.linked, []),
  (added.linked, [])] [], [])] [] [(Folded.linked, [])]

/-- The protocol `Scalars()` of the roles `P`, `V`. -/
def Scalars.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .tuple [], .tuple [], ⟨[.declared key% "sample"], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [],
    output := .tuple [],
    transcript := .tuple [.primitive key% "field", .primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .perform 0 (.primitive key% "field") (.declared key% "sample") ⟨[], [.primitive key% "field"]⟩
      [],
    .send 0 (.primitive key% "field") 0,
    .coin 1 (.primitive key% "field"),
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Scalars` with everything that it calls. -/
def Scalars.linked : ResolvedDescription := .mk Scalars.description 0 [] [] [] [] []

/-- The protocol `Moved<n>(xs, point, own)` of the roles `P`, `V`. -/
def Moved.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [folded.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .primitive key% "field", .tuple [], ⟨[], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.tuple
      [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .primitive key% "field"],
    output := .tuple [.tuple
      [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .primitive key% "field"],
    transcript := .tuple [.tuple [.primitive key% "field",
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
      .primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .own 0 (.compute
      (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 2 0)),
    .own 0 (.compute
      (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 3 0)),
    .own 0 (.call
      (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]) 0
      [.parameter 0] [1, 0, 3]),
    .own 0 (.compute (.tuple [.primitive key% "field",
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]])
      (.tuple [4, 0])),
    .send 0 (.tuple [.primitive key% "field",
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]]) 0,
    .coin 1 (.primitive key% "field"),
    .shared (.compute
      (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 1 1)),
    .shared (.compute
      (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 9 0)),
    .shared (.call
      (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]) 0
      [.parameter 0] [1, 0, 2]),
    .shared (.compute (.primitive key% "field") (.project 11 1)),
    .shared (.compute (.primitive key% "field") (.project 5 0)),
    .shared (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 5])),
    .shared (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [2, 0])),
    .shared (.compute (.tuple [.tuple
      [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .primitive key% "field"]) (.tuple [4, 0])),
    .shared (.compute (.tuple []) (.tuple []))] [1, 0, 0]

/-- `Moved` with everything that it calls. -/
def Moved.linked : ResolvedDescription := .mk Moved.description 0 [] [] [(folded.linked, [])] [] []

/-- The protocol `Repeated<n, rounds, times>(xs, point)` of the roles `P`, `V`. -/
def Repeated.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := [Scalars.description.signature, Moved.description.signature]
  signature := {
    naturals := 3,
    roles := [
      ⟨false, .tuple [], .tuple [], ⟨[.declared key% "sample"], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.tuple
      [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .primitive key% "field"],
    output := .tuple [.tuple
      [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
    transcript := .tuple [.sequence (.tuple [.tuple
      [.primitive key% "field", .primitive key% "field"], .sequence (.tuple [.tuple [.tuple
        [.primitive key% "field",
          .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
        .primitive key% "field"]]) (.parameter 2)]) (.parameter 1)],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .perform 0 (.primitive key% "field") (.declared key% "sample") ⟨[], [.primitive key% "field"]⟩
      [],
    .shared (.compute
      (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 3 0)),
    .shared (.compute (.primitive key% "field") (.project 4 1)),
    .loop (.parameter 1) [⟨.everyone,
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)], 1⟩,
      ⟨.everyone, .primitive key% "field", 0⟩] [] (.mk [
        .shared (.compute (.tuple []) (.tuple [])),
        .invoke 0 [] [0, 1] 0 [7, 6] (.tuple []) [.tuple [], .tuple []]
          (.tuple [.primitive key% "field", .primitive key% "field"]),
        .loop (.parameter 2) [⟨.everyone,
          .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)], 6⟩,
          ⟨.everyone, .primitive key% "field", 5⟩] [] (.mk [
            .shared (.compute (.tuple [.tuple
              [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
              .primitive key% "field"]) (.tuple [1, 0])),
            .invoke 1 [.parameter 0] [0, 1] 0 [12, 13] (.tuple [.tuple
              [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
              .primitive key% "field"]) [.tuple [], .tuple []] (.tuple [.tuple [.primitive
                key% "field", .tuple
                  [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
                .primitive key% "field"]),
            .shared (.compute
              (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
              (.project 2 0)),
            .shared (.compute (.primitive key% "field") (.project 3 1))] [1, 0])] [2, 1]),
    .shared (.compute (.tuple [.tuple
      [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
      .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]])
      (.tuple [2, 2])),
    .shared (.compute (.tuple []) (.tuple []))] [1, 0, 0]

/-- `Repeated` with everything that it calls. -/
def Repeated.linked : ResolvedDescription :=
  .mk Repeated.description 0 [] [] [] [] [(Scalars.linked, []), (Moved.linked, [])]

/-- The relation `Totals` of `Sums`. -/
def Totals.code : Def where
  vocabulary := {
    types := [⟨key% "group", false⟩],
    functions := [
      ⟨key% "group.add", ⟨0, []⟩, [.primitive key% "group", .primitive key% "group"],
        .primitive key% "group", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := [added.code.signature]
  packages := []
  signature := ⟨1, [.tuple [.primitive key% "group",
    .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)],
    .tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)]],
    .tuple []], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 1 1),
    .call (.primitive key% "group") 0 [.parameter 0] [0],
    .compute (.tuple [.primitive key% "group", .sequence (.primitive key% "group") (.parameter 0)])
      (.project 3 2),
    .call (.primitive key% "group") 0 [.parameter 0] [0],
    .compute (.primitive key% "group") (.function key% "group.add" ⟨[], []⟩ [2, 0]),
    .compute (.primitive key% "group") (.project 6 0),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "group"]⟩ [1, 0])] 0

/-- `Totals` with everything that it calls. -/
def Totals.linked : Resolved := .mk Totals.code 0 [] [] [(added.linked, [])] []

/-- The stages of the scheme `Rows<n>`, the last of `Sums`. -/
def Rows.stages : List ResolvedDescription := [Sums.linked]

/-- The relation of the scheme `Rows<n>`, `Totals`. -/
def Rows.relation : Resolved := Totals.linked

/-- What is chosen of the deployment of the scheme `Rows<n>`. -/
def Rows.choices : DeploymentChoices where
  format := 0
  carrier := .line [4] ⟨key% "line", ⟨key% "transport", 1⟩, [64], [.named key% "sha2-256.mgf1"]⟩
  commitments := []
  uses := [⟨key% "group", ⟨key% "prime_group", 1⟩, [98784247763, 2147483647, 5, 4], []⟩]

/-- The goals of the scheme `Rows<n>`. -/
def Rows.goals : List (Goal Resolved) := [
  {
    property := key% "soundness",
    construction := .none,
    reductions := [],
    error := .mul (.add (.count key% "line.queries") (.ratio (.literal 1) (.literal 1))) (.mul
      (.ratio (.add (.pow (.literal 2) (.literal 256)) (.literal 1))
        (.pow (.literal 2) (.literal 256))) (.ratio (.literal 1) (.literal 2147483647))) },
  {
    property := key% "completeness",
    construction := .none,
    reductions := [],
    error := .ratio (.literal 0) (.literal 1) }]

/-- The scheme `Rows<n>`. -/
def Rows.scheme : Scheme where
  stages := Rows.stages
  relation := Rows.relation
  choices := Rows.choices
  numbers := []
  goals := Rows.goals

end

end QuodSchemesTests.Support.TwoRows
