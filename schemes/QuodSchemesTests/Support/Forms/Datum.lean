module

public import Quod.Description.Scheme

/-!
# The data of the text `forms`

`just data` writes this module from `forms.quod`, the text beside it, and nothing here is written by
hand. A test says that the text gives these values.
-/

namespace QuodSchemesTests.Support.Forms

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `forms.quod`. -/
def fileDigest : Nat := 0xa4b46c0bb50b311475115806dd9d6f4540e91a5b1af27adc3591ee2542b217dd

/-- What the units in use declare. -/
def forms.vocabulary : Vocabulary where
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

/-- The definition `swept<n>(start)`. -/
def swept.code : Def where
  vocabulary := { types := [], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool]], .bool,
    ⟨[], []⟩⟩
  body := .mk [
    .loop (.tuple [.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool],
      .sequence (.tuple []) (.parameter 0)]) (.parameter 0)
      (.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool]) 0 [] (.tuple []) (.mk [
        .compute (.sequence .bool (.add (.parameter 0) (.literal 1))) (.project 0 0),
        .compute (.sequence .bool (.add (.parameter 0) (.literal 1))) (.project 1 0),
        .compute .bool (.function key% "sequence.get" ⟨[.literal 0, .parameter 0], [.bool]⟩ [0]),
        .compute .bool (.function key% "bool.not" ⟨[], []⟩ [0]),
        .compute (.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool])
          (.tuple [3, 0]),
        .compute (.tuple []) (.tuple []),
        .compute
          (.tuple [.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool], .tuple []])
          (.tuple [1, 0])] 0),
    .compute (.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool]) (.project 0 0),
    .compute .bool (.project 0 1),
    .compute (.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool]) (.project 2 0),
    .compute (.sequence .bool (.add (.parameter 0) (.literal 1))) (.project 0 0),
    .compute .bool (.function key% "sequence.get" ⟨[.literal 0, .parameter 0], [.bool]⟩ [0]),
    .compute .bool (.function key% "bool.or" ⟨[], []⟩ [3, 0])] 0

/-- `swept` with everything that it calls. -/
def swept.linked : Resolved := .mk swept.code 0 [] [] [] []

/-- The definition `newest<n>(names, first)`. -/
def newest.code : Def where
  vocabulary := { types := [], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence .bytes (.parameter 0), .bytes], .bytes, ⟨[], []⟩⟩
  body := .mk [
    .loop (.tuple [.bytes, .sequence (.tuple []) (.parameter 0)]) (.parameter 0) .bytes 0 [1]
      (.tuple []) (.mk [
        .compute (.tuple []) (.tuple []),
        .compute (.tuple [.bytes, .tuple []]) (.tuple [2, 0])] 0),
    .compute .bytes (.project 0 0)] 0

/-- `newest` with everything that it calls. -/
def newest.linked : Resolved := .mk newest.code 0 [] [] [] []

/-- The definition `check(x, y)`. -/
def check.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.primitive key% "field", .primitive key% "field"], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [1, 0]),
    .compute .nat (.natural (.literal 0)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [3, 0]),
    .compute .bool (.function key% "bool.not" ⟨[], []⟩ [0]),
    .compute .bool (.function key% "bool.or" ⟨[], []⟩ [4, 0])] 0

/-- `check` with everything that it calls. -/
def check.linked : Resolved := .mk check.code 0 [] [] [] []

/-- The definition `plain(x)`. -/
def plain.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.primitive key% "field"], .primitive key% "field", ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 1)),
    .compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0]),
    .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [2, 0])] 0

/-- `plain` with everything that it calls. -/
def plain.linked : Resolved := .mk plain.code 0 [] [] [] []

/-- The definition `not_(x)`. -/
def not_.code : Def where
  vocabulary := { types := [], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool], .bool, ⟨[], []⟩⟩
  body := .mk [.compute .bool (.function key% "bool.not" ⟨[], []⟩ [0])] 0

/-- `not_` with everything that it calls. -/
def not_.linked : Resolved := .mk not_.code 0 [] [] [] []

/-- The protocol `Answers<message>(claim)` of the roles `P`, `V`. -/
def Answers.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [
    ⟨1, [], .bool, ⟨[], []⟩⟩,
    check.code.signature,
    ⟨1, [.primitive key% "field", .primitive key% "field", .primitive key% "field"], .bool,
      ⟨[], []⟩⟩,
    plain.code.signature,
    not_.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1)),
    output := .primitive key% "field",
    transcript := .tuple [.primitive key% "field", .primitive key% "field", .primitive key% "field",
      .sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .own 0 (.compute (.primitive key% "field")
      (.function key% "sequence.get" ⟨[.literal 0, .parameter 0], [.primitive key% "field"]⟩ [2])),
    .send 0 (.primitive key% "field") 0,
    .tell 0 [.parameter 0] [],
    .coin 1 (.primitive key% "field"),
    .send 0 (.primitive key% "field") 0,
    .send 0 (.sequence (.primitive key% "field") (.add (.parameter 0) (.literal 1))) 6,
    .tell 1 [] [1, 3],
    .tell 2 [.parameter 0] [3, 2, 1],
    .shared (.call (.primitive key% "field") 3 [] [2]),
    .shared (.compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [2, 0])),
    .tell 4 [] [0],
    .shared (.call (.primitive key% "field") 3 [] [5]),
    .shared (.compute (.tuple []) (.tuple []))] [1, 0, 0]

/-- `Answers` with everything that it calls. -/
def Answers.linked : ResolvedDescription := .mk Answers.description 0 [] [] [(.mk {
  vocabulary := { types := [], functions := [], operations := [], kinds := [] },
  families := [],
  interfaces := [],
  slots := [],
  packages := [],
  signature := ⟨1, [], .bool, ⟨[], []⟩⟩,
  body := .mk [
    .compute .bool (.boolean false),
    .compute .bool (.function key% "bool.not" ⟨[], []⟩ [0])] 0 } 0 [] [] [] [], []),
  (check.linked, []), (.mk {
    vocabulary := {
      types := [⟨key% "field", true⟩],
      functions := [
        ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
          .primitive key% "field", false, false⟩],
      operations := [],
      kinds := [] },
    families := [],
    interfaces := [],
    slots := [],
    packages := [],
    signature := ⟨1, [.primitive key% "field", .primitive key% "field", .primitive key% "field"],
      .bool, ⟨[], []⟩⟩,
    body := .mk [
      .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [2, 1]),
      .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [1, 0]),
      .compute .bool (.function key% "bool.not" ⟨[], []⟩ [0])] 0 } 0 [] [] [] [], []),
  (plain.linked, []), (not_.linked, [])] [] []

/-- The protocol `Powers<n>(claim)` of the roles `P`, `V`. -/
def Powers.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .primitive key% "field",
    output := .primitive key% "field",
    transcript := .tuple
      [.primitive key% "field", .primitive key% "field", .sequence (.tuple []) (.parameter 0)],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .coin 1 (.primitive key% "field"),
    .send 0 (.primitive key% "field") 3,
    .shared (.compute .nat (.natural (.literal 1))),
    .shared (.compute (.primitive key% "field") (.function key% "field.of" ⟨[], []⟩ [0])),
    .loop (.parameter 0) [⟨.everyone, .primitive key% "field", 0⟩] [] (.mk [
      .shared (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 4]))]
      [0]),
    .shared (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [1, 4])),
    .shared (.compute (.tuple []) (.tuple []))] [1, 0, 0]

/-- `Powers` with everything that it calls. -/
def Powers.linked : ResolvedDescription := .mk Powers.description 0 [] [] [] [] []

/-- The protocol `Names<n>(claim, names, first)` of the roles `P`, `V`. -/
def Names.description : Description where
  vocabulary := { types := [], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := [
    ⟨1, [.tuple [.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool],
      .sequence .bytes (.parameter 0)], .bool], .bool, ⟨[], []⟩⟩,
    newest.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool],
      .sequence .bytes (.parameter 0), .bytes],
    output := .tuple [.bytes, .sequence .bytes (.parameter 0)],
    transcript := .tuple [.tuple [.tuple
      [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool], .sequence .bytes (.parameter 0)],
      .bool],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .own 0 (.compute (.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool])
      (.project 2 0)),
    .own 0 (.compute (.sequence .bytes (.parameter 0)) (.project 3 1)),
    .own 0 (.compute (.tuple [.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool],
      .sequence .bytes (.parameter 0)]) (.tuple [1, 0])),
    .send 0 (.tuple [.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool],
      .sequence .bytes (.parameter 0)]) 0,
    .coin 1 .bool,
    .tell 0 [.parameter 0] [1, 0],
    .shared (.compute (.sequence .bytes (.parameter 0)) (.project 1 1)),
    .shared (.compute .bytes (.project 8 2)),
    .shared (.call .bytes 1 [.parameter 0] [1, 0]),
    .shared (.compute (.sequence .bytes (.parameter 0)) (.project 10 1)),
    .shared (.compute (.tuple [.bytes, .sequence .bytes (.parameter 0)]) (.tuple [1, 0])),
    .shared (.compute (.tuple []) (.tuple []))] [1, 0, 0]

/-- `Names` with everything that it calls. -/
def Names.linked : ResolvedDescription := .mk Names.description 0 [] [] [(.mk {
  vocabulary := { types := [], functions := [], operations := [], kinds := [] },
  families := [],
  interfaces := [],
  slots := [swept.code.signature],
  packages := [],
  signature := ⟨1, [.tuple [.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool],
    .sequence .bytes (.parameter 0)], .bool], .bool, ⟨[], []⟩⟩,
  body := .mk [
    .compute (.tuple [.sequence .bool (.add (.parameter 0) (.literal 1)), .bool]) (.project 1 0),
    .call .bool 0 [.parameter 0] [0],
    .compute .bool (.function key% "bool.or" ⟨[], []⟩ [0, 2])] 0 } 0 [] [] [(swept.linked, [])] [],
  []), (newest.linked, [])] [] []

end

end QuodSchemesTests.Support.Forms
