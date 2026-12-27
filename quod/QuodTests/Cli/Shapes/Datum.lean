module

public import Quod.Description.Scheme

/-!
# The data of the text `shapes`

`just data` writes this module from `shapes.quod`, the text beside it, and nothing here is written
by hand. A test says that the text gives these values.
-/

namespace QuodTests.Cli.Shapes

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `shapes.quod`. -/
def fileDigest : Nat := 0x1337dbaf98ddcdfaec0194b43c9b25f6a62f4c527dd2bbe778037cc5ed1f6fac

/-- The kind of oracle message `marks`, which `sequence::item` reads. -/
def marks.kind : KindDecl := ⟨key% "marks", ⟨0, []⟩, .sequence .nat (.literal 4),
  .bounded (.literal 4), .nat, key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩

/-- What the units in use declare, and the kinds of the text. -/
def shapes.vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [
    ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩]
  operations := []
  kinds := [
    ⟨key% "marks", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
      key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩]

/-- The protocol `Plain(claim, x)` of the roles `P`, `V`. -/
def Plain.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .primitive key% "field", .tuple [], ⟨[], []⟩, [], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .primitive key% "field",
    output := .tuple [],
    transcript := .tuple [.primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [.coin 1 (.primitive key% "field"), .shared (.compute (.tuple []) (.tuple []))]
    [0, 0, 0]

/-- `Plain` with everything that it calls. -/
def Plain.linked : ResolvedDescription := .mk Plain.description 0 [] [] [] [] []

/-- The protocol `Giving(claim, x)` of the roles `P`, `V`. -/
def Giving.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .primitive key% "field", .tuple [], ⟨[], []⟩, [], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .primitive key% "field",
    output := .primitive key% "field",
    transcript := .tuple [.primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [.coin 1 (.primitive key% "field"), .shared (.compute (.tuple []) (.tuple []))]
    [1, 0, 0]

/-- `Giving` with everything that it calls. -/
def Giving.linked : ResolvedDescription := .mk Giving.description 0 [] [] [] [] []

/-- The protocol `Handed(claim, sent, x)` of the roles `P`, `V`. -/
def Handed.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [],
    operations := [],
    kinds := [
      ⟨key% "marks", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
        key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩] }
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .primitive key% "field", .tuple [], ⟨[], []⟩, [], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.primitive key% "field", .handle key% "marks" [] []],
    output := .tuple [],
    transcript := .tuple [.primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [.coin 1 (.primitive key% "field"), .shared (.compute (.tuple []) (.tuple []))]
    [0, 0, 0]

/-- `Handed` with everything that it calls. -/
def Handed.linked : ResolvedDescription := .mk Handed.description 0 [] [] [] [] []

/-- The protocol `Unread(claim, x)` of the roles `P`, `V`. -/
def Unread.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [],
    operations := [],
    kinds := [
      ⟨key% "marks", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
        key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩] }
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .sequence .nat (.literal 4), .tuple [], ⟨[], []⟩,
        [.fixed (.ofKind key% "marks" .send)], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .primitive key% "field",
    output := .tuple [],
    transcript := .tuple [.handle key% "marks" [] [], .primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .sendOracle 0 key% "marks" ⟨[], []⟩ 1,
    .coin 1 (.primitive key% "field"),
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Unread` with everything that it calls. -/
def Unread.linked : ResolvedDescription := .mk Unread.description 0 [] [] [] [] []

/-- The protocol `Empty(claim, x)` of the roles `P`, `V`. -/
def Empty.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .bounded (.literal 0), .tuple [], ⟨[], []⟩, [], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .primitive key% "field",
    output := .tuple [],
    transcript := .tuple [.primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [.coin 1 (.primitive key% "field"), .shared (.compute (.tuple []) (.tuple []))]
    [0, 0, 0]

/-- `Empty` with everything that it calls. -/
def Empty.linked : ResolvedDescription := .mk Empty.description 0 [] [] [] [] []

/-- The protocol `Unclaimed(claim, x)` of the roles `P`, `V`. -/
def Unclaimed.description : Description where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .primitive key% "field", .tuple [], ⟨[], []⟩, [], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .bounded (.literal 0),
    output := .tuple [],
    transcript := .tuple [.primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [.coin 1 (.primitive key% "field"), .shared (.compute (.tuple []) (.tuple []))]
    [0, 0, 0]

/-- `Unclaimed` with everything that it calls. -/
def Unclaimed.linked : ResolvedDescription := .mk Unclaimed.description 0 [] [] [] [] []

/-- The relation `Kept` of `Plain`. -/
def Kept.code : Def where
  vocabulary := { types := [⟨key% "field", true⟩], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.primitive key% "field", .primitive key% "field"], .bool, ⟨[], []⟩⟩
  body := .mk [.compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [0, 1])] 0

/-- `Kept` with everything that it calls. -/
def Kept.linked : Resolved := .mk Kept.code 0 [] [] [] []

/-- The relation `Held` of `Handed`. -/
def Held.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [],
    operations := [],
    kinds := [
      ⟨key% "marks", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
        key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0,
    [.tuple [.primitive key% "field", .handle key% "marks" [] []], .primitive key% "field"], .bool,
    ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "field") (.project 1 0),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [1, 0])] 0

/-- `Held` with everything that it calls. -/
def Held.linked : Resolved := .mk Held.code 0 [] [] [] []

end

end QuodTests.Cli.Shapes
