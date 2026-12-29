module

public import Quod.Description.Scheme

/-!
# The data of the text `equal_ratio`

`just data` writes this module from `equal_ratio.quod`, the text beside it, and nothing here is
written by hand. A test says that the text gives these values.
-/

namespace QuodSchemes.EqualRatio

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `equal_ratio.quod`. -/
def fileDigest : Nat := 0x73d5b80340484ef4257bc86cad4a9dfd06ebb8fd7ad918e5f97bad43ed7e4caf

/-- What the units in use declare. -/
def equal_ratio.vocabulary : Vocabulary where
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
  operations := [
    ⟨.declared key% "challenge", ⟨0, []⟩, [.tuple [.primitive key% "field", .primitive key% "field",
      .primitive key% "field", .primitive key% "field"],
      .tuple [.primitive key% "field", .primitive key% "field"]], .primitive key% "field"⟩]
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

/-- The definition `check_proof(claim, proof)`. -/
def check_proof.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [],
    operations := [
      ⟨.declared key% "challenge", ⟨0, []⟩, [.tuple [.primitive key% "field",
        .primitive key% "field", .primitive key% "field", .primitive key% "field"],
        .tuple [.primitive key% "field", .primitive key% "field"]], .primitive key% "field"⟩],
    kinds := [] }
  families := []
  interfaces := []
  slots := [check.code.signature]
  packages := []
  signature := ⟨0, [.tuple [.primitive key% "field", .primitive key% "field",
    .primitive key% "field", .primitive key% "field"],
    .tuple [.tuple [.primitive key% "field", .primitive key% "field"], .primitive key% "field"]],
    .bool, ⟨[.declared key% "challenge"], []⟩⟩
  body := .mk [
    .compute (.tuple [.primitive key% "field", .primitive key% "field"]) (.project 0 0),
    .op (.primitive key% "field") (.declared key% "challenge") ⟨[], []⟩ [2, 0],
    .compute (.primitive key% "field") (.project 2 1),
    .call .bool 0 [] [4, 2, 1, 0]] 0

/-- `check_proof` with everything that it calls. -/
def check_proof.linked : Resolved := .mk check_proof.code 0 [] [] [(check.linked, [])] []

/-- The protocol `Proving(claim, x)` of the roles `P`, `V`. -/
def Proving.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [
      ⟨.declared key% "challenge", ⟨0, []⟩, [.tuple [.primitive key% "field",
        .primitive key% "field", .primitive key% "field", .primitive key% "field"],
        .tuple [.primitive key% "field", .primitive key% "field"]], .primitive key% "field"⟩],
    kinds := [] }
  families := []
  interfaces := []
  slots := [check_proof.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .primitive key% "field", .tuple [],
        ⟨[.declared key% "sample", .declared key% "challenge"], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [], []⟩],
    claim := .tuple [.primitive key% "field", .primitive key% "field", .primitive key% "field",
      .primitive key% "field"],
    output := .tuple [],
    transcript := .tuple
      [.tuple [.tuple [.primitive key% "field", .primitive key% "field"], .primitive key% "field"]],
    decisionInterface := ⟨[.declared key% "challenge"], []⟩ }
  body := .mk [
    .perform 0 (.primitive key% "field") (.declared key% "sample") ⟨[], [.primitive key% "field"]⟩
      [],
    .own 0 (.compute (.primitive key% "field") (.project 3 0)),
    .own 0 (.compute (.primitive key% "field") (.project 4 1)),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [2, 1])),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [3, 1])),
    .own 0 (.compute (.tuple [.primitive key% "field", .primitive key% "field"]) (.tuple [1, 0])),
    .perform 0 (.primitive key% "field") (.declared key% "challenge") ⟨[], []⟩ [8, 0],
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 8])),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [7, 0])),
    .own 0 (.compute
      (.tuple [.tuple [.primitive key% "field", .primitive key% "field"], .primitive key% "field"])
      (.tuple [3, 0])),
    .send 0
      (.tuple [.tuple [.primitive key% "field", .primitive key% "field"], .primitive key% "field"])
      0,
    .tell 0 [] [13, 0],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Proving` with everything that it calls. -/
def Proving.linked : ResolvedDescription :=
  .mk Proving.description 0 [] [] [(check_proof.linked, [])] [] []

/-- The relation `SameRatio` of `Proving`. -/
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

end

end QuodSchemes.EqualRatio
