module

public import Quod.Description.Scheme

/-!
# The data of the text `schnorr`

`just data` writes this module from `schnorr.quod`, the text beside it, and nothing here is written
by hand. A test says that the text gives these values.
-/

namespace QuodSchemes.Schnorr

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `schnorr.quod`. -/
def fileDigest : Nat := 0x490e4dcbcbf48dfba7b443ddee50dbb3c0b3ddc3b5b0c95c6be1e994190d8f1e

/-- What the units in use declare. -/
def schnorr.vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩, ⟨key% "group", false⟩]
  functions := [
    ⟨key% "field.of", ⟨0, []⟩, [.nat], .primitive key% "field", false, false⟩,
    ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "field.inv", ⟨0, []⟩, [.primitive key% "field"], .primitive key% "field", false, false⟩,
    ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "field.sub", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "group.add", ⟨0, []⟩, [.primitive key% "group", .primitive key% "group"],
      .primitive key% "group", false, false⟩,
    ⟨key% "group.scale", ⟨0, []⟩, [.primitive key% "field", .primitive key% "group"],
      .primitive key% "group", false, false⟩,
    ⟨key% "group.generator", ⟨0, []⟩, [], .primitive key% "group", false, false⟩]
  operations := [
    ⟨.declared key% "message.challenge", ⟨0, []⟩, [.primitive key% "group", .bytes],
      .primitive key% "field"⟩]
  kinds := []

/-- The definition `check(claim, commitment, c, z)`. -/
def check.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [
      ⟨key% "group.add", ⟨0, []⟩, [.primitive key% "group", .primitive key% "group"],
        .primitive key% "group", false, false⟩,
      ⟨key% "group.scale", ⟨0, []⟩, [.primitive key% "field", .primitive key% "group"],
        .primitive key% "group", false, false⟩,
      ⟨key% "group.generator", ⟨0, []⟩, [], .primitive key% "group", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.tuple [.primitive key% "group", .bytes], .primitive key% "group",
    .primitive key% "field", .primitive key% "field"], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "group") (.project 3 0),
    .compute (.primitive key% "group") (.function key% "group.generator" ⟨[], []⟩ []),
    .compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [2, 0]),
    .compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [4, 2]),
    .compute (.primitive key% "group") (.function key% "group.add" ⟨[], []⟩ [6, 0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "group"]⟩ [2, 0])] 0

/-- `check` with everything that it calls. -/
def check.linked : Resolved := .mk check.code 0 [] [] [] []

/-- The definition `check_signature(claim, signature)`. -/
def check_signature.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [],
    operations := [
      ⟨.declared key% "message.challenge", ⟨0, []⟩, [.primitive key% "group", .bytes],
        .primitive key% "field"⟩],
    kinds := [] }
  families := []
  interfaces := []
  slots := [check.code.signature]
  packages := []
  signature := ⟨0, [.tuple [.primitive key% "group", .bytes],
    .tuple [.primitive key% "group", .primitive key% "field"]], .bool,
    ⟨[.declared key% "message.challenge"], []⟩⟩
  body := .mk [
    .compute (.primitive key% "group") (.project 0 0),
    .compute .bytes (.project 2 1),
    .op (.primitive key% "field") (.declared key% "message.challenge") ⟨[], []⟩ [1, 0],
    .compute (.primitive key% "field") (.project 3 1),
    .call .bool 0 [] [5, 3, 1, 0]] 0

/-- `check_signature` with everything that it calls. -/
def check_signature.linked : Resolved := .mk check_signature.code 0 [] [] [(check.linked, [])] []

/-- The definition `extract(c, d, z, w)`. -/
def extract.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩],
    functions := [
      ⟨key% "field.inv", ⟨0, []⟩, [.primitive key% "field"], .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.sub", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.primitive key% "field", .primitive key% "field", .primitive key% "field",
    .primitive key% "field"], .primitive key% "field", ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "field") (.function key% "field.sub" ⟨[], []⟩ [1, 0]),
    .compute (.primitive key% "field") (.function key% "field.sub" ⟨[], []⟩ [4, 3]),
    .compute (.primitive key% "field") (.function key% "field.inv" ⟨[], []⟩ [0]),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [2, 0])] 0

/-- `extract` with everything that it calls. -/
def extract.linked : Resolved := .mk extract.code 0 [] [] [] []

/-- The protocol `KeyGeneration()` of the roles `Signer`, `V`. -/
def KeyGeneration.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [
      ⟨key% "group.scale", ⟨0, []⟩, [.primitive key% "field", .primitive key% "group"],
        .primitive key% "group", false, false⟩,
      ⟨key% "group.generator", ⟨0, []⟩, [], .primitive key% "group", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .tuple [], .primitive key% "field", ⟨[.declared key% "sample"], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [], []⟩],
    claim := .tuple [],
    output := .primitive key% "group",
    transcript := .tuple [.primitive key% "group"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .perform 0 (.primitive key% "field") (.declared key% "sample") ⟨[], [.primitive key% "field"]⟩
      [],
    .own 0 (.compute (.primitive key% "group") (.function key% "group.generator" ⟨[], []⟩ [])),
    .own 0 (.compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [1, 0])),
    .send 0 (.primitive key% "group") 0,
    .shared (.compute (.tuple []) (.tuple []))] [1, 4, 0]

/-- `KeyGeneration` with everything that it calls. -/
def KeyGeneration.linked : ResolvedDescription := .mk KeyGeneration.description 0 [] [] [] [] []

/-- The protocol `Signing(claim, x)` of the roles `Signer`, `V`. -/
def Signing.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "group.scale", ⟨0, []⟩, [.primitive key% "field", .primitive key% "group"],
        .primitive key% "group", false, false⟩,
      ⟨key% "group.generator", ⟨0, []⟩, [], .primitive key% "group", false, false⟩],
    operations := [
      ⟨.declared key% "message.challenge", ⟨0, []⟩, [.primitive key% "group", .bytes],
        .primitive key% "field"⟩],
    kinds := [] }
  families := []
  interfaces := []
  slots := [check_signature.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .primitive key% "field", .tuple [],
        ⟨[.declared key% "sample", .declared key% "message.challenge"], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [], []⟩],
    claim := .tuple [.primitive key% "group", .bytes],
    output := .tuple [],
    transcript := .tuple [.tuple [.primitive key% "group", .primitive key% "field"]],
    decisionInterface := ⟨[.declared key% "message.challenge"], []⟩ }
  body := .mk [
    .perform 0 (.primitive key% "field") (.declared key% "sample") ⟨[], [.primitive key% "field"]⟩
      [],
    .own 0 (.compute (.primitive key% "group") (.function key% "group.generator" ⟨[], []⟩ [])),
    .own 0 (.compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [1, 0])),
    .own 0 (.compute .bytes (.project 5 1)),
    .perform 0 (.primitive key% "field") (.declared key% "message.challenge") ⟨[], []⟩ [1, 0],
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 6])),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [5, 0])),
    .own 0 (.compute (.tuple [.primitive key% "group", .primitive key% "field"]) (.tuple [4, 0])),
    .send 0 (.tuple [.primitive key% "group", .primitive key% "field"]) 0,
    .tell 0 [] [11, 0],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Signing` with everything that it calls. -/
def Signing.linked : ResolvedDescription :=
  .mk Signing.description 0 [] [] [(check_signature.linked, [])] [] []

/-- The relation `KeyPair` of `Signing`. -/
def KeyPair.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [
      ⟨key% "group.scale", ⟨0, []⟩, [.primitive key% "field", .primitive key% "group"],
        .primitive key% "group", false, false⟩,
      ⟨key% "group.generator", ⟨0, []⟩, [], .primitive key% "group", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.tuple [.primitive key% "group", .bytes], .primitive key% "field"], .bool,
    ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "group") (.project 1 0),
    .compute (.primitive key% "group") (.function key% "group.generator" ⟨[], []⟩ []),
    .compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [2, 0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "group"]⟩ [2, 0])] 0

/-- `KeyPair` with everything that it calls. -/
def KeyPair.linked : Resolved := .mk KeyPair.code 0 [] [] [] []

end

end QuodSchemes.Schnorr
