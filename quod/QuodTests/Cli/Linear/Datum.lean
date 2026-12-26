module

public import Quod.Datum.Deployment
public import Quod.Datum.Scheme
public import Quod.Description.Linked

/-!
# The data of the text `linear`

`just data` writes this module from `linear.quod`, the text beside it, and nothing here is written
by hand. A test says that the text gives these values.
-/

namespace QuodTests.Cli.Linear

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `linear.quod`. -/
def fileDigest : Nat := 0x681afc3920c47758b6218bd923daeca0504ab91e5d0ba4f63ab90699aa9d7903

/-- What the units in use declare. -/
def linear.vocabulary : Vocabulary where
  types := [⟨key% "field", true⟩]
  functions := [
    ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩,
    ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
      .primitive key% "field", false, false⟩]
  operations := []
  kinds := []

/-- The definition `check(claim, sent, c, z)`. -/
def check.code : Def where
  vocabulary := linear.vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.tuple [.primitive key% "field", .primitive key% "field"],
    .primitive key% "field", .primitive key% "field", .primitive key% "field"], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "field") (.project 3 0),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [1, 0]),
    .compute (.primitive key% "field") (.project 5 1),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [4, 0]),
    .compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [6, 0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [3, 0])] 0

/-- `check` with everything that it calls. -/
def check.linked : Resolved := .mk check.code 0 [] [] [] []

/-- The protocol `Linear(claim, x)` of the roles `P`, `V`. -/
def Linear.description : Description where
  vocabulary := linear.vocabulary
  families := []
  interfaces := []
  slots := [check.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .primitive key% "field", .tuple [], ⟨[.declared key% "sample"], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .tuple [.primitive key% "field", .primitive key% "field"],
    output := .tuple [],
    transcript := .tuple
      [.primitive key% "field", .primitive key% "field", .primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .perform 0 (.primitive key% "field") (.declared key% "sample") ⟨[], [.primitive key% "field"]⟩
      [],
    .own 0 (.compute (.primitive key% "field") (.project 3 0)),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [1, 0])),
    .send 0 (.primitive key% "field") 0,
    .coin 1 (.primitive key% "field"),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 6])),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [5, 0])),
    .send 0 (.primitive key% "field") 0,
    .tell 0 [] [10, 4, 3, 0],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Linear` with everything that it calls. -/
def Linear.linked : ResolvedDescription := .mk Linear.description 0 [] [] [(check.linked, [])] [] []

/-- The relation `Known` of `Linear`. -/
def Known.code : Def where
  vocabulary := linear.vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0,
    [.tuple [.primitive key% "field", .primitive key% "field"], .primitive key% "field"], .bool,
    ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "field") (.project 1 0),
    .compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [1, 0]),
    .compute (.primitive key% "field") (.project 3 1),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "field"]⟩ [1, 0])] 0

/-- `Known` with everything that it calls. -/
def Known.linked : Resolved := .mk Known.code 0 [] [] [] []

/-- The stages of the scheme `Proof`, the last of `Linear`. -/
def Proof.stages : List ResolvedDescription := [Linear.linked]

/-- The relation of the scheme `Proof`, `Known`. -/
def Proof.relation : Resolved := Known.linked

/-- What is chosen of the deployment of the scheme `Proof`. -/
def Proof.choices : DeploymentChoices where
  format := 0
  carrier := .line [108, 105, 110, 101, 97, 114]
    ⟨key% "line", ⟨key% "transport", 1⟩, [8], [.named key% "sha2-256.mgf1"]⟩
  commitments := []
  uses := []

/-- The goals of the scheme `Proof`. -/
def Proof.goals : List (Goal Resolved) := [
  {
    property := key% "soundness",
    construction := .none,
    reductions := [],
    error := .mul (.add (.count key% "line.queries") (.ratio (.literal 1) (.literal 1)))
      (.ratio (.literal 1) (.pow (.literal 2) (.literal 31))) },
  {
    property := key% "completeness",
    construction := .none,
    reductions := [],
    error := .ratio (.literal 0) (.literal 1) }]

end

end QuodTests.Cli.Linear
