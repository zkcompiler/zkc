module

public import Quod.Description.Scheme

/-!
# The data of the text `repeated_round`

`just data` writes this module from `repeated_round.quod`, the text beside it, and nothing here is
written by hand. A test says that the text gives these values.
-/

namespace QuodSchemes.RepeatedRound

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `repeated_round.quod`. -/
def fileDigest : Nat := 0xa0f6e50c19cda9ffae710f7e682c88db48d5f429f2e7eb9eba56aebf2be0b74a

/-- What the units in use declare. -/
def repeated_round.vocabulary : Vocabulary where
  types := []
  functions := []
  operations := []
  kinds := []

/-- The definition `passes<top>(claim, said, drawn)`. -/
def passes.code : Def where
  vocabulary := repeated_round.vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.bool, .bounded (.add (.parameter 0) (.literal 1)),
    .bounded (.add (.parameter 0) (.literal 1))], .bool, ⟨[], []⟩⟩
  body := .mk [
    .branch .bool .boolean 2 [
      .mk [
        .compute .bytes (.function key% "format.write"
          ⟨[.literal 0], [.bounded (.add (.parameter 0) (.literal 1))]⟩ [1]),
        .compute .bytes (.function key% "format.write"
          ⟨[.literal 0], [.bounded (.add (.parameter 0) (.literal 1))]⟩ [1]),
        .compute .bool (.function key% "data.eq" ⟨[], [.bytes]⟩ [1, 0])] 0,
      .mk [.compute .bool (.boolean true)] 0]] 0

/-- `passes` with everything that it calls. -/
def passes.linked : Resolved := .mk passes.code 0 [] [] [] []

/-- The definition `holds(claim)`. -/
def holds.code : Def where
  vocabulary := repeated_round.vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool], .bool, ⟨[], []⟩⟩
  body := .mk [] 0

/-- `holds` with everything that it calls. -/
def holds.linked : Resolved := .mk holds.code 0 [] [] [] []

/-- The protocol `Round<top>(claim, guess)` of the roles `P`, `V`. -/
def Round.description : Description where
  vocabulary := repeated_round.vocabulary
  families := []
  interfaces := []
  slots := [passes.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 1,
    roles := [
      ⟨false, .bounded (.add (.parameter 0) (.literal 1)), .tuple [], ⟨[], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .bool,
    output := .bool,
    transcript := .tuple
      [.bounded (.add (.parameter 0) (.literal 1)), .bounded (.add (.parameter 0) (.literal 1))],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .send 0 (.bounded (.add (.parameter 0) (.literal 1))) 1,
    .coin 1 (.bounded (.add (.parameter 0) (.literal 1))),
    .shared (.call .bool 0 [.parameter 0] [4, 1, 0]),
    .shared (.compute (.tuple []) (.tuple []))] [1, 0, 0]

/-- `Round` with everything that it calls. -/
def Round.linked : ResolvedDescription := .mk Round.description 0 [] [] [(passes.linked, [])] [] []

/-- The protocol `Repeated<count, top>(claim, guess)` of the roles `P`, `V`. -/
def Repeated.description : Description where
  vocabulary := repeated_round.vocabulary
  families := []
  interfaces := []
  slots := [holds.code.signature]
  packages := []
  protocols := [Round.description.signature]
  signature := {
    naturals := 2,
    roles := [
      ⟨false, .bounded (.add (.parameter 1) (.literal 1)), .tuple [], ⟨[], []⟩,
        [.fixed (.declared key% "send")], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .bool,
    output := .tuple [],
    transcript := .tuple [.sequence (.tuple [.tuple
      [.bounded (.add (.parameter 1) (.literal 1)), .bounded (.add (.parameter 1) (.literal 1))]])
      (.parameter 0)],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .loop (.parameter 0) [⟨.everyone, .bool, 2⟩] [] (.mk [
      .invoke 0 [.parameter 1] [0, 1] 0 [2, 1] .bool [.tuple [], .tuple []] (.tuple
        [.bounded (.add (.parameter 1) (.literal 1)), .bounded (.add (.parameter 1) (.literal 1))])]
      [2]),
    .tell 0 [] [1],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Repeated` with everything that it calls. -/
def Repeated.linked : ResolvedDescription :=
  .mk Repeated.description 0 [] [] [(holds.linked, [])] [] [(Round.linked, [])]

/-- The relation `Valid` of `Repeated`. -/
def Valid.code : Def where
  vocabulary := repeated_round.vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [.bool, .bounded (.add (.parameter 1) (.literal 1))], .bool, ⟨[], []⟩⟩
  body := .mk [] 1

/-- `Valid` with everything that it calls. -/
def Valid.linked : Resolved := .mk Valid.code 0 [] [] [] []

/-- The stages of the scheme `Rounds<count, top>`, the last of `Repeated`. -/
def Rounds.stages : List ResolvedDescription := [Repeated.linked]

/-- The relation of the scheme `Rounds<count, top>`, `Valid`. -/
def Rounds.relation : Resolved := Valid.linked

/-- What is chosen of the deployment of the scheme `Rounds<count, top>`. -/
def Rounds.choices : DeploymentChoices where
  format := 0
  carrier := .line [2] ⟨key% "line", ⟨key% "transport", 1⟩, [1], [.named key% "sha2-256.mgf1"]⟩
  commitments := []
  uses := []

/-- The goals of the scheme `Rounds<count, top>`. -/
def Rounds.goals : List (Goal Resolved) := [
  {
    property := key% "soundness",
    construction := .none,
    reductions := [],
    error := .mul (.add (.count key% "line.queries") (.ratio (.parameter 0) (.literal 1))) (.mul
      (.ratio (.literal 17) (.literal 16))
      (.ratio (.literal 1) (.add (.parameter 1) (.literal 1)))) },
  {
    property := key% "completeness",
    construction := .none,
    reductions := [],
    error := .ratio (.literal 0) (.literal 1) }]

/-- The scheme `Rounds<count, top>`. -/
def Rounds.scheme : Scheme where
  stages := Rounds.stages
  relation := Rounds.relation
  choices := Rounds.choices
  numbers := []
  goals := Rounds.goals

end

end QuodSchemes.RepeatedRound
