module

public import Quod.Description.Scheme

/-!
# The data of the text `equal_logarithm`

`just data` writes this module from `equal_logarithm.quod`, the text beside it, and nothing here is
written by hand. A test says that the text gives these values.
-/

namespace QuodSchemes.EqualLogarithm

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `equal_logarithm.quod`. -/
def fileDigest : Nat := 0xee4128f31bd77f5b2873ee9467f55abd433ea0a48bbfc6b36a3d099e939debae

/-- What the units in use declare. -/
def equal_logarithm.vocabulary : Vocabulary where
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

/-- The definition `check(claim, commitment, c, z)`. -/
def check.code : Def where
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
  signature := ⟨0, [.tuple [.primitive key% "group", .primitive key% "group",
    .primitive key% "group", .primitive key% "group"],
    .tuple [.primitive key% "group", .primitive key% "group"], .primitive key% "field",
    .primitive key% "field"], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "group") (.project 2 0),
    .compute (.primitive key% "group") (.project 3 1),
    .compute (.primitive key% "group") (.project 5 0),
    .compute (.primitive key% "group") (.project 6 1),
    .compute (.primitive key% "group") (.project 7 2),
    .compute (.primitive key% "group") (.project 8 3),
    .compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [6, 3]),
    .compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [8, 2]),
    .compute (.primitive key% "group") (.function key% "group.add" ⟨[], []⟩ [7, 0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "group"]⟩ [2, 0]),
    .compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [10, 6]),
    .compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [12, 5]),
    .compute (.primitive key% "group") (.function key% "group.add" ⟨[], []⟩ [10, 0]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "group"]⟩ [2, 0]),
    .compute .bool (.function key% "bool.and" ⟨[], []⟩ [4, 0])] 0

/-- `check` with everything that it calls. -/
def check.linked : Resolved := .mk check.code 0 [] [] [] []

/-- The protocol `Exchange(claim, x)` of the roles `P`, `V`. -/
def Exchange.description : Description where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [
      ⟨key% "field.add", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "field.mul", ⟨0, []⟩, [.primitive key% "field", .primitive key% "field"],
        .primitive key% "field", false, false⟩,
      ⟨key% "group.scale", ⟨0, []⟩, [.primitive key% "field", .primitive key% "group"],
        .primitive key% "group", false, false⟩],
    operations := [],
    kinds := [] }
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
    claim := .tuple [.primitive key% "group", .primitive key% "group", .primitive key% "group",
      .primitive key% "group"],
    output := .tuple [],
    transcript := .tuple [.tuple [.primitive key% "group", .primitive key% "group"],
      .primitive key% "field", .primitive key% "field"],
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .perform 0 (.primitive key% "field") (.declared key% "sample") ⟨[], [.primitive key% "field"]⟩
      [],
    .own 0 (.compute (.primitive key% "group") (.project 3 0)),
    .own 0 (.compute (.primitive key% "group") (.project 4 1)),
    .own 0 (.compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [2, 1])),
    .own 0 (.compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [3, 1])),
    .own 0 (.compute (.tuple [.primitive key% "group", .primitive key% "group"]) (.tuple [1, 0])),
    .send 0 (.tuple [.primitive key% "group", .primitive key% "group"]) 0,
    .coin 1 (.primitive key% "field"),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.mul" ⟨[], []⟩ [0, 9])),
    .own 0 (.compute (.primitive key% "field") (.function key% "field.add" ⟨[], []⟩ [8, 0])),
    .send 0 (.primitive key% "field") 0,
    .tell 0 [] [13, 4, 3, 0],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Exchange` with everything that it calls. -/
def Exchange.linked : ResolvedDescription :=
  .mk Exchange.description 0 [] [] [(check.linked, [])] [] []

/-- The relation `SameLogarithm` of `Exchange`. -/
def SameLogarithm.code : Def where
  vocabulary := {
    types := [⟨key% "field", true⟩, ⟨key% "group", false⟩],
    functions := [
      ⟨key% "group.scale", ⟨0, []⟩, [.primitive key% "field", .primitive key% "group"],
        .primitive key% "group", false, false⟩],
    operations := [],
    kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.tuple [.primitive key% "group", .primitive key% "group",
    .primitive key% "group", .primitive key% "group"], .primitive key% "field"], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute (.primitive key% "group") (.project 1 0),
    .compute (.primitive key% "group") (.project 2 1),
    .compute (.primitive key% "group") (.project 3 2),
    .compute (.primitive key% "group") (.project 4 3),
    .compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [4, 3]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "group"]⟩ [2, 0]),
    .compute (.primitive key% "group") (.function key% "group.scale" ⟨[], []⟩ [6, 4]),
    .compute .bool (.function key% "data.eq" ⟨[], [.primitive key% "group"]⟩ [3, 0]),
    .compute .bool (.function key% "bool.and" ⟨[], []⟩ [2, 0])] 0

/-- `SameLogarithm` with everything that it calls. -/
def SameLogarithm.linked : Resolved := .mk SameLogarithm.code 0 [] [] [] []

/-- The stages of the scheme `Line`, the last of `Exchange`. -/
def Line.stages : List ResolvedDescription := [Exchange.linked]

/-- The relation of the scheme `Line`, `SameLogarithm`. -/
def Line.relation : Resolved := SameLogarithm.linked

/-- What is chosen of the deployment of the scheme `Line`. -/
def Line.choices : DeploymentChoices where
  format := 0
  carrier := .line [5] ⟨key% "line", ⟨key% "transport", 1⟩, [64], [.named key% "sha2-256.mgf1"]⟩
  commitments := []
  uses := [⟨key% "group", ⟨key% "prime_group", 1⟩,
    [1044388881413152506691752710716624382579964249047383780384233483283953907971554689184170579166539704691881019663837197140217361114146723078754834534656525633291113589407344556549098480068936786803379598338380727584910447181760835031087865574739054269862991188086426315733975412403341350893958972471328686818897447338272969090785338864136357985009498814361294184808657222507496189134901203984222936798535022400887557924141331647441277803114005771934064661840757388048423681387301597921000504512037831382695616106445374893019338757864722828943155987067429237178869178362427412950018773816785882476003377634946256910625070454012083019739874046161938071766711206188456456422552198463055650423588614853212156140918949139266942663425865731087487980072199602233453673626354218126816061494335260105761685449844035456773787117986627637510389838832758435505322105493967251891704386807025428359190427344117527722735840785697845796078258916839316656892260807924850940146012000852837056980065585951088508317366888890096122256101316819838659149307146144288550674519425150908416372321113441906993219845413558226926998460573448662430704949779283368430321708408068617230093762499580082551951725356469116663021459092921540839415290073411192548510138367,
      115792089237316195423570985008687907853269984665640564039457584007913129639747, 512, 32], []⟩]

/-- The goals of the scheme `Line`. -/
def Line.goals : List (Goal Resolved) := [
  {
    property := key% "soundness",
    construction := .none,
    reductions := [],
    error := .mul (.add (.count key% "line.queries") (.ratio (.literal 1) (.literal 1))) (.mul
      (.ratio (.add (.pow (.literal 2) (.literal 256)) (.literal 1))
        (.pow (.literal 2) (.literal 256))) (.ratio (.literal 1) (.literal
          115792089237316195423570985008687907853269984665640564039457584007913129639747))) },
  {
    property := key% "completeness",
    construction := .none,
    reductions := [],
    error := .ratio (.literal 0) (.literal 1) }]

/-- The scheme `Line`. -/
def Line.scheme : Scheme where
  stages := Line.stages
  relation := Line.relation
  choices := Line.choices
  numbers := []
  goals := Line.goals

end

end QuodSchemes.EqualLogarithm
