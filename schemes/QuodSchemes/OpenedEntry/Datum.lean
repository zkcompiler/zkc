module

public import Quod.Description.Scheme

/-!
# The data of the text `opened_entry`

`just data` writes this module from `opened_entry.quod`, the text beside it, and nothing here is
written by hand. A test says that the text gives these values.
-/

namespace QuodSchemes.OpenedEntry

open Quod.Datum

@[expose] public section

/-- The SHA-256 of the file `opened_entry.quod`. -/
def fileDigest : Nat := 0x7d2526c8da86402cdbf019e45c05a089788b9553b882c5000d448eaa27a83634

/-- The kind of oracle message `entries`, which `sequence::item` reads. -/
def entries.kind : KindDecl := ⟨key% "entries", ⟨0, []⟩, .sequence .nat (.literal 4),
  .bounded (.literal 4), .nat, key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩

/-- What the units in use declare, and the kinds of the text. -/
def opened_entry.vocabulary : Vocabulary where
  types := []
  functions := []
  operations := []
  kinds := [
    ⟨key% "entries", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat,
      key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩]

/-- The definition `accepts(vector, first, second, target, claim)`. -/
def accepts.code : Def where
  vocabulary := opened_entry.vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.handle key% "entries" [] [], .bounded (.literal 4), .bounded (.literal 4),
    .bounded (.literal 340282366920938463463374607431768211456), .bool], .bool,
    ⟨[.ofKind key% "entries" .query], []⟩⟩
  body := .mk [
    .compute (.bounded (.literal 8))
      (.function key% "bounded.add" ⟨[.literal 4, .literal 4], []⟩ [3, 2]),
    .compute (.tuple [.bounded (.literal 2), .bounded (.literal 4)])
      (.function key% "bounded.split" ⟨[.literal 2, .literal 4], []⟩ [0]),
    .compute (.bounded (.literal 4)) (.project 0 1),
    .op .nat (.ofKind key% "entries" .query) ⟨[], []⟩ [7, 0],
    .compute .bool
      (.function key% "bounded.is" ⟨[.literal 340282366920938463463374607431768211456], []⟩ [0, 5]),
    .branch .bool .boolean 0 [
      .mk [
        .branch .bool .boolean 5 [
          .mk [] 0,
          .mk [
            .compute .nat (.natural (.literal 0)),
            .compute .bool (.function key% "data.eq" ⟨[], [.nat]⟩ [2, 0])] 0]] 0,
      .mk [] 0]] 0

/-- `accepts` with everything that it calls. -/
def accepts.linked : Resolved := .mk accepts.code 0 [] [] [] []

/-- The protocol `Opening(claim, values)` of the roles `P`, `V`. -/
def Opening.description : Description where
  vocabulary := opened_entry.vocabulary
  families := []
  interfaces := []
  slots := [accepts.code.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0,
    roles := [
      ⟨false, .sequence .nat (.literal 4), .tuple [], ⟨[], []⟩,
        [.fixed (.ofKind key% "entries" .send)], []⟩,
      ⟨true, .tuple [], .tuple [], ⟨[], []⟩, [.fixed (.declared key% "coin")], []⟩],
    claim := .bool,
    output := .tuple [],
    transcript := .tuple [.handle key% "entries" [] [], .bounded (.literal 4),
      .bounded (.literal 4), .bounded (.literal 340282366920938463463374607431768211456)],
    decisionInterface := ⟨[.ofKind key% "entries" .query], []⟩ }
  body := .mk [
    .sendOracle 0 key% "entries" ⟨[], []⟩ 1,
    .coin 1 (.bounded (.literal 4)),
    .coin 1 (.bounded (.literal 4)),
    .coin 1 (.bounded (.literal 340282366920938463463374607431768211456)),
    .tell 0 [] [3, 2, 1, 0, 6],
    .shared (.compute (.tuple []) (.tuple []))] [0, 0, 0]

/-- `Opening` with everything that it calls. -/
def Opening.linked : ResolvedDescription :=
  .mk Opening.description 0 [] [] [(accepts.linked, [])] [] []

/-- The relation `Zero` of `Opening`. -/
def Zero.code : Def where
  vocabulary := { types := [], functions := [], operations := [], kinds := [] }
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .sequence .nat (.literal 4)], .bool, ⟨[], []⟩⟩
  body := .mk [
    .compute .nat (.natural (.literal 0)),
    .compute .nat (.function key% "sequence.get" ⟨[.literal 0, .literal 3], [.nat]⟩ [1]),
    .compute .bool (.function key% "data.eq" ⟨[], [.nat]⟩ [0, 1]),
    .branch .bool .boolean 0 [
      .mk [] 0,
      .mk [
        .compute .nat (.function key% "sequence.get" ⟨[.literal 1, .literal 2], [.nat]⟩ [3]),
        .compute .bool (.function key% "data.eq" ⟨[], [.nat]⟩ [0, 3]),
        .branch .bool .boolean 0 [
          .mk [] 0,
          .mk [
            .compute .nat (.function key% "sequence.get" ⟨[.literal 2, .literal 1], [.nat]⟩ [5]),
            .compute .bool (.function key% "data.eq" ⟨[], [.nat]⟩ [0, 5]),
            .branch .bool .boolean 0 [
              .mk [] 0,
              .mk [
                .compute .nat
                  (.function key% "sequence.get" ⟨[.literal 3, .literal 0], [.nat]⟩ [7]),
                .compute .bool (.function key% "data.eq" ⟨[], [.nat]⟩ [0, 7])] 0]] 0]] 0],
    .branch .bool .boolean 5 [.mk [.compute .bool (.boolean false)] 0, .mk [] 0]] 0

/-- `Zero` with everything that it calls. -/
def Zero.linked : Resolved := .mk Zero.code 0 [] [] [] []

/-- The stages of the scheme `Entry`, the last of `Opening`. -/
def Entry.stages : List ResolvedDescription := [Opening.linked]

/-- The relation of the scheme `Entry`, `Zero`. -/
def Entry.relation : Resolved := Zero.linked

/-- What is chosen of the deployment of the scheme `Entry`. -/
def Entry.choices : DeploymentChoices where
  format := 0
  carrier := .line [3] ⟨key% "line", ⟨key% "transport", 1⟩, [32], [.named key% "sha2-256.mgf1"]⟩
  commitments := [⟨⟨key% "entries", ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4),
    .nat, key% "sequence.item", ⟨[.literal 4], [.nat]⟩⟩, ⟨key% "tree", 1⟩, [32],
    [.named key% "sha2-256.mgf1"]⟩]
  uses := []

/-- The goals of the scheme `Entry`. -/
def Entry.goals : List (Goal Resolved) := [
  {
    property := key% "soundness",
    construction := .none,
    reductions := [],
    error := .add (.mul (.add (.count key% "line.queries") (.ratio (.literal 4) (.literal 1))) (.mul
      (.ratio (.pow (.add (.pow (.literal 2) (.literal 128)) (.literal 1)) (.literal 3))
        (.pow (.literal 2) (.literal 384)))
      (.ratio (.literal 1) (.pow (.literal 2) (.literal 128))))) (.mul (.mul
        (.add (.count key% "entries.queries") (.ratio (.literal 6) (.literal 1))) (.add (.mul
          (.ratio (.literal 3) (.literal 1))
          (.add (.count key% "entries.queries") (.ratio (.literal 6) (.literal 1)))) (.add
            (.mul (.count key% "line.queries") (.ratio (.literal 2) (.literal 1)))
            (.ratio (.literal 2) (.literal 1)))))
        (.ratio (.literal 1) (.pow (.literal 2) (.literal 256)))) },
  {
    property := key% "completeness",
    construction := .none,
    reductions := [],
    error := .ratio (.literal 0) (.literal 1) }]

/-- The scheme `Entry`. -/
def Entry.scheme : Scheme where
  stages := Entry.stages
  relation := Entry.relation
  choices := Entry.choices
  numbers := []
  goals := Entry.goals

end

end QuodSchemes.OpenedEntry
