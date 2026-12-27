module

public meta import QuodTests.Codec.Forms
public meta import QuodTests.Support.Printed

/-!
# Every form of the data, printed and read again

Lean reads in the printed source of a value the value itself, for values that together hold every
constructor and every structure of code in hand, of protocols, of goals and of deployments. The two
are compared by the text that Lean derives from the declarations of the data, so a printer that
exchanges two parts, or leaves one out, is found.
-/

namespace QuodTests.Printer.Forms

open Quod.Datum QuodTests.Codec QuodTests.Codec.Forms

public meta section

deriving instance Repr for Announcement, Role, Holders, Bound, Carried, Action
deriving instance Repr for Step, Protocol
deriving instance Repr for DescriptionSignature
deriving instance Repr for Description
deriving instance Repr for ResolvedDescription
deriving instance Repr for Number, Error, Count
deriving instance Repr for Constructed
deriving instance Repr for Reduction
deriving instance Repr for Goal
deriving instance Repr for UnitName
deriving instance Repr for Implementation
deriving instance Repr for UnitUse
deriving instance Repr for CommitmentUse
deriving instance Repr for Carrier
deriving instance Repr for DeploymentChoices

/-! ## Code in hand -/

def codes : List Resolved := programs.map (·.2)

#guard words (printed% codes) == words codes

/-! ## Protocols -/

def value : Action := .compute .nat (.natural (.literal 0))

/-- Every step, and in the arms and the loop some again. -/
def steps : List Step := [
  .own 0 value,
  .own 1 (.call .bool 2 [two, scaled] [3, 4]),
  .perform 2 .bytes (.declared leaf) statics [5, 6],
  .shared (.compute (.tuple []) (.tuple [])),
  .send 0 .nat 7,
  .sendTo 1 2 .bool 8,
  .sendOracle 3 node statics 9,
  .coin 4 .bytes,
  .tell 5 [two] [6, 7],
  .branch .everyone .boolean 8 [⟨.everyone, .nat⟩, ⟨.roles [0, 1], .bool⟩]
    [.mk [.coin 0 .nat] [1, 2], .mk [] []],
  .branch (.roles [2]) .variant 9 [] [],
  .loop scaled [⟨.everyone, .bool, 1⟩, ⟨.roles [0], .nat, 2⟩] [3, 4] (.mk [.send 5 .bool 6] [7]),
  .invoke 1 [two] [2, 3] 4 [5, 6] .bool [.nat, .bytes] (.tuple [.bool])]

def signature : DescriptionSignature where
  naturals := 2
  roles := [
    ⟨false, .nat, .bytes, ⟨[.declared leaf], [.direct 0]⟩,
      [.fixed (.ofKind node .send), .sends 1], [2, 3]⟩,
    ⟨true, .bool, .tuple [], ⟨[], []⟩, [], []⟩]
  claim := .bool
  output := .nat
  transcript := .bytes
  decisionInterface := ⟨[.declared node], [.hear 0]⟩

def description (protocols : List DescriptionSignature) (steps : List Step) : Description where
  toHeader := emptyHeader
  protocols := protocols
  signature := signature
  body := .mk steps [0, 1, 2]

/-- A protocol in hand that calls another, a definition and a package. -/
def protocol : ResolvedDescription :=
  .mk (description [signature] steps) 1 [.nat] [[.declared leaf], []] [(least, [two])]
    [(package [], [scaled])] [(.mk (description [] []) 0 [] [] [] [] [], [two, scaled])]

#guard words (printed% protocol) == words protocol

/-! ## Goals and deployments -/

def error : Error :=
  .add (.mul (.ratio (.parameter 0) (.literal 3)) (.count leaf)) (.squareRoot (.advantage 2))

def count : Count := .add (.mul (.natural (.index 1)) (.queries leaf)) (.queries node)

def goals : List (Goal Resolved) := [
  ⟨leaf, some ⟨node, least, count, .natural (.literal 4)⟩,
    [⟨⟨leaf, least, .queries leaf, count⟩, node, [(leaf, count), (node, .queries node)]⟩], error⟩,
  ⟨node, none, [], .advantage 0⟩]

#guard words (printed% goals) == words goals

def numbers : List Number := [
  .values (.sequence (.primitive leaf) (.parameter 0)), .setting node 3]

#guard words (printed% numbers) == words numbers

def use : UnitUse := ⟨leaf, ⟨node, 3⟩, [1, 2], [.named leaf, .named node]⟩

def other : UnitUse := ⟨node, ⟨leaf, 4⟩, [], []⟩

/-- A kind that takes a type, and one at another key that takes nothing. -/
def kind : KindDecl :=
  ⟨node, ⟨1, [.data]⟩, .bytes, .nat, .bool, key% "tree.entry", statics⟩

def plainKind : KindDecl := ⟨leaf, ⟨0, []⟩, .nat, .bool, .bytes, node, ⟨[], []⟩⟩

def commitment : CommitmentUse := ⟨kind, ⟨leaf, 5⟩, [3, 4], [.named node, .named leaf]⟩

def choices : List DeploymentChoices := [
  ⟨0, .line [0, 128, 255] use, [commitment, ⟨plainKind, ⟨node, 6⟩, [], []⟩], [other, use]⟩,
  ⟨1, .transcript, [], []⟩, ⟨2, .channel, [⟨plainKind, ⟨leaf, 7⟩, [8], []⟩], []⟩]

#guard words (printed% choices) == words choices

/-! ## No form is left out -/

/-- The constructors of these types that no value above holds. -/
def unheldHere : List String :=
  let held := wordsOf protocol ++ wordsOf goals ++ wordsOf numbers ++ wordsOf choices ++
    programs.flatMap (wordsOf ·.2)
  let forms := forms_of% ResolvedDescription ++ forms_of% Goal ++ forms_of% Number ++
    forms_of% DeploymentChoices
  (forms.map fun form => (form.splitOn " ").head!).filter fun form =>
    form.contains '.' && !held.contains form

#guard unheldHere == []

end

end QuodTests.Printer.Forms
