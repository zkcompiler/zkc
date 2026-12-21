module

import QuodLibrary.Tree.Datum
import Quod.Datum.Check.Code

/-! The declarations of the tree's unit and the check of a path pass the checks of the compiler,
at a width of one byte and of thirty-two, and at a Boolean leaf and a leaf of bytes.

The controls: the check with an interface that does not name the hash of a node, or with a
round that asks the node with one child, is refused.

Where the checks give a handle: a function of a vocabulary that gives a handle is refused, and
so is a receipt of a kind whose body replies a name in place of the handle. A body that replies
a handle is checked where it has the handle from an operation of its kind that replies one, the
receipt or a send, performed outward through the interface it uses, and refused where the
interface does not give it that operation. -/

namespace QuodLibraryTests.Tree.Datum

open Quod.Datum QuodLibrary.Tree

example : (vocabulary 1).check = .ok () := by decide +kernel
example : (vocabulary 32).check = .ok () := by decide +kernel
example : (pathCheck 0 1).check = .ok () := by decide +kernel
example : (pathCheck 0 32).check = .ok () := by decide +kernel

-- The check of a path in hand, at a Boolean leaf and at a leaf of bytes.
example : (pathCheckAt 0 1 .bool).checked (vocabulary 1) = true := by decide +kernel
example : (pathCheckAt 0 1 .bytes).checked (vocabulary 1) = true := by decide +kernel

-- Refused: the interface leaves out the hash of a node that the climb asks.
example : ({ pathCheck 0 1 with
    signature := { (pathCheck 0 1).signature with
      interface := ⟨[(leafHash 1).key], []⟩ } } : Def).check ≠ .ok () := by decide +kernel

-- The body of the check, written with binders, is this code at positions: the sibling and the
-- side of a round of the climb are its two items, behind the digest computed, and the root is
-- the eleventh value back at the comparison.
example : (pathCheck 0 1).body = .mk [
    .compute .nat (.project 0 0),
    .compute (.variant [Core.unit, placeType depthSize])
      (.function Core.boundedOf.key ⟨[Size.two depthSize], []⟩ [0]),
    .branch .bool .variant 0 [
      .mk [.compute .bool (.boolean false)] 0,
      .mk [
        .compute leafType (.project 3 1),
        .compute (siblingsType 1 depthSize) (.project 4 2),
        .compute (sidesType depthSize) (.function Core.boundedBits.key ⟨[depthSize], []⟩ [2]),
        .compute .bytes (.function Core.formatWrite.key ⟨[.literal 0], [leafType]⟩ [2]),
        .op (digest 1) (leafHash 1).key noStatics [0],
        .loop (.tuple [digest 1, .sequence Core.unit depthSize]) depthSize (digest 1) 0
          [3, 2] Core.unit (.mk [
            .branch (digest 1) .boolean 1 [
              .mk [.op (digest 1) (nodeHash 1).key noStatics [0, 2]] 0,
              .mk [.op (digest 1) (nodeHash 1).key noStatics [2, 0]] 0],
            .compute Core.unit (.tuple []),
            .compute (climbItem 1) (.tuple [1, 0])] 0),
        .compute (digest 1) (.project 0 0),
        .compute .bool (.function Core.dataEq.key ⟨[], [digest 1]⟩ [0, 11])] 0]] 0 := rfl

-- Refused: a round that asks the hash of a node at one child.
example : ({ pathCheck 0 1 with
    body := .mk [
      .compute .nat (.project 0 0),
      .compute (.variant [Core.unit, placeType depthSize])
        (.function Core.boundedOf.key ⟨[Size.two depthSize], []⟩ [0]),
      .branch .bool .variant 0 [
        .mk [.compute .bool (.boolean false)] 0,
        .mk [
          .compute leafType (.project 3 1),
          .compute (siblingsType 1 depthSize) (.project 4 2),
          .compute (sidesType depthSize)
            (.function Core.boundedBits.key ⟨[depthSize], []⟩ [2]),
          .compute .bytes (.function Core.formatWrite.key ⟨[.literal 0], [leafType]⟩ [2]),
          .op (digest 1) (leafHash 1).key noStatics [0],
          .loop (.tuple [digest 1, .sequence Core.unit depthSize]) depthSize (digest 1) 0
            [3, 2] Core.unit (.mk [
              .op (digest 1) (nodeHash 1).key noStatics [2],
              .compute Core.unit (.tuple []),
              .compute (climbItem 1) (.tuple [1, 0])] 0),
          .compute (digest 1) (.project 0 0),
          .compute .bool (.function Core.dataEq.key ⟨[], [digest 1]⟩ [0, 11])] 0]] 0 } :
      Def).check ≠ .ok () := by decide +kernel

/-! ## Where the checks give a handle -/

/-- A kind of oracle message: a vector of a length, asked at a position below the length. -/
def vector : KindDecl where
  key := key% "vector"
  statics := ⟨1, [.data]⟩
  payload := .sequence (.parameter 0 []) (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .parameter 0 []
  read := Core.sequenceItem.key
  readArgs := ⟨[.parameter 0], [.parameter 0 []]⟩

/-- A handle of the kind at the static arguments in scope. -/
def handle : Ty := .handle vector.key [.parameter 0] [.parameter 0 []]

/-- The unit's vocabulary with the kind. -/
def withKind : Vocabulary := { vocabulary 1 with kinds := [vector] }

example : withKind.check = .ok () := by decide +kernel

-- Refused: a function of the unit from a name to a handle of the kind.
example : ({ withKind with
    functions := [⟨key% "tree.handle", ⟨1, [⟨0, .data⟩]⟩, [.nat], handle, false, false⟩] } :
      Vocabulary).check = .error (.type "function") := by decide +kernel

/-- A package that provides the receipt of the kind, whose state counts the roots heard and
whose body would reply the count in place of the handle. -/
def namedReceipt (body : Body) (uses : Interface := ⟨[], []⟩) : Package where
  vocabulary := withKind
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := .nat
  uses := uses
  operations := [(.ofKind vector.key .receive, body)]

-- Refused: the reply is a name, not a handle.
example : (namedReceipt (.mk [.compute (.tuple [.nat, .nat]) (.tuple [0, 0])] 0)).check =
    .error (.type "reply") := by decide +kernel

-- A body that replies the handle of a receipt that it performs itself is checked: it passes
-- the receipt outward.
example : (namedReceipt (.mk [
      .op handle (.ofKind vector.key .receive) ⟨[.parameter 0], [.parameter 0 []]⟩ [],
      .compute (.tuple [.nat, handle]) (.tuple [1, 0])] 0)
    ⟨[.ofKind vector.key .receive], []⟩).check = .ok () := by decide +kernel

/-- A kind with no static parameter: two naturals, asked at a position below two. -/
def pair : KindDecl where
  key := key% "pair"
  statics := ⟨0, []⟩
  payload := .sequence .nat (.literal 2)
  index := .bounded (.literal 2)
  answer := .nat
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 2], [.nat]⟩

/-- A handle of that kind. -/
def pairHandle : Ty := .handle pair.key [] []

/-- A package that provides the receipt of that kind with a body. -/
def pairReceipt (body : Body) (uses : Interface) : Package :=
  { namedReceipt body uses with
    vocabulary := { vocabulary 1 with kinds := [pair] }
    operations := [(.ofKind pair.key .receive, body)] }

-- A body that sends a payload of its own and replies the handle of the send is checked too:
-- the handle names what it sent, not what was heard.
example : (pairReceipt (.mk [
      .compute (.sequence .nat (.literal 2)) (.sequence [0, 0]),
      .op pairHandle (.ofKind pair.key .send) ⟨[], []⟩ [0],
      .compute (.tuple [.nat, pairHandle]) (.tuple [2, 0])] 0)
    ⟨[.ofKind pair.key .send], []⟩).check = .ok () := by decide +kernel

-- Refused: the same body with no interface, where nothing gives it the send.
example : (pairReceipt (.mk [
      .compute (.sequence .nat (.literal 2)) (.sequence [0, 0]),
      .op pairHandle (.ofKind pair.key .send) ⟨[], []⟩ [0],
      .compute (.tuple [.nat, pairHandle]) (.tuple [2, 0])] 0)
    ⟨[], []⟩).check ≠ .ok () := by decide +kernel

end QuodLibraryTests.Tree.Datum
