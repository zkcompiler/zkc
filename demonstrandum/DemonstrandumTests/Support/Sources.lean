module

public import Quod.Description.Linked
public import Demonstrandum.Semantics.Spec.Interpretation
public import Demonstrandum.Semantics.Function
public import DemonstrandumTests.Support.Unwritten

/-!
Descriptions for the tests of the hearing and the acceptance of a description on its source,
over the vocabulary with no declaration: what a role says is a Boolean, a natural below a
bound or a tuple or a variant of such, and a told check is a definition by branches. Each is
linked with nothing in its instance; a description that calls another or a check is linked
with them.
-/

namespace DemonstrandumTests.Sources

open Demonstrandum Quod.Datum

@[expose] public section

/-- The vocabulary with no declaration: the core types and operations only. -/
abbrev vocabulary : Vocabulary := ⟨[], [], [], []⟩

/-- An interpretation of the vocabulary: it has no primitive type, so its carriers are never
read, and its formats read the core types only. -/
def interpretation : Interpretation vocabulary where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

/-- The empty tuple. -/
abbrev unit : Ty := Core.unit

/-- A prover whose witness is a Boolean, which it says. -/
def proverBit : Role := ⟨false, .bool, unit, ⟨[], []⟩, [Core.send.key], []⟩

/-- A prover with no witness, which says values. -/
def prover : Role := ⟨false, unit, unit, ⟨[], []⟩, [Core.send.key], []⟩

/-- A role of the public verifier, which draws coins. -/
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

/-- A description over the vocabulary, with no natural unless one is given, of a claim, the
roles, the public transcript, its slots and protocol slots, its body, and its output, the empty
tuple unless one is given. -/
def described (roles : List Role) (claim transcript : Ty) (steps : List Step)
    (results : List Nat) (naturals : Nat := 0) (slots : List Signature := [])
    (protocols : List DescriptionSignature := []) (output : Ty := unit) : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := slots
  packages := []
  protocols := protocols
  signature := { naturals, roles, claim, output, transcript,
                 decisionInterface := ⟨[], []⟩ }
  body := .mk steps results

/-- A description linked with nothing: no family, no filled slot, no child. -/
def alone (description : Description) : ResolvedDescription :=
  .mk description 0 [] [] [] [] []

/-! ## A told check -/

/-- Whether two Booleans are equal, by branches: the vocabulary has no function. -/
def equal : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .bool], .bool, ⟨[], []⟩⟩
  body := .mk [.branch .bool .boolean 1 [
      .mk [.branch .bool .boolean 0 [.mk [.compute .bool (.boolean true)] 0,
        .mk [.compute .bool (.boolean false)] 0]] 0,
      .mk [.branch .bool .boolean 0 [.mk [.compute .bool (.boolean false)] 0,
        .mk [.compute .bool (.boolean true)] 0]] 0]] 0

/-- Whether a claim holds or a said bit equals a drawn one (`claim || said == drawn`), by
branches; the parameters are the claim, the said bit and the drawn bit, the last nearest. -/
def passes : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .bool, .bool], .bool, ⟨[], []⟩⟩
  body := .mk [.branch .bool .boolean 2 [
      .mk [.branch .bool .boolean 1 [
        .mk [.branch .bool .boolean 0 [.mk [.compute .bool (.boolean true)] 0,
          .mk [.compute .bool (.boolean false)] 0]] 0,
        .mk [.branch .bool .boolean 0 [.mk [.compute .bool (.boolean false)] 0,
          .mk [.compute .bool (.boolean true)] 0]] 0]] 0,
      .mk [.compute .bool (.boolean true)] 0]] 0

/-! ## In the class -/

/-- One challenge between two messages: the prover says a bit, the verifier draws one, the
prover says a bit again, and the decision is told that the second bit equals the coin. -/
def challenge : Description :=
  described [proverBit, verifier] unit (.tuple [.bool, .bool, .bool])
    [.send 0 .bool 1, .coin 1 .bool, .send 0 .bool 3, .tell 0 [] [1, 0],
      .shared (.compute unit (.tuple []))] [0, 0, 0] (slots := [equal.signature])

/-- The challenge linked with its check. -/
def challengeLinked : ResolvedDescription :=
  .mk challenge 0 [] [] [(.mk equal 0 [] [] [] [], [])] [] []

/-- A coin selects whether the prover says one message or none. -/
def branches : Description :=
  described [prover, verifier] unit (.tuple [.bool, .variant [.tuple [], .tuple [unit]]])
    [.coin 1 .bool, .branch .everyone .boolean 0 [] [.mk [] [], .mk [.send 0 unit 3] []],
      .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- Two adjacent coins, one block; then a heard variant selects an arm, in which the payload
selects whether a third coin is drawn. -/
def twoCoins : Description :=
  described [{ prover with witness := .variant [unit, .bool] }, verifier] unit
    (.tuple [unit, .bool, .bool, .variant [unit, .bool],
      .variant [.tuple [], .tuple [.variant [.tuple [], .tuple [.bool]]]]])
    [.send 0 unit 2, .coin 1 .bool, .coin 1 .bool, .send 0 (.variant [unit, .bool]) 4,
      .branch .everyone .variant 0 [] [.mk [] [],
        .mk [.branch .everyone .boolean 0 [] [.mk [] [], .mk [.coin 1 .bool] []]] []],
      .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- A loop of as many rounds as the one natural: each round the prover says a bit and the
verifier draws one. -/
def rounds : Description :=
  described [proverBit, verifier] unit (.tuple [.sequence (.tuple [.bool, .bool]) (.parameter 0)])
    [.loop (.parameter 0) [] [] (.mk [.send 0 .bool 1, .coin 1 .bool] []),
      .shared (.compute unit (.tuple []))] [0, 0, 0] (naturals := 1)

/-- The rounds of `rounds`, each with a told check that the claim holds or the drawn bit
equals the said one. The claim is a bit that holds where it is true. -/
def echo : Description :=
  described [proverBit, verifier] .bool (.tuple [.sequence (.tuple [.bool, .bool]) (.parameter 0)])
    [.loop (.parameter 0) [] [] (.mk [.send 0 .bool 1, .coin 1 .bool, .tell 0 [] [4, 1, 0]] []),
      .shared (.compute unit (.tuple []))] [0, 0, 0] (naturals := 1) (slots := [passes.signature])

/-- `echo` linked with its check. -/
def echoLinked : ResolvedDescription :=
  .mk echo 0 [] [] [(.mk passes 0 [] [] [] [], [])] [] []

/-- A branch on the claim, which the verifier knows: a true claim draws a coin. -/
def onClaim : Description :=
  described [prover, verifier] .bool (.tuple [.variant [.tuple [], .tuple [.bool]]])
    [.branch .everyone .boolean 2 [] [.mk [] [], .mk [.coin 1 .bool] []],
      .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- A computation of all roles that stops: a subtraction below zero, after the prover speaks
and before the verifier draws. -/
def stopping : Description :=
  described [proverBit, verifier] unit (.tuple [.bool, .bool])
    [.send 0 .bool 1, .shared (.compute .nat (.natural (.sub (.literal 0) (.literal 1)))),
      .coin 1 .bool, .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- Whether a Boolean holds: the Boolean itself. -/
def holds : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool], .bool, ⟨[], []⟩⟩
  body := .mk [] 0

/-- All compute, by a call, whether the said bit equals the drawn one; a told check reads it. -/
def sharedCall : Description :=
  described [proverBit, verifier] unit (.tuple [.bool, .bool])
    [.send 0 .bool 1, .coin 1 .bool, .shared (.call .bool 0 [] [1, 0]), .tell 1 [] [0],
      .shared (.compute unit (.tuple []))] [0, 0, 0] (slots := [equal.signature, holds.signature])

/-- `sharedCall` linked with its two checks. -/
def sharedCallLinked : ResolvedDescription :=
  .mk sharedCall 0 [] [] [(.mk equal 0 [] [] [] [], []), (.mk holds 0 [] [] [] [], [])] [] []

/-- A loop that carries a public Boolean from a value that all compute: each round the prover
says a bit, the verifier draws one, and the carried value becomes whether they are equal. A
told check after the loop reads the last carried value. -/
def carriedLoop : Description :=
  described [proverBit, verifier] unit (.tuple [.sequence (.tuple [.bool, .bool]) (.parameter 0)])
    [.shared (.compute .bool (.boolean true)),
      .loop (.parameter 0) [⟨.everyone, .bool, 0⟩] []
        (.mk [.send 0 .bool 3, .coin 1 .bool, .shared (.call .bool 0 [] [1, 0])] [0]),
      .tell 1 [] [1], .shared (.compute unit (.tuple []))] [0, 0, 0] (naturals := 1)
    (slots := [equal.signature, holds.signature])

/-- `carriedLoop` linked with its two checks. -/
def carriedLoopLinked : ResolvedDescription :=
  .mk carriedLoop 0 [] [] [(.mk equal 0 [] [] [] [], []), (.mk holds 0 [] [] [] [], [])] [] []

/-- A loop over a heard sequence: the prover says a sequence of bits, and each round the
verifier draws a bit and the decision is told that it equals the round's item. -/
def overLoop : Description :=
  described [{ proverBit with witness := .sequence .bool (.parameter 0) }, verifier] unit
    (.tuple [.sequence .bool (.parameter 0), .sequence (.tuple [.bool]) (.parameter 0)])
    [.send 0 (.sequence .bool (.parameter 0)) 1,
      .loop (.parameter 0) [] [0] (.mk [.coin 1 .bool, .tell 0 [] [1, 0]] []),
      .shared (.compute unit (.tuple []))] [0, 0, 0] (naturals := 1) (slots := [equal.signature])

/-- `overLoop` linked with its check. -/
def overLoopLinked : ResolvedDescription :=
  .mk overLoop 0 [] [] [(.mk equal 0 [] [] [] [], [])] [] []

/-- A branch among everyone on a coin that yields a public Boolean: false where the coin is
false, and a bit that the prover says where it is true. A told check after it reads that the
yielded value equals the coin. -/
def yieldingBranch : Description :=
  described [proverBit, verifier] unit (.tuple [.bool, .variant [.tuple [], .tuple [.bool]]])
    [.coin 1 .bool,
      .branch .everyone .boolean 0 [⟨.everyone, .bool⟩]
        [.mk [.shared (.compute .bool (.boolean false))] [0], .mk [.send 0 .bool 2] [0]],
      .tell 0 [] [0, 1], .shared (.compute unit (.tuple []))] [0, 0, 0]
    (slots := [equal.signature])

/-- `yieldingBranch` linked with its check. -/
def yieldingBranchLinked : ResolvedDescription :=
  .mk yieldingBranch 0 [] [] [(.mk equal 0 [] [] [] [], [])] [] []

/-- A branch among everyone on a said natural over two arms: zero takes the first, and every
other natural the second, which draws a coin. -/
def naturalBranch : Description :=
  described [{ proverBit with witness := .nat }, verifier] unit
    (.tuple [.nat, .variant [.tuple [], .tuple [.bool]]])
    [.send 0 .nat 1, .branch .everyone .natural 0 [] [.mk [] [], .mk [.coin 1 .bool] []],
      .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- A description with a natural of its own that another calls: as many rounds as the natural,
the verifier draws a bit, and its output is true. -/
def countedChild : Description :=
  described [prover, verifier] unit (.tuple [.sequence (.tuple [.bool]) (.parameter 0)])
    [.loop (.parameter 0) [] [] (.mk [.coin 1 .bool] []), .shared (.compute .bool (.boolean true)),
      .shared (.compute unit (.tuple []))] [1, 0, 0] (naturals := 1) (output := .bool)

/-- A call of `countedChild` at two rounds, whose output a told check reads. -/
def countedCaller : Description :=
  described [prover, verifier] unit (.tuple [.tuple [.sequence (.tuple [.bool]) (.literal 2)]])
    [.invoke 0 [.literal 2] [0, 1] 2 [1, 0] .bool [unit, unit]
        (.tuple [.sequence (.tuple [.bool]) (.literal 2)]),
      .tell 0 [] [2], .shared (.compute unit (.tuple []))] [0, 0, 0]
    (slots := [holds.signature]) (protocols := [countedChild.signature])

/-- `countedCaller` linked with its check and with `countedChild`, which is linked with one
natural of its instance, given by the caller as a literal. -/
def countedCallerLinked : ResolvedDescription :=
  .mk countedCaller 0 [] [] [(.mk holds 0 [] [] [] [], [])] []
    [(.mk countedChild 1 [] [] [] [] [], [.literal 3])]

/-! ## In the class, and unlike the others -/

/-- Two roles of the public verifier, each of which draws a coin after the prover speaks. -/
def twoVerifiers : Description :=
  described [prover, verifier, verifier] unit (.tuple [unit, .bool, .bool])
    [.send 0 unit 3, .coin 1 .bool, .coin 2 .bool, .shared (.compute unit (.tuple []))]
    [0, 0, 0, 0]

/-- A description that another calls: the prover says the claim and the verifier draws a
coin. -/
def child : Description :=
  described [prover, verifier] unit (.tuple [unit, .bool])
    [.send 0 unit 2, .coin 1 .bool, .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- A description whose body is a call of `child`, its roles played by the same roles. -/
def caller : Description :=
  described [prover, verifier] unit (.tuple [.tuple [unit, .bool]])
    [.invoke 0 [] [0, 1] 2 [1, 0] unit [unit, unit] (.tuple [unit, .bool])] [2, 1, 0]
    (protocols := [child.signature])

/-- `caller` linked with `child`. -/
def callerLinked : ResolvedDescription :=
  .mk caller 0 [] [] [] [] [(alone child, [])]

/-! ## At the edge of the class -/

/-- The verifier computes a value of its own before it draws. -/
def ownStep : Description :=
  described [proverBit, verifier] unit (.tuple [.bool, .bool])
    [.send 0 .bool 1, .own 1 (.compute unit (.tuple [])), .coin 1 .bool,
      .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- A branch among everyone on a value computed by all, which the verifier computes as it
hears; a description of the class. -/
def computedBranch : Description :=
  described [prover, verifier] unit (.tuple [.variant [.tuple [], .tuple [.bool]]])
    [.shared (.compute .bool (.boolean true)),
      .branch .everyone .boolean 0 [] [.mk [] [], .mk [.coin 1 .bool] []],
      .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- One challenge whose coin is of a type, at a number of naturals. -/
def coinOf (naturals : Nat) (type : Ty) : Description :=
  described [proverBit, verifier] unit (.tuple [.bool, type])
    [.send 0 .bool 1, .coin 1 type, .shared (.compute unit (.tuple []))] [0, 0, 0]
    (naturals := naturals)

end

end DemonstrandumTests.Sources
