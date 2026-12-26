module

public import QuodTests.Support.Deployment
import QuodTests.Description.Calls
import QuodTests.Description.Sumcheck
import QuodTests.Support.KernelRfl

/-!
# Programs of a description whose protocol slots are filled

A description that calls others is checked with what fills its slots, and gives a program at each
request (`Quod.Datum.ResolvedDescription.program?`). The order of the slots is that of the calls,
and the players and the leading arguments are those of each call. A filler of another contract is
refused, also where no program would show the difference.
-/

namespace QuodTests.Description.Filled

open Quod.Datum QuodTests.Description.Calls

/-- Whether a description in hand is checked and has a program at each of the requests. -/
def allViews (whole : ResolvedDescription) (v : Vocabulary := words) : Bool :=
  whole.checked v && requests.all fun request => (whole.program? v request).isSome

/-- A description in hand with nothing bound. -/
def alone (code : Description) : ResolvedDescription := .mk code 0 [] [] [] [] []

/-- The caller with fillers of its protocol slots. -/
def filled (protocols : List (ResolvedDescription × List Size)) (caller := parent) :
    ResolvedDescription := .mk caller 0 [] [] [] [] protocols

/-- One child in both slots, each at a length of its own. -/
def uses (leaf := child true) : List (ResolvedDescription × List Size) :=
  [(alone leaf, [two]), (alone leaf, [three])]

def shared : ResolvedDescription := filled uses

example : allViews shared = true := by decide +kernel
-- A role that is not there has no program.
example : [Request.live [2], .live [1, 9, 1]].all
    (fun request => (shared.program? words request).isNone) = true := by decide +kernel

/-! ## What stands at each call

Both players take Boolean witnesses, so the types do not tell a permutation. -/

/-- For each slot of the program at a request: the leading arguments, the number of parameters and
the interface of its filler. -/
def observed (request : Request) : Option (List (List Size × Nat × List OperationKey)) :=
  (shared.program? words request).map fun
    | .mk _ _ _ _ slots _ => slots.map fun (code, leading) =>
      (leading, code.signature.parameters.length, code.signature.interface.keys)

def expected (counts : List Nat) (keys : List (List OperationKey)) :
    Option (List (List Size × Nat × List OperationKey)) :=
  some ([[two], [three], [two]].zip (counts.zip keys))

def says : List OperationKey := [Core.send.key]
def hears : List OperationKey := [Core.receive.key]

example : [Request.live [0], .live [1], .live [], .live [1, 0, 1], .decide].map observed =
    [expected [2, 2, 3] [says, hears, says], expected [2, 2, 1] [hears, says, hears],
      expected [1, 1, 1] [hears, hears, hears], expected [3, 3, 3] [says, says, says],
      expected [2, 2, 2] [[], [], []]] := by decide +kernel

/-! ## Fillers that are refused -/

/-- Whether what fills the slots of a caller is refused. -/
def refused (protocols : List (ResolvedDescription × List Size)) (caller := parent) : Bool :=
  !(filled protocols caller).checked words

example : refused uses.reverse = true := by decide +kernel
-- Leading arguments: one too many, one of no natural in scope, none, and one that is not in normal
-- form, though its value is two.
example : [[two, two], [.parameter 0], []].all (fun leading =>
    refused [(alone (child true), leading), (alone (child true), [three])]) = true := by
  decide +kernel
def unreduced : Size := .mk [.mk 1 [] (.mk []), .mk 1 [] (.mk [])]
example : unreduced.normal = false ∧ unreduced.eval [] [] = 2 := by decide +kernel
example : refused [(alone (child true), [unreduced]), (alone (child true), [three])] = true := by
  decide +kernel
-- No filler, and a filler for no slot.
example : refused [] = true := by decide +kernel
example : refused (uses ++ uses) = true := by decide +kernel
-- A verifier's role that is none.
example : refused (uses (child false)) = true := by decide +kernel

/-- The child with another sender. -/
def changed (actor : Role) : Description :=
  { child true with signature := { (child true).signature with roles := [actor, receiver true] } }

-- A role of the same types with another permission: to tell the other, to draw, to sample.
example : [{ sender with tells := [1] }, { sender with says := [Core.send.key, Core.coin.key] },
    { sender with own := [Core.sample.key] }].all (fun actor => refused (uses (changed actor))) =
      true := by decide +kernel

/-- The child with its roles in the other order. -/
def switched : Description := { child true with
  signature := { (child true).signature with roles := [receiver true, sender] }
  body := .mk [.send 1 .bool 0] [3, 2, 1] }

/-- The child with a second message. -/
def longer : Description := { child true with
  signature := { (child true).signature with transcript := .tuple [.bool, .bool] }
  body := .mk [.send 0 .bool 1, .send 0 .bool 2] [4, 3, 2] }

-- Each of the two is a description that passes its own check.
example : [switched, longer].all (fun leaf => passed leaf.check && refused (uses leaf)) = true := by
  decide +kernel

/-- The caller with a slot that no call uses. -/
def idle : Description := { parent with protocols := parent.protocols ++ [signature 0 three] }

-- The slot asks for a filler of its contract too.
example : allViews (filled (uses ++ [(alone (child true), [three])]) idle) = true := by
  decide +kernel
-- With a filler of another contract, and with none, every program is there; the whole is refused.
example : [uses ++ [(alone (child true), [two])], uses].all (fun protocols =>
    refused protocols idle && requests.all fun request =>
      ((filled protocols idle).program? words request).isSome) = true := by decide +kernel

/-- A protocol that calls the one of the level below twice, with the same player at both calls. -/
def repeated : Nat → ResolvedDescription
  | 0 => alone sendBit
  | level + 1 =>
    let below := repeated level
    let inner := below.source.signature
    let call := Step.invoke 0 [] [0] 1 [0] .bool [.bool] inner.transcript
    filled [(below, [])] { sendBit with
      protocols := [inner]
      signature := { inner with transcript := .tuple [inner.transcript, inner.transcript] }
      body := .mk [call, call] [1, 0] }

-- Both calls of each level have the one filler, and the whole has its programs, also for a player
-- that is named twice.
example : (repeated 3).checked words = true ∧
    [Request.decide, .live [], .live [0], .live [0, 0]].all
      (fun request => ((repeated 3).program? words request).isSome) = true := by decide +kernel

/-! ## A send that every view erases

The joint check refuses a send of a role to itself, and no request has a program of it. -/

def selfSend : Description := { sendBit with
  signature := { sendBit.signature with roles := [{ sender with tells := [0] }] }
  body := .mk [.sendTo 0 0 .bool 0, .send 0 .bool 0] [3, 2] }

example : selfSend.typed = .error (.role "a send to itself") := by kernel_rfl
example : (alone selfSend).checked words = false ∧ [Request.live [], .live [0], .decide].all
    (fun request => ((alone selfSend).program? words request).isNone) = true := by decide +kernel

/-! ## Packages under a slot -/

def simple : Def where
  vocabulary := words
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [], .bool, quiet⟩
  body := .mk [.compute .bool (.boolean true)] 0

/-- A package with no operation and a slot. -/
def provider : Package where
  vocabulary := words
  families := []
  interfaces := []
  slots := [simple.signature]
  packages := []
  naturals := 0
  parameters := []
  state := .bool
  uses := quiet
  operations := []

/-- A definition with the package. -/
def auxiliary : Def := { simple with packages := [provider.signature] }

/-- A description with the definition. -/
def withTest : Description := { child true with
  slots := [auxiliary.signature]
  body := .mk [.send 0 .bool 1, .tell 0 [] []] [3, 2, 1] }

/-- The description over the definition, with fillers of the slot of the package. -/
def packaged (slots : List (Resolved × List Size)) : ResolvedDescription :=
  .mk withTest 0 [] [] [(.mk auxiliary 0 [] [] [] [(.mk provider 0 [] [] slots [], [])], [])] [] []

example : allViews (packaged [(.mk simple 0 [] [] [] [], [])]) = true := by decide +kernel
example : (packaged []).checked words = false := by decide +kernel

/-! ## Naturals of an instance and arguments of a call

The type of a witness depends on a natural that is bound where a slot is filled, and on an argument
of the call. Both calls have one child, each at a natural of its own. Neither the decision nor an
observer sees the witness. -/

namespace Families

def argument : Size := .parameter 0
def useAt (place : Nat) : Ty := .parameter place [argument]
def pair : Ty := .tuple [useAt 0, useAt 1]
def owner (type : Ty) : Role := ⟨false, type, type, quiet, [], []⟩
def contract (place : Nat) : DescriptionSignature :=
  ⟨1, [owner (useAt place)], .bool, .bool, Core.unit, quiet⟩

def leaf : Description := { sendBit with
  families := [⟨1, .data⟩]
  signature := contract 0
  body := .mk [] [1, 0] }

def caller : Description := { sendBit with
  families := [⟨1, .data⟩, ⟨1, .data⟩]
  protocols := [contract 0, contract 1]
  signature := ⟨1, [owner pair], .bool, .bool, .tuple [Core.unit, Core.unit], quiet⟩
  body := .mk [
    .own 0 (.compute (useAt 0) (.project 0 0)),
    .own 0 (.compute (useAt 1) (.project 1 1)),
    .invoke 0 [argument] [0] 3 [1] .bool [useAt 0] Core.unit,
    .invoke 1 [argument] [0] 1 [3] .bool [useAt 1] Core.unit,
    .own 0 (.compute pair (.tuple [3, 0]))] [2, 0] }

def family (place : Nat) : Ty := .tuple [vector (.parameter place), vector (.index 0)]

/-- The caller at two naturals of its own, with the child at a natural in each slot. -/
def bound (first second : Size) : ResolvedDescription :=
  .mk caller 2 [family 0, family 1] [] [] []
    [(.mk leaf 1 [family 0] [] [] [] [], [first]), (.mk leaf 1 [family 0] [] [] [] [], [second])]

/-- The naturals of the programs, and the parameters of the prover's. -/
def shapes (whole : ResolvedDescription) : List (Option (Nat × List Ty)) :=
  [Request.decide, .live [], .live [0]].map fun request =>
    (whole.program? words request).map fun code =>
      (code.signature.naturals, code.signature.parameters)

def atUse (place : Nat) : Ty := .tuple [vector (.parameter place), vector (.parameter 2)]

example : (bound (.parameter 0) (.parameter 1)).checked words = true ∧
    (shapes (bound (.parameter 0) (.parameter 1))).map (·.map (·.1)) = [some 3, some 4, some 4] ∧
    (shapes (bound (.parameter 0) (.parameter 1)))[2]?.join.map (·.2) =
      some [.bool, .tuple [atUse 0, atUse 1]] := by decide +kernel

-- The two naturals in the other order, one natural in both slots, and an argument of the call,
-- which is not in scope where a slot is filled.
example : [(.parameter 1, .parameter 0), (.parameter 0, .parameter 0),
    (.parameter 0, .parameter 2)].all (fun ((first, second) : Size × Size) =>
      !(bound first second).checked words) = true := by decide +kernel

end Families

/-! ## A sumcheck with either last protocol, and both sides installed -/

open QuodTests.Description.Sumcheck in
/-- The sumcheck with the last protocol that evaluates a public table, or with the one that sends an
oracle message, at interfaces of its parameters. -/
def product (plain sample : Bool) (override : Option (List (List OperationKey)) := none) :
    ResolvedDescription :=
  let code (text : Def) : Resolved := .mk text 0 [] [] [] []
  let root := sumcheck (if sample then .localOnly else .queries)
  let (args, bindings, leaf, helper) := if plain then
      (directArgs, [[], [], []], direct, Resolved.mk evaluate 0 [] [] [(code fold, [])] [])
    else (families, installation sample, terminal sample, code ask)
  .mk root 0 args (override.getD bindings) (helpers.map (code · , [])) []
    [(.mk leaf 0 [] [] [(helper, [])] [] [], [])]

example : [(false, false), (false, true), (true, false), (true, true)].all
    (fun (plain, sample) => allViews (product plain sample) Sumcheck.vocabulary) = true := by
  decide +kernel

-- Interfaces of the parameters that the last protocol does not have.
example : [Sumcheck.installation true, [[Sumcheck.query], [], [Core.coin.key]],
    [[Sumcheck.query], [], [Core.send.key]]].all (fun interfaces =>
      !(product false false (some interfaces)).checked Sumcheck.vocabulary) = true := by
  decide +kernel

open QuodTests.Deployment

-- Only the last protocol with a public table has both sides installed, since nothing here provides
-- an oracle message.
example : [(false, false), (false, true), (true, false), (true, true)].map (fun (plain, sample) =>
    (deploy (extend Sumcheck.vocabulary) (product plain sample)).map fun pair =>
      (pair.prover.signature.naturals, pair.verifier.signature.naturals)) =
        [none, none, some (3, 3), some (3, 3)] := by decide +kernel

example : (deploy (extend Thread.vocabulary)
    (small Thread.schnorr Thread.check)).isSome = true := by decide +kernel

-- The caller has no verifier, so nothing is installed, though each of its programs is there.
example : allViews shared byteVocabulary = true ∧ (deploy byteVocabulary shared).isNone = true := by
  decide +kernel

end QuodTests.Description.Filled
