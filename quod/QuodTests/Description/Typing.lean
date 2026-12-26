module

meta import QuodTests.Description.Sumcheck
meta import QuodTests.Description.Thread

/-!
Typing and specialization must agree when the last protocol chooses the message kind,
the prover's local effects and the verifier's query. Check all subsets of the two roles.
-/

namespace QuodTests.Description.Typing

open Quod.Datum QuodTests.Description.Sumcheck

meta section

def views : List (Option (List Nat)) :=
  [none, some [], some [0], some [1], some [0, 1], some [1, 0], some [1, 0, 1]]

def view (source : Description) : Option (List Nat) → Except ProjectError Def
  | none => decision source
  | some roles => project source roles

def admitted (d : Description) : Bool :=
  passed d.typed && passed d.check && d.publicCoin &&
    views.all (fun group => passed (checkGiven (view d group)))

#guard [sumcheck .queries, sumcheck .localOnly, terminal false, terminal true, direct].all admitted
#guard (helpers ++ [ask, evaluate]).all (fun d => passed d.check)
#guard (sumcheck .any).typed = .error (.role "record")

-- A caller may not use an unrestricted slot as a local or offline effect.
def withProtocol (s : DescriptionSignature) : Description :=
  { sumcheck .localOnly with protocols := [s] }

#guard (withProtocol { terminalSignature with roles := [{ verifier with
    own := [Core.receiveFrom.key] }] }).typed = .error (.role "called record")
#guard (withProtocol { terminalSignature with decisionInterface := [Core.send.key] }).typed =
  .error (.role "called decision")
#guard (withProtocol { terminalSignature with decisionInterface := ⟨[], [.direct 1]⟩ }).typed =
  .error (.role "interface")
#guard (withProtocol { terminalSignature with roles :=
  [⟨false, family 1, unit, ⟨[], [.direct 1]⟩, [.sends 0], []⟩, verifier] }).typed =
  .error (.role "called record")
#guard (withProtocol { terminalSignature with roles :=
  [⟨false, family 1, unit, ⟨[], [.direct 1]⟩, [.sends 3], []⟩, verifier] }).typed =
  .error (.scope "called description")

def forbidden (actor : Role) : Description :=
  { Thread.schnorr with signature := { Thread.schnorr.signature with roles := [actor] } }

#guard (forbidden { verifier with tells := [1] }).typed = .error (.role "record")
#guard (forbidden { verifier with says := [Core.receive.key] }).typed = .error (.role "record")
#guard (forbidden { verifier with says := [.sends 0] }).typed = .error (.scope "signature")

-- Every operation that a record of a role or the interface of the decision lists is declared,
-- whether or not a step performs it. Each of these is the three-move protocol with one listed
-- operation more. It is refused for that operation or for its kind, and is accepted over a
-- vocabulary that declares it.
def drawKey : OperationKey := .declared key% "draw"

def declaring (d : Description) : Description :=
  { d with vocabulary := { d.vocabulary with
    operations := [⟨drawKey, ⟨0, []⟩, [], .bool⟩], kinds := [Thread.codeword] } }

/-- A signature with one listed operation more, and the declaration that it asks for. -/
def listing (signature : DescriptionSignature) : List (Mention × DescriptionSignature) :=
  let roles (change : Role → Role) := { signature with roles := signature.roles.map change }
  let own (key : OperationKey) := roles fun role =>
    { role with own := { role.own with keys := role.own.keys ++ [key] } }
  [(drawKey.mention, { signature with decisionInterface := [drawKey] }),
    (drawKey.mention, own drawKey), (.kind key% "codeword", own query),
    (.kind key% "codeword", roles fun role => { role with says := role.says ++ [.fixed send] })]

/-- Whether a description is refused for what it mentions at a place, and accepted where a
vocabulary declares it. -/
def refusedFor (mention : Mention) (place : String) (d : Description) : Bool :=
  d.typed = .error (.undeclared mention place) && passed (declaring d).check

#guard (listing Thread.schnorr.signature).all fun (mention, signature) =>
  refusedFor mention "signature" { Thread.schnorr with signature }

-- The same of a protocol that the description may call and does not, and of a slot.
def mayCall (s : DescriptionSignature) : Description :=
  { Thread.schnorr with protocols := [s] }

#guard passed (mayCall Thread.schnorr.signature).check
#guard (listing Thread.schnorr.signature).all fun (mention, signature) =>
  refusedFor mention "called description" (mayCall signature)
#guard [drawKey, query].all fun operation =>
  refusedFor operation.mention "slot" { Thread.schnorr with
    slots := Thread.schnorr.slots ++ [⟨0, [], .bool, [operation]⟩] }

-- A type that a step or a signature writes names what the vocabulary declares, and its sizes are in
-- scope. The refusal names what is not declared, as the type or the kind that it is, and says which
-- place writes the type.

/-- The three-move protocol with one step for its body. It may call a protocol of its own signature,
its prover may send to its verifier in private, and its vocabulary has the kind of codewords. -/
def doing (step : Step) : Description := { Thread.schnorr with
  vocabulary := { Thread.vocabulary with kinds := [Thread.codeword] }
  protocols := [Thread.schnorr.signature]
  signature := { Thread.schnorr.signature with
    roles := Thread.schnorr.signature.roles.mapIdx fun role record =>
      if role = 0 then { record with tells := [1] } else record }
  body := .mk [step] [0, 0, 0] }

/-- Each step that writes a type, with the place that its refusal names. -/
def writing (type : Ty) : List (Step × String) :=
  [(.own 0 (.compute type (.tuple [])), "type"), (.shared (.compute type (.tuple [])), "type"),
    (.own 0 (.call type 0 [] []), "type"), (.shared (.call type 0 [] []), "type"),
    (.shared (.compute .bool (.function Core.dataEq.key ⟨[], [type]⟩ [2, 2])), "static family"),
    (.perform 0 type Core.sample.key ⟨[], [type]⟩ [], "type"),
    (.perform 0 .bool Core.sample.key ⟨[], [type]⟩ [], "static family"),
    (.send 0 type 1, "static family"), (.sendTo 0 1 type 1, "static family"),
    (.sendOracle 0 key% "codeword" ⟨[.literal 1], [type]⟩ 1, "type"), (.coin 1 type, "type"),
    (.branch .everyone .boolean 2 [⟨.everyone, type⟩] [], "type"),
    (.loop (.literal 2) [⟨.everyone, type, 2⟩] [] (.mk [] []), "state"),
    (.invoke 0 [] [0, 1] 2 [1, 0] type [unit, unit] Thread.transcript, "type"),
    (.invoke 0 [] [0, 1] 2 [1, 0] unit [unit, type] Thread.transcript, "type"),
    (.invoke 0 [] [0, 1] 2 [1, 0] unit [unit, unit] type, "type")]

/-- Each place of a signature that has a type. -/
def signing (type : Ty) : List DescriptionSignature :=
  let own := Thread.schnorr.signature
  let roles (change : Role → Role) := { own with roles := own.roles.map change }
  [{ own with claim := type }, { own with output := type }, { own with transcript := type },
    roles fun role => { role with witness := type }, roles fun role => { role with result := type }]

/-- A primitive type and a kind that have a letter left out or two exchanged, each with the type
that names it. -/
def misspelt : List (Mention × Ty) :=
  [(.type key% "fild", .primitive key% "fild"),
    (.kind key% "codewrod", .handle key% "codewrod" [] [])]

#guard misspelt.all fun (mention, type) => (writing type).all fun (step, place) =>
  (doing step).typed = .error (.undeclared mention place)
#guard misspelt.all fun (mention, type) => (signing type).all fun signature =>
  { Thread.schnorr with signature }.typed = .error (.undeclared mention "signature") &&
    (mayCall signature).typed = .error (.undeclared mention "called description")
#guard (doing (.sendOracle 0 key% "codewrod" ⟨[], []⟩ 1)).typed =
  .error (.undeclared (.kind key% "codewrod") "type")

/-- A type with a size that is not in scope. -/
def beyond : Ty := .bounded (.parameter 9)

#guard (writing beyond).all fun (step, place) => (doing step).typed =
  .error (if place = "static family" then .type place else .scope place)
#guard (signing beyond).all fun signature =>
  { Thread.schnorr with signature }.typed = .error (.scope "signature") &&
    (mayCall signature).typed = .error (.scope "called description")

-- So is what a parameter of an interface is bound to where the description is linked.
def openDecision : Description := { Thread.schnorr with
  interfaces := [.queries]
  signature := { Thread.schnorr.signature with decisionInterface := ⟨[], [.direct 0]⟩ } }

def asking (key : OperationKey) : ResolvedDescription :=
  .mk openDecision 0 [] [[key]] [(.mk Thread.check 0 [] [] [] [], [])] [] []

#guard (asking query).checked (declaring openDecision).vocabulary
#guard !(asking query).checked Thread.vocabulary
#guard !(asking drawKey).checked (declaring openDecision).vocabulary

-- Hearing is directional and has no meaning at an unrestricted or local parameter.
def atBound (bound : InterfaceBound) (use : InterfaceUse) : Def :=
  { checkRound with
    interfaces := [bound]
    signature := { checkRound.signature with interface := ⟨[], [use]⟩ } }

#guard (atBound .sent (.hear 0)).check = .ok ()
#guard (atBound .queries (.hear 0)).check = .error (.scope "signature")
#guard (atBound .any (.hear 0)).check = .error (.scope "signature")
#guard (atBound .sent (.hear 1)).check = .error (.scope "signature")
#guard (atBound .any (.direct 0)).check = .ok ()
#guard !((⟨[], [.hear 0]⟩ : Interface).inside ⟨[], [.direct 0]⟩)

-- The actor and receiver together know a private bit. The decision still cannot use it.
def handover (last : Step) : Description :=
  { Thread.schnorr with
    slots := []
    signature := { Thread.schnorr.signature with
      roles := [⟨false, unit, unit, ⟨[], []⟩, [], [1]⟩, verifier]
      transcript := unit }
    body := .mk [.own 0 (.compute .bool (.boolean true)), .sendTo 0 1 .bool 0, last,
      .shared (.compute unit (.tuple []))] [0, 0, 0] }

#guard (handover (.shared (.compute (.tuple [.bool]) (.tuple [0])))).typed =
  .error (.role "a value that the role does not hold")
#guard (handover (.own 1 (.compute (.tuple [.bool]) (.tuple [0])))).check = .ok ()
#guard (handover (.sendTo 1 0 .bool 0)).typed = .error (.role "step")
#guard (handover (.branch (.roles []) .boolean 0 [] [])).typed = .error (.role "no holder")
#guard (handover (.branch (.roles [1]) .boolean 0 [] [.mk [] [], .mk [.coin 1 .bool] []])).typed =
  .error (.role "outside the branch")
#guard (handover (.branch (.roles [1]) .boolean 0 [] [.mk [] []])).typed = .error (.type "branch")
#guard (handover (.branch (.roles [1]) .boolean 0 [⟨.roles [1], .bool⟩]
  [.mk [] [0], .mk [] [2]])).typed = .error (.type "arm")

-- A zero-round loop still checks its initializer and body. The first round would
-- carry a private bit, never the public claim or the empty witness.
def looping (holder : Holders) (type : Ty) (pos : Nat) (results : List Nat) : Description :=
  let d := handover (.loop (.literal 0) [⟨holder, type, pos⟩] [] (.mk [] results))
  { d with signature := { d.signature with transcript := .tuple [.sequence unit (.literal 0)] } }

#guard (looping .everyone .bool 0 [0]).typed =
  .error (.role "a value that the role does not hold")
#guard (looping (.roles [1]) .nat 0 [0]).typed = .error (.type "initial")
#guard (looping (.roles [1]) .bool 0 [3]).typed = .error (.type "round")
#guard (looping (.roles [1]) .bool 0 []).typed = .error (.scope "results")
#guard (looping (.roles [1]) .bool 0 [0]).check = .ok ()

-- Binding one send determines both ends, including an observer's. Drawing a coin
-- uses a different receiving operation and cannot be substituted at a send parameter.
def effects (group : List Nat) := terminalSignature.interface (RoleSet.of terminalSignature group)

#guard (effects [0]).parameters == [.direct 1, .direct 2]
#guard (effects [1]).parameters == [.hear 2]
#guard (effects []).parameters == [.hear 2]
#guard ((effects [1]).at (installation true)).keys ==
  [Core.coin.key, .ofKind key% "codeword" .receive]
#guard ((effects [0]).at (installation true)).keys ==
  [Core.getCoin.key, Core.sample.key, send]
#guard ((effects [0, 1]).at (installation true)).keys ==
  [Core.coin.key, Core.sample.key, send]
#guard ((effects [1]).at [[], [], [Core.send.key]]).keys ==
  [Core.coin.key, Core.receive.key]

def closed (d : Def) : Resolved := .mk d 0 [] [] [] []

/-- Specialize with code in hand alone, independently of the program that
`ResolvedDescription.program?` gives. -/
def assemble (bound : InterfaceBound) (sample : Bool) (bindings : List (List OperationKey))
    (group : Option (List Nat)) : Except ProjectError Resolved := do
  let child ← view (terminal sample) group
  let leaf := Resolved.mk child 0 [] [] [(closed ask, [])] []
  let parent ← view (sumcheck bound) group
  return .mk parent 0 families bindings
    ((helpers.map fun d => (closed d, [])) ++ [(leaf, [])]) []

def accepted (result : Except ProjectError Resolved) : Bool :=
  match result with
  | .ok r => r.checked vocabulary
  | .error _ => false

#guard views.all fun group => accepted (assemble .queries false (installation false) group)
#guard views.all fun group => accepted (assemble .localOnly true (installation true) group)
#guard views.all fun group => !(accepted (assemble .queries true (installation true) group))
#guard views.all fun group =>
  !(accepted (assemble .localOnly false [[query], [], [Core.coin.key]] group))

-- Losing the hearing at the slot affects the observer and verifier. These two requests
-- are the only ones that both execute the child and lack the sender.
def eraseHearing : Resolved → Resolved
  | .mk code n types bindings slots packages =>
    let signatures := code.slots.map fun s =>
      let uses := s.interface.parameters.filter fun | .hear _ => false | .direct _ => true
      { s with interface := { s.interface with parameters := uses } }
    .mk { code with slots := signatures } n types bindings slots packages

#guard (views.map fun group =>
  accepted ((assemble .localOnly true (installation true) group).map eraseHearing)) ==
    [true, false, true, false, true, true, true]

end

end QuodTests.Description.Typing
