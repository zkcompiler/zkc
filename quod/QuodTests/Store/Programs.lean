module

meta import QuodTests.Support.ProtocolStore
meta import QuodTests.Support.Deployment
meta import QuodTests.Description.Calls
meta import QuodTests.Description.Sumcheck

/-!
# Programs from a stored protocol

Use synthetic names to test binding, independently of any encoding of stored items.
The slot order, actual players and natural arguments must survive sharing. A failure
at any required edge invalidates even an empty batch of requests.
-/

namespace QuodTests.Store.Programs

open Quod.Datum QuodTests.Description.Calls QuodTests.ProtocolStore

meta section

def allViews (g : Store) (v : Vocabulary := words) : Bool :=
  (g.programs v entry requests).isSome && (g.resolve v entry).isNone

def fails (g : Store) (reason : LinkError) (v : Vocabulary := words) : Bool :=
  match g.linkDescription v entry with
  | .ok _ => false
  | .error found =>
    reason == found && (g.programs v entry [.decide]).isNone && (g.programs v entry []).isNone

def uses := [edge "child" [two], edge "child" [three]]
def sharedStore (fillers : List Filler) (leaf := child true) (caller := parent) : Store :=
  ⟨[instanceOf "main" [] fillers, (raw "main", .description caller),
    instanceOf "child", (raw "child", .description leaf)]⟩

def shared := sharedStore uses
def unrelated : Store :=
  ⟨[instanceOf "extra" [] [edge "extra"], instanceOf "extra"] ++ shared.items.reverse⟩

#guard (shared.linkDescription words entry).toOption.map (·.reached.length) == some 4
#guard allViews shared && allViews unrelated
#guard (shared.programs words entry []).map List.length == some 0
#guard (shared.programs words entry [.decide, .live [2], .live []]).isNone
#guard (shared.programs words entry [.live [1], .live [1, 9, 1]]).isNone
#guard (shared.programs words entry [.decide, .live [], .decide]).map List.length == some 3

-- Read the actual child bindings in order. Both players take Boolean witnesses.
-- Every site retains its own leading argument, even on a cache hit.
def observed (r : Request) : Option (List (List Size × Nat × List OperationKey)) := do
  let some [.mk _ _ _ _ slots _] := shared.programs words entry [r] | none
  return slots.map fun (c, leading) =>
    (leading, c.signature.parameters.length, c.signature.interface.keys)

def expected (counts : List Nat) (keys : List (List OperationKey)) :=
  some ([[two], [three], [two]].zip (counts.zip keys))

def send := [Core.send.key]
def hear := [Core.receive.key]

#guard observed (.live [0]) == expected [2, 2, 3] [send, hear, send]
#guard observed (.live [1]) == expected [2, 2, 1] [hear, send, hear]
#guard observed (.live []) == expected [1, 1, 1] [hear, hear, hear]
#guard observed (.live [1, 0, 1]) == expected [3, 3, 3] [send, send, send]
#guard observed .decide == expected [2, 2, 2] [[], [], []]

-- Query every request in the same batch. The same child with the same request under
-- two incoming lengths must still receive the correct length at each site.
def batch : Bool := Id.run do
  let some codes := shared.programs words entry requests | return false
  let summaries := codes.map fun
    | .mk _ _ _ _ slots _ => slots.map fun (c, leading) =>
      (leading, c.signature.parameters.length, c.signature.interface.keys)
  return codes.length == requests.length && summaries.map some == requests.map observed

#guard batch
#guard fails (sharedStore uses.reverse) (.bindings entry)
#guard fails (sharedStore [edge "child" [two, two], edge "child" [three]]) (.bindings entry)
#guard fails (sharedStore [edge "child" [.parameter 0], edge "child" [three]]) (.bindings entry)
#guard fails (sharedStore [edge "child", edge "child" [three]]) (.bindings entry)
-- This operand evaluates to two, but it is not in normal form.
def unreduced : Size := .mk [.mk 1 [] (.mk []), .mk 1 [] (.mk [])]
#guard !unreduced.normal && unreduced.eval [] [] == 2
#guard fails (sharedStore [edge "child" [unreduced], edge "child" [three]]) (.bindings entry)
#guard fails (sharedStore uses (child false)) (.bindings entry)
#guard fails (sharedStore [⟨raw "main", []⟩]) (.wrongKind (raw "main") .protocol)
#guard fails ⟨[(entry, .description parent)]⟩ (.wrongKind entry .protocol)
-- A linked protocol is already of the right kind. It cannot be used in statement
-- mode, even as a dependency. Report the first offending instance.
def refusedInStatement (g : Store) (offender : Digest) : Bool :=
  match g.link words entry true with
  | .error (.protocolInStatement item) => item == offender
  | _ => false

#guard refusedInStatement (small sendBit) entry
#guard refusedInStatement shared (name "child")
#guard match shared.link words entry with
  | .error (.wrongKind item .definition) => item == entry
  | _ => false
#guard fails (sharedStore []) (.bindings entry)
#guard fails (sharedStore [edge "main"]) (.cycle entry)
#guard fails (sharedStore [⟨raw "child", []⟩]) (.wrongKind (raw "child") .protocol)
#guard fails ⟨instanceOf "child" :: shared.items⟩ (.graph (.duplicate (name "child")))

-- An equal-typed role may have a different permission. Check the contract even
-- when a particular program would erase the distinction.
def changed (actor : Role) : Description :=
  let d := child true
  { d with signature := { d.signature with roles := [actor, receiver true] } }

#guard fails (sharedStore uses (changed { sender with tells := [1] })) (.bindings entry)
#guard fails (sharedStore uses (changed { sender with says := [Core.send.key, Core.coin.key] }))
  (.bindings entry)
#guard fails (sharedStore uses (changed { sender with own := [Core.sample.key] }))
  (.bindings entry)

def switched : Description :=
  let d := child true
  { d with
    signature := { d.signature with roles := [receiver true, sender] }
    body := .mk [.send 1 .bool 0] [3, 2, 1] }

def longer : Description :=
  let d := child true
  { d with
    signature := { d.signature with transcript := .tuple [.bool, .bool] }
    body := .mk [.send 0 .bool 1, .send 0 .bool 2] [4, 3, 2] }

#guard passed switched.check && fails (sharedStore uses switched) (.bindings entry)
#guard passed longer.check && fails (sharedStore uses longer) (.bindings entry)
#guard fails (sharedStore uses
    (caller := { parent with packages := [⟨0, [], .bool, [], quiet, []⟩] }))
  (.code (raw "main") (.scope "package"))

-- A self-send, which every view erases, is refused by the joint check. Projection types the
-- description first, so no request has a program, and batch selection refuses it too, even for
-- an empty request list.
def selfSend : Description := { sendBit with
  signature := { sendBit.signature with roles := [{ sender with tells := [0] }] }
  body := .mk [.sendTo 0 0 .bool 0, .send 0 .bool 0] [3, 2] }

#guard selfSend.typed = .error (.role "a send to itself")
#guard [Request.live [], .live [0], .decide].all fun r =>
  ((ResolvedDescription.mk selfSend 0 [] [] [] [] []).program? words r).isNone
#guard fails (small selfSend) (.code (raw "main") (.role "a send to itself"))

def extra (filler : Filler) :=
  sharedStore (uses ++ [filler]) (caller :=
    { parent with protocols := parent.protocols ++ [signature 0 three] })

#guard allViews (extra (edge "child" [three]))
#guard fails (extra (edge "child" [two])) (.bindings entry)
#guard fails (extra (edge "missing")) (.graph (.missing (name "missing")))

def simple : Def where
  vocabulary := words
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [], .bool, quiet⟩
  body := .mk [.compute .bool (.boolean true)] 0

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

def auxiliary : Def := { simple with packages := [provider.signature] }
def withTest : Description := { child true with
  slots := [auxiliary.signature]
  body := .mk [.send 0 .bool 1, .tell 0 [] []] [3, 2, 1] }

def packages (dependency : Filler) : Store :=
  ⟨[instanceOf "main" [edge "aux"], (raw "main", .description withTest),
    instanceOf "aux" (packages := [edge "provider"]), (raw "aux", .definition auxiliary),
    instanceOf "provider" [dependency], (raw "provider", .package provider)] ++ item "check" simple⟩

def ordinary : Store :=
  ⟨[instanceOf "main" [] [edge "child"], (raw "main", .definition simple),
    instanceOf "child", (raw "child", .description (child true))]⟩

#guard fails ordinary (.protocols entry)
#guard allViews (packages (edge "check"))
#guard fails (packages (edge "main")) (.cycle entry)
#guard fails (packages (edge "provider")) (.cycle (name "provider"))
#guard fails (packages ⟨raw "main", []⟩) (.wrongKind (raw "main") .definition)

/-! ## Instance naturals and call arguments

The witness type depends on an instance parameter and a call argument. Both
sites instantiate the same child with the same live selector but different
leading arguments. Neither the decision nor an observer sees this witness. -/

namespace Families

def argument := Size.parameter 0
def useAt (i : Nat) : Ty := .parameter i [argument]
def pair := Ty.tuple [useAt 0, useAt 1]
def owner (t : Ty) : Role := ⟨false, t, t, quiet, [], []⟩
def contract (i : Nat) : DescriptionSignature :=
  ⟨1, [owner (useAt i)], .bool, .bool, Core.unit, quiet⟩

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

def family (n : Nat) : Ty := .tuple [vector (.parameter n), vector (.index 0)]
def graph (first second : Size) : Store :=
  ⟨[(entry, .linked ⟨raw "main", 2, [family 0, family 1], [], [], [],
      [edge "child" [first], edge "child" [second]]⟩),
    (raw "main", .description caller),
    (name "child", .linked ⟨raw "child", 1, [family 0], [], [], [], []⟩),
    (raw "child", .description leaf)]⟩

#guard match (graph (.parameter 0) (.parameter 1)).programs words entry
    [.decide, .live [], .live [0]] with
  | some [d, watcher, r] =>
    let atUse := fun i => Ty.tuple [vector (.parameter i), vector (.parameter 2)]
    d.signature.naturals == 3 && watcher.signature.naturals == 4 &&
      r.signature.naturals == 4 && r.signature.parameters == [.bool, .tuple [atUse 0, atUse 1]]
  | _ => false

-- Even an empty selection or the decision alone refuses the wrong private types.
#guard fails (graph (.parameter 1) (.parameter 0)) (.bindings entry)
#guard fails (graph (.parameter 0) (.parameter 0)) (.bindings entry)
-- A call argument is unavailable in the scope of the two installation parameters.
#guard fails (graph (.parameter 0) (.parameter 2)) (.bindings entry)

end Families

/-! ## Product sumcheck with a parameterized last step -/

open QuodTests.Description.Sumcheck in
def productStore (plain sample : Bool) (override : Option (List (List OperationKey)) := none) :
    Store :=
  let helpersAt := ["check", "message", "fold", "challenges"]
  let root := sumcheck (if sample then .localOnly else .queries)
  let (args, bindings, leaf, helper) := if plain then
      (directArgs, [[], [], []], direct, item "observe" evaluate [edge "fold"])
    else (families, installation sample, terminal sample, item "observe" ask)
  ⟨[instanceOf "main" (helpersAt.map (edge ·)) [edge "end"] args (override.getD bindings),
    (raw "main", .description root), instanceOf "end" [edge "observe"],
    (raw "end", .description leaf)] ++ helper ++
    (helpersAt.zip helpers).flatMap fun (s, d) => item s d⟩

open QuodTests.Description.Sumcheck in
#guard [false, true].all fun direct => [false, true].all fun sample =>
  let g := productStore direct sample
  allViews g vocabulary &&
    (g.linkDescription vocabulary entry).toOption.map (·.reached.length) == some 14

open QuodTests.Description.Sumcheck in
#guard fails (productStore false false (some (installation true))) (.bindings entry) vocabulary

open QuodTests.Description.Sumcheck in
#guard fails (productStore false false (some [[query], [], [Core.coin.key]]))
  (.bindings entry) vocabulary

open QuodTests.Description.Sumcheck in
#guard fails (productStore false false (some [[query], [], [Core.send.key]]))
  (.bindings entry) vocabulary

-- Both versions bind. Only the plain terminal has a provider in this deployment.
open QuodTests.Description.Sumcheck QuodTests.Deployment in
#guard [false, true].all fun plain => [false, true].all fun sample =>
  let store := productStore plain sample
  let v := extend vocabulary
  (store.programsFor v entry Description.sides).isSome &&
    (match deploy v store entry with
     | none => !plain
     | some pair => plain && pair.prover.signature.naturals == 3 &&
         pair.verifier.signature.naturals == 3)

open QuodTests.Description.Thread QuodTests.Deployment in
#guard (deploy (extend vocabulary) (small schnorr check) entry).isSome

-- The same root allows an empty live group but has no designated verifier.
open QuodTests.Deployment in
#guard (shared.programsFor byteVocabulary entry Description.sides).isSome &&
  (deploy byteVocabulary shared entry).isNone

/-! ## Sharing

The helper tree and the unused protocol tree each have more than a billion paths
at depth 30. Checking an emitted program should visit neither expansion. -/

def level (index : Nat) := "depth" ++ toString index

def helpersAtDepth (depth : Nat) : Store :=
  let helper := { simple with
    slots := [simple.signature, simple.signature]
    body := .mk [.call .bool 0 [] [], .call .bool 1 [] []] 0 }
  let steps := (List.range depth).map fun n =>
    let e := edge (level n)
    (name (level (n + 1)), Item.linked ⟨raw "branch", 0, [], [], [e, e], [], []⟩)
  let source := { withTest with slots := [simple.signature] }
  ⟨[instanceOf "main" [edge (level depth)], (raw "main", .description source),
    (raw "branch", .definition helper)] ++ item (level 0) simple ++ steps⟩

def unusedAtDepth (depth : Nat) : Store :=
  let leaf := child true
  let step := { leaf with protocols := [leaf.signature, leaf.signature] }
  let key := fun n => if n = depth then "main" else level n
  let nodes := (List.range depth).map fun n =>
    let e := edge (key n)
    (name (key (n + 1)), Item.linked ⟨raw "branch", 0, [], [], [], [], [e, e]⟩)
  ⟨[(raw "branch", .description step), (raw (key 0), .description leaf),
    instanceOf (key 0)] ++ nodes⟩

#guard allViews (helpersAtDepth 30)
#guard allViews (unusedAtDepth 30)

/-- Two occurrences of the same program with the same player. Transcript types
grow with the number of executions, so use a smaller depth here. -/
def repeated : Nat → Description
  | 0 => sendBit
  | n + 1 =>
    let inner := (repeated n).signature
    let call := Step.invoke 0 [] [0] 1 [0] .bool [.bool] inner.transcript
    { sendBit with
      protocols := [inner]
      signature := { inner with transcript := .tuple [inner.transcript, inner.transcript] }
      body := .mk [call, call] [1, 0] }

def repeatedAtDepth (depth : Nat) : Store :=
  let key := fun n => if n = depth then "main" else level n
  let nodes := (List.range (depth + 1)).flatMap fun i =>
    [instanceOf (key i) [] (if i = 0 then [] else [edge (key (i - 1))]),
      (raw (key i), Item.description (repeated i))]
  ⟨nodes⟩

#guard ((repeatedAtDepth 7).programs words entry
  [.decide, .live [], .live [0], .live [0, 0]]).map List.length == some 4

end

end QuodTests.Store.Programs
