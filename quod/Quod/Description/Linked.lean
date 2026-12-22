module

public import Quod.Description.Check

/-!
# One protocol instance before projection

A concrete contract keeps the decision signature and one record per formal role.
The order of the roles matters even when their witnesses happen to have the same type.
The contract bounds effects. The actual description fixes the events and the call sites.
-/

namespace Quod.Datum

@[expose] public section

structure BoundRole where
  publicVerifier : Bool
  witness : Ty
  result : Ty
  own : Interface
  says : Interface
  tells : List Nat

structure ProtocolContract where
  decision : Signature
  roles : List BoundRole

def Role.atInstance (n : Nat) (families : List Ty) (bindings : List (List OperationKey))
    (role : Role) : BoundRole :=
  let announcements : Interface :=
    ⟨Announcement.keys role.says, (Announcement.indices role.says).map InterfaceUse.direct⟩
  ⟨role.publicVerifier, role.witness.atInstance n families, role.result.atInstance n families,
    role.own.at bindings, announcements.at bindings, role.tells⟩

def DescriptionSignature.contract (n : Nat) (families : List Ty)
    (bindings : List (List OperationKey)) (s : DescriptionSignature) : ProtocolContract :=
  ⟨s.decision.atInstance n families bindings, s.roles.map (Role.atInstance n families bindings)⟩

def BoundRole.atLeading (outer : Nat) (leading : List Size) (r : BoundRole) : BoundRole :=
  { r with witness := r.witness.atLeading outer leading, result := r.result.atLeading outer leading }

def ProtocolContract.atLeading (outer : Nat) (leading : List Size) (c : ProtocolContract) : ProtocolContract :=
  ⟨c.decision.atLeading outer leading, c.roles.map (BoundRole.atLeading outer leading)⟩

/-- A slot permits fewer effects, with the same verifier mark and value types. -/
def BoundRole.fills (actual expected : BoundRole) : Bool :=
  actual.publicVerifier == expected.publicVerifier &&
  actual.witness == expected.witness && actual.result == expected.result &&
  actual.own.within expected.own && actual.says.within expected.says &&
  actual.tells.all expected.tells.contains

/-- Matching the decision also checks the transcript and both public claim types.
Keep the order of roles, including when their witness and result types coincide. -/
def ProtocolContract.fills (actual expected : ProtocolContract) : Bool :=
  actual.decision.fills expected.decision &&
  actual.roles.length == expected.roles.length &&
  (actual.roles.zip expected.roles).all fun (haveRole, wantRole) => haveRole.fills wantRole

/-- A finite expansion. Protocols appear once per slot, in the header's order.
Its programs, with their private addresses, are derived from it (`ResolvedDescription.program?`). -/
inductive ResolvedDescription where
  | mk (source : Description) (naturals : Nat) (families : List Ty)
      (interfaces : List (List OperationKey))
      (slots : List (Resolved × List Size))
      (packages : List (ResolvedPackage × List Size))
      (protocols : List (ResolvedDescription × List Size))

def ResolvedDescription.source : ResolvedDescription → Description
  | .mk source .. => source

def ResolvedDescription.contract : ResolvedDescription → ProtocolContract
  | .mk d n families bindings _ _ _ => d.signature.contract n families bindings

/-- Instantiate the slot in the parent, then match the child after consuming the
leading arguments on this edge. Its live addresses do not count as source naturals. -/
def Description.fits (v : Vocabulary) (n : Nat) (families : List Ty) (bindings : List (List OperationKey))
    (slots : List (Resolved × List Size)) (packages : List (ResolvedPackage × List Size))
    (protocols : List (ResolvedDescription × List Size)) (d : Description) : Bool :=
  d.toHeader.fits v n families bindings slots packages &&
  protocols.length == d.protocols.length &&
  (d.protocols.zip protocols).all fun (slot, value, leading) =>
    leadingInScope n value.contract.decision.naturals leading &&
    (value.contract.atLeading n leading).fills (slot.contract n families bindings)

mutual

/-- A description is executable only when every dependency was checked in program mode. No
filler of its slots or of its packages makes a handle (`fillersMakeNoHandle`), and its own
bodies make none, since a description provides no kind: so the programs that projection gives
from a checked description make no handle
(`Demonstrandum.Provenance.program_makesNoHandle`). -/
def ResolvedDescription.checked (v : Vocabulary) : ResolvedDescription → Bool
  | .mk d n families bindings slots packages protocols =>
    v.holds d.vocabulary && passed d.check &&
    d.fits v n families bindings slots packages protocols &&
    checkedAll v false slots && checkedPackages v false packages &&
    fillersMakeNoHandle slots && packagesMakeNoHandle packages && checkedProtocols v protocols

def checkedProtocols (v : Vocabulary) : List (ResolvedDescription × List Size) → Bool
  | [] => true
  | (filler, _) :: rest => filler.checked v && checkedProtocols v rest

end

/-- The uncached reading of a child at any requested group or decision. -/
abbrev ProtocolView := Request → Except ProjectError Resolved

/-- Bind the generated slot at this occurrence. Keep its leading arguments on the edge. -/
def ProjectedCall.bind (children : List (ProtocolView × List Size)) (call : ProjectedCall) :
    Except ProjectError (Resolved × List Size) := do
  let some (emit, leading) := children[call.site.protocol]? | throw (.call call.site.protocol)
  return (← emit call.request, leading)

/-- Turn a generated definition into code in hand. Use the list that supplied the
signatures of the appended slots. -/
def Description.materialize (d : Description) (n : Nat) (families : List Ty)
    (bindings : List (List OperationKey)) (slots : List (Resolved × List Size))
    (packages : List (ResolvedPackage × List Size))
    (children : List (ProtocolView × List Size)) (request : Request) :
    Except ProjectError Resolved := do
  let result ← request.generate d
  let calls ← result.children.mapM (ProjectedCall.bind children)
  return .mk result.code n families bindings (slots ++ calls) packages

mutual

/-- Reference semantics of projection over a finite expansion. The store checks the
root before selecting programs and verifies the emitted code as well. -/
def ResolvedDescription.emit : ResolvedDescription → ProtocolView
  | .mk d n families bindings slots packages protocols =>
    d.materialize n families bindings slots packages (protocolViews protocols)

def protocolViews : List (ResolvedDescription × List Size) → List (ProtocolView × List Size)
  | [] => []
  | (child, leading) :: rest => (child.emit, leading) :: protocolViews rest

end

theorem ResolvedDescription.emit_canonical (d : ResolvedDescription) (request : Request) :
    d.emit (request.canonical d.source.signature) = d.emit request := by
  cases d
  simp only [emit, source, Description.materialize, Request.generate_canonical]

/-- Ordinary code checking on the reference emission. This does not validate the
source, unused protocol slots or any store association. -/
def ResolvedDescription.program? (v : Vocabulary) (request : Request) (d : ResolvedDescription) :
    Option Resolved := do
  let code ← (d.emit request).toOption
  if code.checked v then some code else none

theorem ResolvedDescription.program_spec {v : Vocabulary} {request : Request}
    {d : ResolvedDescription} {r : Resolved} :
    d.program? v request = some r ↔ d.emit request = .ok r ∧ r.checked v = true := by
  unfold program?
  cases d.emit request with
  | error => simp [Except.toOption]
  | ok code =>
    cases h : code.checked v <;> simp [Except.toOption, h] <;>
      first | rintro rfl; assumption | rintro ⟨rfl, h'⟩; contradiction

/-- Recover the check on the joint source independently of any selection. -/
theorem ResolvedDescription.typed_of_checked {v : Vocabulary} {d : ResolvedDescription}
    (valid : d.checked v = true) : d.source.typed = .ok () := by
  cases d with
  | mk source n fs bs slots pkgs children =>
    simp only [checked, Bool.and_eq_true] at valid
    obtain ⟨⟨⟨⟨⟨⟨⟨_, accepted⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := valid
    change source.typed = _
    cases h : source.typed with
    | ok => rfl
    | error => simp [Description.check, h, bind, Except.bind, passed] at accepted

/-- The code selected at a request comes from precisely this projection and passes
the ordinary check. This lets a client apply the execution laws without opening the
instance or reconstructing the bindings of its slots. -/
theorem ResolvedDescription.program_origin {v : Vocabulary} {request : Request}
    {d : ResolvedDescription} {r : Resolved} (selected : d.program? v request = some r) :
    (request.generate d.source).map Projection.code = .ok r.source ∧ r.checked v = true := by
  obtain ⟨emitted, checked⟩ := program_spec.mp selected
  refine ⟨?_, checked⟩
  cases d with
  | mk source n fs bs slots pkgs children =>
    simp only [emit, Description.materialize, bind, Except.bind, pure, Except.pure] at emitted
    change (request.generate source).map _ = _
    cases h : request.generate source <;> simp only [h] at emitted
    · contradiction
    split at emitted <;> cases emitted
    rfl

/-- The signature of a selected program is the request's signature of the description, read at
the instance. -/
theorem ResolvedDescription.program_signature {v : Vocabulary} {request : Request}
    {source : Description} {own : Nat} {families : List Ty}
    {bindings : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    {protocols : List (ResolvedDescription × List Size)} {r : Resolved}
    (selected : (ResolvedDescription.mk source own families bindings slots packages
      protocols).program? v request = some r) :
    r.signature = (request.signature source.signature).atInstance own families bindings := by
  obtain ⟨emitted, _⟩ := program_spec.mp selected
  simp only [emit, Description.materialize, bind, Except.bind, pure, Except.pure] at emitted
  cases built : request.generate source <;> simp only [built] at emitted
  · contradiction
  split at emitted <;> cases emitted
  simp only [Resolved.signature, (Request.generate_header built).2.1]

end

end Quod.Datum
