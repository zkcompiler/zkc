module

public import Zkc.Core.Scheme.Refs
public import Zkc.Core.Scheme.Leaves
public import Zkc.Core.Scheme.Identity

@[expose] public section

/-!
The lookup of a module's members by slot (a suite's `derive` also by the law of the coin), and
which of a shape's messages the transcript absorbs: the trailing messages after the last
challenge are not absorbed (Chiesa and Orrù (2025), Construction 4.3).
-/

namespace Zkc.Core

/-! ## Module lookup helpers -/

section
variable {V : Vocabulary}

/-- Decide equality inside `Option`, returning a proof witness in `PLift`. -/
def guardEq {α : Type} [DecidableEq α] (a b : α) : Option (PLift (a = b)) :=
  if h : a = b then some ⟨h⟩ else none

/-- Resolve a concrete total unconditional function reference by key and exact signature. -/
def findTypedFnRef (a : Admitted V) (key : Key) (ins outs : List V.Ty) :
    Option (TypedFnRef V a.program.headers.fns ins outs) := do
  let .fn (hdr := hdr) member ← a.program.find key | none
  let ⟨hIn⟩ ← guardEq hdr.ins ins
  let ⟨hOut⟩ ← guardEq hdr.outs outs
  let ⟨hUncond⟩ ← guardEq hdr.summary.requires []
  let ⟨hStop⟩ ← guardEq hdr.canStop false
  pure ⟨hdr, member, hIn, hOut, hUncond, hStop⟩

/-- Resolve a potentially-stopping unconditional function reference by key and exact signature. -/
def findSafeFnRef (a : Admitted V) (key : Key) (ins outs : List V.Ty) :
    Option (SafeFnRef V a.program.headers.fns ins outs) := do
  let .fn (hdr := hdr) member ← a.program.find key | none
  let ⟨hIn⟩ ← guardEq hdr.ins ins
  let ⟨hOut⟩ ← guardEq hdr.outs outs
  let ⟨hUncond⟩ ← guardEq hdr.summary.requires []
  pure ⟨hdr, member, hIn, hOut, hUncond⟩

/-- Find the first member of `m` at `slot` matching a predicate `pick`. -/
def findSlotMember {α : Type} (m : ModuleRef) (slot : Key) (pick : Key → Option α) : Option α :=
  m.members.findSome? fun (s, defKey) => if s = slot then pick defKey else none

/-- Find the first law-specific member of `m` at `(slot, lawBytes)` matching `pick`. -/
def findLawSlotMember {α : Type} (m : ModuleRef) (slot : Key) (lawBytes : List Nat)
    (pick : Key → Option α) : Option α :=
  m.lawMembers.findSome? fun (s, lb, defKey) =>
    if s = slot ∧ lb = lawBytes then pick defKey else none

/-- Resolve `SuiteSlot.start : [bytesTy] → [stateTy]`. -/
def findSuiteStart (a : Admitted V) (suite : ModuleRef) :
    Option ((stateTy : V.Ty) × TypedFnRef V a.program.headers.fns [bytesTy] [stateTy]) :=
  findSlotMember suite SuiteSlot.start fun defKey => do
    let .fn (hdr := hdr) member ← a.program.find defKey | none
    match hIn : hdr.ins, hOut : hdr.outs with
    | [inTy], [stateTy] =>
        let ⟨hBytes⟩ ← guardEq inTy bytesTy
        let ⟨hUncond⟩ ← guardEq hdr.summary.requires []
        let ⟨hStop⟩ ← guardEq hdr.canStop false
        pure ⟨stateTy, ⟨hdr, member, by rw [hIn, hBytes], hOut, hUncond, hStop⟩⟩
    | _, _ => none

/-- Resolve `SuiteSlot.absorb : [stateTy, bytesTy, .seq unitTy none] → [stateTy]`. -/
def findSuiteAbsorb (a : Admitted V) (suite : ModuleRef) (stateTy : V.Ty) :
    Option ((unitTy : V.Ty) ×
      TypedFnRef V a.program.headers.fns [stateTy, bytesTy, .seq unitTy none] [stateTy]) :=
  findSlotMember suite SuiteSlot.absorb fun defKey => do
    let .fn (hdr := hdr) member ← a.program.find defKey | none
    match hIn : hdr.ins, hOut : hdr.outs with
    | [stIn, lblIn, .seq unitTy none], [stOut] =>
        let ⟨hSt1⟩ ← guardEq stIn stateTy
        let ⟨hLbl⟩ ← guardEq lblIn bytesTy
        let ⟨hSt2⟩ ← guardEq stOut stateTy
        let ⟨hUncond⟩ ← guardEq hdr.summary.requires []
        let ⟨hStop⟩ ← guardEq hdr.canStop false
        pure ⟨unitTy, ⟨hdr, member, by rw [hIn, hSt1, hLbl], by rw [hOut, hSt2], hUncond, hStop⟩⟩
    | _, _ => none

/-- Resolve `SuiteSlot.encode : [τ] → [.seq unitTy none]`. -/
def findSuiteEncode (a : Admitted V) (suite : ModuleRef) (unitTy τ : V.Ty) :
    Option (TypedFnRef V a.program.headers.fns [τ] [.seq unitTy none]) :=
  findSlotMember suite SuiteSlot.encode fun defKey =>
    findTypedFnRef a defKey [τ] [.seq unitTy none]

/-- The suite's member `SuiteSlot.derive : (stateTy :: bytesTy :: drawIns) → [τ, stateTy]` for
a law: by the law where the suite binds the law (`suite.lawMembers`), and by the slot alone
where it does not. Where the suite binds the law and no binding of it is a definition of the
signature there is none: the member bound to no law is not taken in its place. A suite may
bind one law twice; the first binding with the signature is the member. -/
def findSuiteDerive (enc : VocabEncoder V) (a : Admitted V) (suite : ModuleRef)
    (stateTy : V.Ty) (law : V.LawKey) (drawIns : List V.Ty) (τ : V.Ty) :
    Option (TypedFnRef V a.program.headers.fns (stateTy :: bytesTy :: drawIns) [τ, stateTy]) :=
  if suite.lawMembers.any (fun entry => entry.1 = SuiteSlot.derive ∧ entry.2.1 = enc.lawKey law) then
    findLawSlotMember suite SuiteSlot.derive (enc.lawKey law) fun key =>
      findTypedFnRef a key (stateTy :: bytesTy :: drawIns) [τ, stateTy]
  else
    findSlotMember suite SuiteSlot.derive fun key =>
      findTypedFnRef a key (stateTy :: bytesTy :: drawIns) [τ, stateTy]

/-- Determine the layout's unit type from its `LayoutSlot.write` / `LayoutSlot.read` entries,
defaulting to `byteTy` when the module has no typed entries. Requires a non-linear unit type. -/
def findLayoutUnit (a : Admitted V) (layout : ModuleRef) :
    Option ((unitTy : V.Ty) × PLift (Ty.isLinear V unitTy = false)) :=
  let inferred : Option V.Ty :=
    (findSlotMember layout LayoutSlot.write fun defKey =>
      match a.program.find defKey with
      | some (.fn (hdr := hdr) _) =>
          match hdr.outs with
          | [.seq unitTy none] => some unitTy
          | _ => none
      | _ => none) <|>
    (findSlotMember layout LayoutSlot.read fun defKey =>
      match a.program.find defKey with
      | some (.fn (hdr := hdr) _) =>
          match hdr.ins with
          | [.seq unitTy none] => some unitTy
          | _ => none
      | _ => none)
  let u := inferred.getD byteTy
  if hfree : Ty.isLinear V u = false then some ⟨u, ⟨hfree⟩⟩ else none

/-- The reader of a leaf: a member of the layout at `LayoutSlot.read` that takes the units and
gives a variant of the alternatives `readAlternatives τ`, under the key of the program's
declaration of that variant, with no condition and no stop. -/
def findLayoutRead (a : Admitted V) (layout : ModuleRef) (unitTy τ : V.Ty) :
    Option ((option : Key) × TypedFnRef V a.program.headers.fns [.seq unitTy none]
      [.variant option (readAlternatives τ)]) :=
  findSlotMember layout LayoutSlot.read fun defKey => do
    let .fn (hdr := hdr) member ← a.program.find defKey | none
    match hOut : hdr.outs with
    | [.variant option alternatives] =>
        let ⟨hAlternatives⟩ ← guardEq alternatives (readAlternatives τ)
        let ⟨hIn⟩ ← guardEq hdr.ins [.seq unitTy none]
        let ⟨hUncond⟩ ← guardEq hdr.summary.requires []
        let ⟨hStop⟩ ← guardEq hdr.canStop false
        pure ⟨option, ⟨hdr, member, hIn, by rw [hOut, hAlternatives], hUncond, hStop⟩⟩
    | _ => none

/-- **The leaf of a layout at a leaf type**: its writer `[τ] → [.seq unitTy none]` and its
reader. -/
def findLayoutLeaf (a : Admitted V) (layout : ModuleRef) (unitTy τ : V.Ty) :
    Option (LeafRef V a.program.headers.fns unitTy τ) := do
  let write ← findSlotMember layout LayoutSlot.write fun defKey =>
    findTypedFnRef a defKey [τ] [.seq unitTy none]
  let read ← findLayoutRead a layout unitTy τ
  pure ⟨write, read.1, read.2⟩

/-- Resolve `LayoutSlot.equal : [τ, τ] → [.bool]`. -/
def findLayoutEqual (a : Admitted V) (layout : ModuleRef) (τ : V.Ty) :
    Option (TypedFnRef V a.program.headers.fns [τ, τ] [.bool]) :=
  findSlotMember layout LayoutSlot.equal fun defKey =>
    findTypedFnRef a defKey [τ, τ] [.bool]

/-! ## Trailing-message absorption analysis (Chiesa and Orrù (2025), Construction 4.3) -/

mutual
  /-- Whether `s` contains any verifier-owned coin draw heard by `prover` under role renaming
  `rename`. -/
  def Shape.hasHeardDraw (prover verifier : Role) (rename : Role → Role) : Shape V → Bool
    | .nil => false
    | .event _ cls _ rest =>
        (match cls.rename rename with
         | .given (.coin _) owner hearers => decide (owner = verifier ∧ prover ∈ hearers)
         | _ => false) || Shape.hasHeardDraw prover verifier rename rest
    | .choice _ _ arms rest =>
        Shapes.hasHeardDraw prover verifier rename arms ||
          Shape.hasHeardDraw prover verifier rename rest
    | .loop _ _ body rest =>
        Shape.hasHeardDraw prover verifier rename body ||
          Shape.hasHeardDraw prover verifier rename rest
    | .apply _ _ roles inner rest =>
        Shape.hasHeardDraw prover verifier (fun j => rename ((RoleMap.ofRoles roles).to j)) inner ||
          Shape.hasHeardDraw prover verifier rename rest
    | .block _ _ body rest =>
        Shape.hasHeardDraw prover verifier rename body ||
          Shape.hasHeardDraw prover verifier rename rest
    | .guard _ _ _ rest => Shape.hasHeardDraw prover verifier rename rest
    | .attempt _ _ body rest =>
        Shape.hasHeardDraw prover verifier rename body ||
          Shape.hasHeardDraw prover verifier rename rest

  def Shapes.hasHeardDraw (prover verifier : Role) (rename : Role → Role) : Shapes V → Bool
    | .nil => false
    | .cons arm rest =>
        Shape.hasHeardDraw prover verifier rename arm ||
          Shapes.hasHeardDraw prover verifier rename rest
end

mutual
  /-- Raw structural pass pairing every `ShapeEvent` of `s` with a boolean indicating whether a
  verifier draw heard by `prover` can occur after it (conservatively `true` inside any loop
  containing a draw). -/
  def Shape.eventsWithAbsorbRaw (prover verifier : Role) (through : List Key) (rename : Role → Role)
      (drawAfter : Bool) : Shape V → List (ShapeEvent V × Bool)
    | .nil => []
    | .event key cls τ rest =>
        let need := drawAfter || Shape.hasHeardDraw prover verifier rename rest
        (⟨⟨through, key⟩, cls.rename rename, τ⟩, need) ::
          Shape.eventsWithAbsorbRaw prover verifier through rename drawAfter rest
    | .choice _ _ arms rest =>
        let afterArm := drawAfter || Shape.hasHeardDraw prover verifier rename rest
        Shapes.eventsWithAbsorbRaw prover verifier through rename afterArm arms ++
          Shape.eventsWithAbsorbRaw prover verifier through rename drawAfter rest
    | .loop _ _ body rest =>
        let afterBody := drawAfter || Shape.hasHeardDraw prover verifier rename rest ||
          Shape.hasHeardDraw prover verifier rename body
        Shape.eventsWithAbsorbRaw prover verifier through rename afterBody body ++
          Shape.eventsWithAbsorbRaw prover verifier through rename drawAfter rest
    | .apply key _ roles inner rest =>
        let afterInner := drawAfter || Shape.hasHeardDraw prover verifier rename rest
        Shape.eventsWithAbsorbRaw prover verifier (through ++ [key])
            (fun j => rename ((RoleMap.ofRoles roles).to j)) afterInner inner ++
          Shape.eventsWithAbsorbRaw prover verifier through rename drawAfter rest
    | .block _ _ body rest =>
        let afterBody := drawAfter || Shape.hasHeardDraw prover verifier rename rest
        Shape.eventsWithAbsorbRaw prover verifier through rename afterBody body ++
          Shape.eventsWithAbsorbRaw prover verifier through rename drawAfter rest
    | .guard _ _ _ rest =>
        Shape.eventsWithAbsorbRaw prover verifier through rename drawAfter rest
    | .attempt _ _ body rest =>
        let afterBody := drawAfter || Shape.hasHeardDraw prover verifier rename rest
        Shape.eventsWithAbsorbRaw prover verifier through rename afterBody body ++
          Shape.eventsWithAbsorbRaw prover verifier through rename drawAfter rest

  def Shapes.eventsWithAbsorbRaw (prover verifier : Role) (through : List Key) (rename : Role → Role)
      (drawAfter : Bool) : Shapes V → List (ShapeEvent V × Bool)
    | .nil => []
    | .cons arm rest =>
        Shape.eventsWithAbsorbRaw prover verifier through rename drawAfter arm ++
          Shapes.eventsWithAbsorbRaw prover verifier through rename drawAfter rest
end

/-- Monotonic closure of absorption flags over `(site, kind, ty)`: if any prover→verifier flow at
`(site, kind, ty)` precedes a heard draw (e.g. across blocks of a stepped loop that reuse a key),
every occurrence of `(site, kind, ty)` is absorbed uniformly on both prover and verifier. -/
def closeAbsorbSites (prover verifier : Role) (es : List (ShapeEvent V × Bool)) :
    List (ShapeEvent V × Bool) :=
  let absorbed : List (Site × FlowKind × V.Ty) := es.filterMap fun p =>
    if p.2 then
      match p.1.cls with
      | .flow kind giver getters =>
          if giver = prover ∧ verifier ∈ getters then some (p.1.site, kind, p.1.τ) else none
      | _ => none
    else none
  es.map fun p =>
    match p.1.cls with
    | .flow kind giver getters =>
        if giver = prover ∧ verifier ∈ getters then
          (p.1, decide ((p.1.site, kind, p.1.τ) ∈ absorbed))
        else p
    | _ => p

/-- Enumerate every `ShapeEvent` of `s` paired with a site-consistent boolean indicating whether
a verifier draw heard by `prover` can occur after it. Trailing prover messages with
`needAbsorb = false` are not hashed into the transcript (Chiesa and Orrù (2025), Construction 4.3). -/
def Shape.eventsWithAbsorb (prover verifier : Role) (through : List Key) (rename : Role → Role)
    (drawAfter : Bool) (s : Shape V) : List (ShapeEvent V × Bool) :=
  closeAbsorbSites prover verifier (Shape.eventsWithAbsorbRaw prover verifier through rename drawAfter s)

end

end Zkc.Core
