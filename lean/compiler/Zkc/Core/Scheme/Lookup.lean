module

public import Zkc.Core.Scheme.Refs
public import Zkc.Core.Scheme.Leaves
public import Zkc.Core.Scheme.Draws
public import Zkc.Core.Scheme.Identity
public import Zkc.Core.Scheme.Commit

@[expose] public section

/-!
The lookup of a module's members by slot (a suite's decoder also by the law of the coin), how
a coin is drawn under a suite (`findCoinDraw`), and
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

/-- **The member of a commitment module for a request of a form**: a definition that the module
names at the form's slot, a function with no requirement from what the form's member takes to
what it gives. A member that is generic in the number of rows is one definition for each
number, and this finds the one at the form's number by its signature. -/
def findCommitMember (a : Admitted V) (scheme : ModuleRef) (form : CommitForm V) :
    Option (SafeFnRef V a.program.headers.fns form.ins [form.out]) :=
  findSlotMember scheme form.slot fun defKey => findSafeFnRef a defKey form.ins [form.out]

/-- **The `answer` of a commit line's kind**, by its key: a function with no requirement from
a data and a position to a row, with those three types as its header has them. -/
def findCommitAnswer (a : Admitted V) (key : Key) :
    Option ((data : V.Ty) × (position : V.Ty) × (row : V.Ty) ×
      SafeFnRef V a.program.headers.fns [data, position] [row]) := do
  let .fn (hdr := hdr) member ← a.program.find key | none
  match hIn : hdr.ins, hOut : hdr.outs with
  | [data, position], [row] =>
      let ⟨hUncond⟩ ← guardEq hdr.summary.requires []
      pure ⟨data, position, row, ⟨hdr, member, hIn, hOut, hUncond⟩⟩
  | _, _ => none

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

/-- Resolve `SuiteSlot.absorb : [stateTy, .seq unitTy none] → [stateTy]`. -/
def findSuiteAbsorb (a : Admitted V) (suite : ModuleRef) (stateTy : V.Ty) :
    Option ((unitTy : V.Ty) ×
      TypedFnRef V a.program.headers.fns [stateTy, .seq unitTy none] [stateTy]) :=
  findSlotMember suite SuiteSlot.absorb fun defKey => do
    let .fn (hdr := hdr) member ← a.program.find defKey | none
    match hIn : hdr.ins, hOut : hdr.outs with
    | [stIn, .seq unitTy none], [stOut] =>
        let ⟨hSt1⟩ ← guardEq stIn stateTy
        let ⟨hSt2⟩ ← guardEq stOut stateTy
        let ⟨hUncond⟩ ← guardEq hdr.summary.requires []
        let ⟨hStop⟩ ← guardEq hdr.canStop false
        pure ⟨unitTy, ⟨hdr, member, by rw [hIn, hSt1], by rw [hOut, hSt2], hUncond, hStop⟩⟩
    | _, _ => none

/-- What a `squeeze` at a count gives: the state after the draw and the units of the draw. -/
abbrev squeezed (stateTy unitTy : V.Ty) (count : Nat) : V.Ty :=
  .tuple (.cons stateTy (.cons (.seq unitTy (some count)) .nil))

/-- Resolve `SuiteSlot.squeeze` at a count: `[stateTy] → [(stateTy, .seq unitTy (some count))]`. -/
def findSuiteSqueeze (a : Admitted V) (suite : ModuleRef) (stateTy unitTy : V.Ty) (count : Nat) :
    Option (TypedFnRef V a.program.headers.fns [stateTy] [squeezed stateTy unitTy count]) :=
  findSlotMember suite SuiteSlot.squeeze fun defKey =>
    findTypedFnRef a defKey [stateTy] [squeezed stateTy unitTy count]

/-- A definition as a decoder at a type: a function from the units of one draw, of some count,
to a variant of the alternatives `decodeAlternatives τ`, with no condition and no stop; its
bound is the declared one of its key, or `1`. -/
def findDecoderAt (a : Admitted V) (bounds : List (Key × Nat)) (unitTy τ : V.Ty) (defKey : Key) :
    Option (Decoder V a.program.headers.fns unitTy τ) := do
  let .fn (hdr := hdr) member ← a.program.find defKey | none
  match hIn : hdr.ins, hOut : hdr.outs with
  | [.seq unit (some count)], [.variant option alternatives] =>
      let ⟨hUnit⟩ ← guardEq unit unitTy
      let ⟨hAlternatives⟩ ← guardEq alternatives (decodeAlternatives τ)
      let ⟨hUncond⟩ ← guardEq hdr.summary.requires []
      let ⟨hStop⟩ ← guardEq hdr.canStop false
      pure ⟨count, option,
        ⟨hdr, member, by rw [hIn, hUnit], by rw [hOut, hAlternatives], hUncond, hStop⟩,
        (bounds.lookup defKey).getD 1⟩
  | _, _ => none

/-- The suite's decoder with a result type, bound to no law: the first member at
`SuiteSlot.decode` that is a decoder at the type. -/
def findSuiteDecoder (a : Admitted V) (suite : ModuleRef) (bounds : List (Key × Nat))
    (unitTy τ : V.Ty) : Option (Decoder V a.program.headers.fns unitTy τ) :=
  findSlotMember suite SuiteSlot.decode (findDecoderAt a bounds unitTy τ)

/-- The suite's decoder that is bound to a law (`suite.lawMembers`), at the law's type: none
where the suite binds no decoder to the law; where it binds one, the first binding that is a
decoder at the type, or nothing. A suite may bind one law twice. -/
def findSuiteLawDecoder (enc : VocabEncoder V) (a : Admitted V) (suite : ModuleRef)
    (bounds : List (Key × Nat)) (unitTy : V.Ty) (law : V.LawKey) (τ : V.Ty) :
    Option (Option (Decoder V a.program.headers.fns unitTy τ)) :=
  if suite.lawMembers.any
      (fun entry => entry.1 = SuiteSlot.decode ∧ entry.2.1 = enc.lawKey law) then
    some (findLawSlotMember suite SuiteSlot.decode (enc.lawKey law)
      (findDecoderAt a bounds unitTy τ))
  else none

/-- **How a value of a type is drawn under a suite**: the plan of the type
(`DrawPlan.of`), with the suite's decoder of each type at which the plan reads one. None where
a part has no decoder. -/
def findDraw (a : Admitted V) (suite : ModuleRef) (bounds : List (Key × Nat)) (unitTy τ : V.Ty) :
    Option (Draw V a.program.headers.fns unitTy τ) :=
  (DrawPlan.of unitTy τ).fill fun result _ => findSuiteDecoder a suite bounds unitTy result

/-- **How a coin of a law is drawn under a suite**: by the decoder that the suite binds to the
law, where it binds one; by the coin's type otherwise (`findDraw`). -/
def findCoinDraw (enc : VocabEncoder V) (a : Admitted V) (suite : ModuleRef)
    (bounds : List (Key × Nat)) (unitTy : V.Ty) (law : V.LawKey) (τ : V.Ty) :
    Option (Draw V a.program.headers.fns unitTy τ) :=
  match findSuiteLawDecoder enc a suite bounds unitTy law τ with
  | some bound => bound.map .decoded
  | none => findDraw a suite bounds unitTy τ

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

/-- The reader of a leaf: a member of a module at a slot that takes the units and gives a
variant of the alternatives `readAlternatives τ`, under the key of the program's declaration
of that variant, with no condition and no stop. -/
def findLeafRead (a : Admitted V) (module : ModuleRef) (slot : Key) (unitTy τ : V.Ty) :
    Option ((option : Key) × TypedFnRef V a.program.headers.fns [.seq unitTy none]
      [.variant option (readAlternatives τ)]) :=
  findSlotMember module slot fun defKey => do
    let .fn (hdr := hdr) member ← a.program.find defKey | none
    match hOut : hdr.outs with
    | [.variant option alternatives] =>
        let ⟨hAlternatives⟩ ← guardEq alternatives (readAlternatives τ)
        let ⟨hIn⟩ ← guardEq hdr.ins [.seq unitTy none]
        let ⟨hUncond⟩ ← guardEq hdr.summary.requires []
        let ⟨hStop⟩ ← guardEq hdr.canStop false
        pure ⟨option, ⟨hdr, member, hIn, by rw [hOut, hAlternatives], hUncond, hStop⟩⟩
    | _ => none

/-- **The leaf at a leaf type that a module names under two slots**: its writer
`[τ] → [.seq unitTy none]` and its reader. -/
def findLeaf (a : Admitted V) (module : ModuleRef) (writeSlot readSlot : Key) (unitTy τ : V.Ty) :
    Option (LeafRef V a.program.headers.fns unitTy τ) := do
  let write ← findSlotMember module writeSlot fun defKey =>
    findTypedFnRef a defKey [τ] [.seq unitTy none]
  let read ← findLeafRead a module readSlot unitTy τ
  pure ⟨write, read.1, read.2⟩

/-- The leaf of a layout at a leaf type. -/
def findLayoutLeaf (a : Admitted V) (layout : ModuleRef) (unitTy τ : V.Ty) :
    Option (LeafRef V a.program.headers.fns unitTy τ) :=
  findLeaf a layout LayoutSlot.write LayoutSlot.read unitTy τ

/-- The leaf of a suite's unit layout at a leaf type. -/
def findSuiteLeaf (a : Admitted V) (suite : ModuleRef) (unitTy τ : V.Ty) :
    Option (LeafRef V a.program.headers.fns unitTy τ) :=
  findLeaf a suite SuiteSlot.unitWrite SuiteSlot.unitRead unitTy τ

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
    | .event _ cls _ _ rest =>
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
    | .event key cls ins τ rest =>
        let need := drawAfter || Shape.hasHeardDraw prover verifier rename rest
        (⟨⟨through, key⟩, cls.rename rename, ins, τ⟩, need) ::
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

mutual
  /-- The events that the raw pass pairs with a flag are the shape's events, in order. -/
  theorem Shape.eventsWithAbsorbRaw_events (prover verifier : Role) :
      ∀ (s : Shape V) (through : List Key) (rename : Role → Role) (drawAfter : Bool),
        (Shape.eventsWithAbsorbRaw prover verifier through rename drawAfter s).map (·.1) =
          s.events through rename
    | .nil, _, _, _ => rfl
    | .event _ _ _ _ rest, through, rename, drawAfter => by
        simp only [Shape.eventsWithAbsorbRaw, Shape.events, List.map_cons,
          Shape.eventsWithAbsorbRaw_events prover verifier rest]
    | .choice _ _ arms rest, through, rename, drawAfter => by
        simp only [Shape.eventsWithAbsorbRaw, Shape.events, List.map_append,
          Shapes.eventsWithAbsorbRaw_events prover verifier arms,
          Shape.eventsWithAbsorbRaw_events prover verifier rest]
    | .loop _ _ body rest, through, rename, drawAfter => by
        simp only [Shape.eventsWithAbsorbRaw, Shape.events, List.map_append,
          Shape.eventsWithAbsorbRaw_events prover verifier body,
          Shape.eventsWithAbsorbRaw_events prover verifier rest]
    | .apply _ _ _ inner rest, through, rename, drawAfter => by
        simp only [Shape.eventsWithAbsorbRaw, Shape.events, List.map_append,
          Shape.eventsWithAbsorbRaw_events prover verifier inner,
          Shape.eventsWithAbsorbRaw_events prover verifier rest]
    | .block _ _ body rest, through, rename, drawAfter => by
        simp only [Shape.eventsWithAbsorbRaw, Shape.events, List.map_append,
          Shape.eventsWithAbsorbRaw_events prover verifier body,
          Shape.eventsWithAbsorbRaw_events prover verifier rest]
    | .guard _ _ _ rest, through, rename, drawAfter => by
        simp only [Shape.eventsWithAbsorbRaw, Shape.events,
          Shape.eventsWithAbsorbRaw_events prover verifier rest]
    | .attempt _ _ body rest, through, rename, drawAfter => by
        simp only [Shape.eventsWithAbsorbRaw, Shape.events, List.map_append,
          Shape.eventsWithAbsorbRaw_events prover verifier body,
          Shape.eventsWithAbsorbRaw_events prover verifier rest]

  theorem Shapes.eventsWithAbsorbRaw_events (prover verifier : Role) :
      ∀ (ss : Shapes V) (through : List Key) (rename : Role → Role) (drawAfter : Bool),
        (Shapes.eventsWithAbsorbRaw prover verifier through rename drawAfter ss).map (·.1) =
          ss.events through rename
    | .nil, _, _, _ => rfl
    | .cons arm rest, through, rename, drawAfter => by
        simp only [Shapes.eventsWithAbsorbRaw, Shapes.events, List.map_append,
          Shape.eventsWithAbsorbRaw_events prover verifier arm,
          Shapes.eventsWithAbsorbRaw_events prover verifier rest]
end

/-- The closure of the flags changes no event. -/
theorem closeAbsorbSites_events (prover verifier : Role) (es : List (ShapeEvent V × Bool)) :
    (closeAbsorbSites prover verifier es).map (·.1) = es.map (·.1) := by
  simp only [closeAbsorbSites, List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp]
  split
  · split <;> rfl
  · rfl

/-- **The events that are paired with whether the transcript absorbs them are the shape's
events, in order**: what is decided of each of the one list is decided of each of the
other. -/
theorem Shape.eventsWithAbsorb_events (prover verifier : Role) (through : List Key)
    (rename : Role → Role) (drawAfter : Bool) (s : Shape V) :
    (s.eventsWithAbsorb prover verifier through rename drawAfter).map (·.1) =
      s.events through rename := by
  unfold Shape.eventsWithAbsorb
  rw [closeAbsorbSites_events, Shape.eventsWithAbsorbRaw_events]

end

end Zkc.Core
