module

public import Zkc.Core.Scheme.Scopes
public import Zkc.Core.Scheme.Identity
public import Zkc.Core.Scheme.Roles

@[expose] public section

/-!
The checks of a scheme's declaration against its entry, and the bytes of its session.

Each check refuses what it does not accept: the fields of a declaration that no line takes yet,
the fields of an interactive scheme, the scope of the retry and of the guards with the reason
`abort`, and the sites that a layout carries or recovers. `resolveSessionBytes` gives the
bytes that a derived scheme's transcript starts on: a tag, then the scheme's identity. They
are read by the resolution of a scheme into its lines, which has one check of who takes part
in an event for both constructions.

Beside them: the two roles of a scheme are not one role (`proverAndVerifier_apart`), and
whether no function of a program has a guard of the reason `abort` (`Defs.fnsNoAbort`), from
which no function stops with that reason (`Scheme/FunctionStops.lean`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- The two roles that `onlineParties` gives are not one role. -/
theorem onlineParties_apart {hdr : ProtocolHeader V} {kinds : List RoleKind}
    {interactive : Bool} {prover : Option Role} {p v : Role}
    (found : onlineParties hdr kinds interactive prover = some (p, v)) : p ≠ v := by
  unfold onlineParties at found
  split at found
  · rename_i a b online
    have distinct : [a, b].Nodup :=
      online ▸ List.Nodup.sublist List.filter_sublist (distinctBelow kinds.length)
    have apart : a ≠ b := fun same =>
      (List.nodup_cons.mp distinct).1 (same ▸ List.mem_singleton_self a)
    have other : ∀ x : Role, x ≠ (if x = a then b else a) := by
      intro x
      split
      · rename_i same
        exact same ▸ apart
      · assumption
    dsimp only at found
    split at found
    · cases prover with
      | none => cases found
      | some q =>
          simp only [Option.bind_some] at found
          split at found
          · cases found
            exact other _
          · cases found
    · split at found
      · split at found
        · cases found
          exact other _
        · cases found
      · cases found
  · cases found

/-- The two roles of a scheme are not one role. -/
theorem proverAndVerifier_apart {hdr : ProtocolHeader V}
    {declaration : Declaration} {p v : Role}
    (found : proverAndVerifier hdr declaration = some (p, v)) : p ≠ v :=
  onlineParties_apart found

/-- Decidable list duplicate-freedom check. -/
def listNodupBool {A : Type} [DecidableEq A] : List A → Bool
  | [] => true
  | x :: xs => !decide (x ∈ xs) && listNodupBool xs

/-- A list that the check finds free of duplicates has none. -/
theorem listNodupBool_nodup {A : Type} [DecidableEq A] :
    ∀ {l : List A}, listNodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, checked => by
      simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        at checked
      exact List.nodup_cons.mpr ⟨checked.1, listNodupBool_nodup checked.2⟩

/-- **The bounds on draws that a derived construction declares are of the suite's decoders**:
each entry names a definition that the suite's module has at the slot of a decoder, bound to
a law or not, each definition once, with a bound above zero. An entry that named nothing, or
a definition twice, would change the scheme's identity and nothing else. -/
def checkDrawBounds (suite : ModuleRef) (bounds : List (Key × Nat)) : Bool :=
  listNodupBool (bounds.map (·.1)) &&
  bounds.all fun entry =>
    decide (1 ≤ entry.2) &&
      (suite.members.any (fun member =>
          decide (member.1 = SuiteSlot.decode ∧ member.2 = entry.1)) ||
        suite.lawMembers.any (fun member =>
          decide (member.1 = SuiteSlot.decode ∧ member.2.2 = entry.1)))

/-- Fail-closed validation of `declaration`: rejects unsupported declaration fields (`grinds`,
`pins`) and mismatched role-kind counts instead of silently ignoring them. -/
def checkDeclarationSupported (hdr : ProtocolHeader V) (declaration : Declaration) : Bool :=
  decide (declaration.kinds.length = hdr.roles) &&
  declaration.grinds.isEmpty &&
  declaration.pins.isEmpty

/-- Fail-closed validation of interactive-scheme declaration fields: rejects `layout`, `samples`,
`commits`,
fewer than two online roles, or an out-of-range / non-online declared `prover`. -/
def checkInteractive (declaration : Declaration) : Bool :=
  let onlineCount :=
    ((List.range declaration.kinds.length).filter
      (fun i => declaration.kinds[i]? == some .online)).length
  declaration.layout.isNone &&
  declaration.samples.isEmpty &&
  declaration.commits.isEmpty &&
  decide (2 ≤ onlineCount) &&
  declaration.prover.all (fun p => declaration.kinds[p]? == some .online)

/-- Check retry/abort scope for an interactive scheme: no retry may be declared, and every
`abort` guard in the shape must lie inside an attempt. -/
def checkInteractiveScope (hdr : ProtocolHeader V) (declaration : Declaration) : Bool :=
  declaration.retry.isNone && (hdr.shape.abortsOutside [] false).isEmpty

/-- Check retry/abort scope for a non-interactive scheme with prover `prover`:
- when `retry = none`, every `abort` guard must lie inside an attempt;
- when `retry = some (bound, site)`, `0 < bound`, `site` must be the site of an attempt that
  `prover` alone owns (`Shape.ownsAt`), and every `abort` guard must lie inside `site`.

An attempt inside one at its own site is refused by admission (`Shape.attemptsOwned`), so the
check does not ask it again. -/
def checkNonInteractiveScope (hdr : ProtocolHeader V) (prover : Role)
    (declaration : Declaration) : Bool :=
  match declaration.retry with
  | none => (hdr.shape.abortsOutside [] false).isEmpty
  | some (bound, site) =>
      decide (0 < bound) &&
      decide (site ∈ hdr.shape.attemptSites []) &&
      hdr.shape.ownsAt prover site [] &&
      (hdr.shape.abortsOutsideTarget site [] false).isEmpty

/-- **What the check gives for a declared retry**, part by part: the bound is positive, the
site is an attempt's, the prover alone owns it, and no guard of the reason `abort` is outside
it. -/
theorem checkNonInteractiveScope_retry {hdr : ProtocolHeader V} {prover : Role}
    {declaration : Declaration} {bound : Nat} {site : Site}
    (checked : checkNonInteractiveScope hdr prover declaration = true)
    (declared : declaration.retry = some (bound, site)) :
    0 < bound ∧ site ∈ hdr.shape.attemptSites [] ∧ hdr.shape.ownsAt prover site [] = true ∧
      hdr.shape.abortsOutsideTarget site [] false = [] := by
  unfold checkNonInteractiveScope at checked
  rw [declared] at checked
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at checked
  exact ⟨checked.1.1.1, checked.1.1.2, checked.1.2, checked.2⟩

/-- Strict fail-closed validation of `layout.carry` and `layout.recover`:
1. Every carried site must be a distinct verifier→prover heard-coin site of `events`.
2. Every recovered site must be a distinct prover→verifier flow site of `events`.
3. When `layout.recover ≠ []`, the protocol shape must be straight-line (no `.choice`/`.loop`)
   and have distinct event sites so compact pre-parsing matches prover wire order unconditionally. -/
def checkLayoutSites (entry : ProtocolHeader V) (events : List (ShapeEvent V))
    (prover verifier : Role) (layout : Layout) : Bool :=
  let heardSites := events.filterMap fun e =>
    match e.cls with
    | .given (.coin _) owner hearers =>
        if owner = verifier ∧ prover ∈ hearers then some e.site else none
    | _ => none
  let flowSites := events.filterMap fun e =>
    match e.cls with
    | .flow _ giver getters =>
        if giver = prover ∧ verifier ∈ getters then some e.site else none
    | _ => none
  let carryOk := layout.carry.all (fun s => decide (s ∈ heardSites)) && listNodupBool layout.carry
  let recSites := layout.recover.map Prod.fst
  let recoverOk := recSites.all (fun s => decide (s ∈ flowSites)) && listNodupBool recSites
  let compactShapeOk :=
    if layout.recover.isEmpty then true
    else entry.shape.isStraightLine && listNodupBool (events.map (·.site))
  carryOk && recoverOk && compactShapeOk

/-- Why a session tag gives no bytes: it is empty, or a number of it is no byte. -/
inductive SessionTagRefusal where
  | empty
  | notBytes
deriving DecidableEq, Repr

/-- Why a session's tag gives no bytes, read from the tag alone: none where it gives bytes.
`resolveSessionBytes` refuses a tag exactly so (`resolveSessionBytes_refuses`). -/
def sessionTagRefusal : Option (List Nat) → Option SessionTagRefusal
  | none => none
  | some [] => some .empty
  | some (b0 :: rest) => if ∀ b, b ∈ b0 :: rest → b < 256 then none else some .notBytes

/-- Resolve the domain-separated session-identity bytes for a `.derived` scheme.
Always binds `schemeIdentity enc a declaration` (which includes `declaration.application`, entry,
suite, layout, and reachable definitions). An explicit `sessionTag` must be non-empty valid bytes
(`< 256`) and is encoded as a prefix-free domain tag ahead of `schemeIdentity`. -/
def resolveSessionBytes (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (sessionTag : Option (List Nat)) :
    Except SessionTagRefusal ((bs : List Nat) ×' (∀ b, b ∈ bs → b < 256)) :=
  let idBytes := schemeIdentity enc a declaration
  let hId := schemeIdentity_bytes enc a declaration
  match sessionTag with
  | none =>
      .ok ⟨0 :: idBytes, fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hmem
        · decide
        · exact hId b hmem⟩
  | some [] =>
      .error .empty
  | some (b0 :: rest) =>
      let tag := b0 :: rest
      if hOk : ∀ b, b ∈ tag → b < 256 then
        let tagBytes := encodeList encodeNat tag
        .ok ⟨1 :: tagBytes ++ idBytes, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hmem
          · decide
          · rcases List.mem_append.mp hmem with ht | hi
            · exact encodeList_bytes encodeNat encodeNat_bytes tag b ht
            · exact hId b hi⟩
      else
        .error .notBytes

/-- The bytes of a session are refused for the tag's own reason, and for no other. -/
theorem resolveSessionBytes_refuses (enc : VocabEncoder V) (a : Admitted V)
    (declaration : Declaration) (sessionTag : Option (List Nat)) :
    (match resolveSessionBytes enc a declaration sessionTag with
      | .ok _ => none
      | .error why => some why) = sessionTagRefusal sessionTag := by
  unfold resolveSessionBytes sessionTagRefusal
  cases sessionTag with
  | none => rfl
  | some tag =>
      cases tag with
      | nil => rfl
      | cons b0 rest =>
          dsimp only
          by_cases bytes : ∀ b, b ∈ b0 :: rest → b < 256
          · rw [dite_eq_left bytes, ite_eq_left bytes]
          · rw [dite_eq_right bytes, ite_eq_right bytes]

/-- `resolveSessionBytes` is injective: equal session bytes imply equal `sessionTag`, equal
`declaration` (including `application`), and literally equal reachable erased definitions. -/
theorem resolveSessionBytes_injective (enc : VocabEncoder V) (hEnc : enc.Injective)
    {a₁ a₂ : Admitted V} {decl₁ decl₂ : Declaration}
    {tag₁ tag₂ : Option (List Nat)} {bs : List Nat}
    {h₁ h₂ : ∀ b, b ∈ bs → b < 256}
    (hRes₁ : resolveSessionBytes enc a₁ decl₁ tag₁ = .ok ⟨bs, h₁⟩)
    (hRes₂ : resolveSessionBytes enc a₂ decl₂ tag₂ = .ok ⟨bs, h₂⟩) :
    tag₁ = tag₂ ∧ decl₁ = decl₂ ∧
      decl₁.reachedDefinitions a₁ = decl₂.reachedDefinitions a₂ := by
  unfold resolveSessionBytes at hRes₁ hRes₂
  cases tag₁ with
  | none =>
      have hBs₁ : 0 :: schemeIdentity enc a₁ decl₁ = bs := congrArg PSigma.fst (Except.ok.inj hRes₁)
      cases tag₂ with
      | none =>
          have hBs₂ : 0 :: schemeIdentity enc a₂ decl₂ = bs := congrArg PSigma.fst (Except.ok.inj hRes₂)
          have hId : schemeIdentity enc a₁ decl₁ = schemeIdentity enc a₂ decl₂ :=
            (List.cons.inj (hBs₁.trans hBs₂.symm)).2
          exact ⟨rfl, schemeIdentity_injective enc hEnc a₁ a₂ decl₁ decl₂ hId⟩
      | some t₂ =>
          cases t₂ with
          | nil => cases hRes₂
          | cons b₂ r₂ =>
              dsimp only at hRes₂
              split at hRes₂
              · have hBs₂ : 1 :: encodeList encodeNat (b₂ :: r₂) ++ schemeIdentity enc a₂ decl₂ = bs :=
                  congrArg PSigma.fst (Except.ok.inj hRes₂)
                have h01 := (List.cons.inj (hBs₁.trans hBs₂.symm)).1
                cases h01
              · cases hRes₂
  | some t₁ =>
      cases t₁ with
      | nil => cases hRes₁
      | cons b₁ r₁ =>
          dsimp only at hRes₁
          split at hRes₁
          · have hBs₁ : 1 :: encodeList encodeNat (b₁ :: r₁) ++ schemeIdentity enc a₁ decl₁ = bs :=
              congrArg PSigma.fst (Except.ok.inj hRes₁)
            cases tag₂ with
            | none =>
                have hBs₂ : 0 :: schemeIdentity enc a₂ decl₂ = bs := congrArg PSigma.fst (Except.ok.inj hRes₂)
                have h10 := (List.cons.inj (hBs₁.trans hBs₂.symm)).1
                cases h10
            | some t₂ =>
                cases t₂ with
                | nil => cases hRes₂
                | cons b₂ r₂ =>
                    dsimp only at hRes₂
                    split at hRes₂
                    · have hBs₂ : 1 :: encodeList encodeNat (b₂ :: r₂) ++ schemeIdentity enc a₂ decl₂ = bs :=
                        congrArg PSigma.fst (Except.ok.inj hRes₂)
                      have hTail := (List.cons.inj (hBs₁.trans hBs₂.symm)).2
                      have ⟨hTagEq, hIdEq⟩ :=
                        encodeList_prefixFree encodeNat_prefixFree (b₁ :: r₁) (b₂ :: r₂)
                          (schemeIdentity enc a₁ decl₁) (schemeIdentity enc a₂ decl₂) hTail
                      exact ⟨congrArg some hTagEq,
                        schemeIdentity_injective enc hEnc a₁ a₂ decl₁ decl₂ hIdEq⟩
                    · cases hRes₂
          · cases hRes₁

mutual
  /-- Whether a local term contains no `.guard` with reason `.abort`. -/
  def Term.localNoAbort {fns : List (FnHeader V)} :
      {Γ : Ctx V.Ty} → {outs : List V.Ty} → Term (localDialect V fns) Γ outs → Bool
    | _, _, .ret _ => true
    | _, _, .op _ _ _ _ rest => Term.localNoAbort rest
    | _, _, .guard _ _ _ _ why rest => decide (why ≠ .abort) && Term.localNoAbort rest
    | _, _, .choose _ _ _ _ _ onTrue onFalse _ rest =>
        Term.localNoAbort onTrue && Term.localNoAbort onFalse && Term.localNoAbort rest
    | _, _, .cases _ _ _ _ _ arms _ rest =>
        Arms.localNoAbort arms && Term.localNoAbort rest
    | _, _, .loop _ _ _ _ _ _ body _ rest =>
        Term.localNoAbort body && Term.localNoAbort rest
    | _, _, .block _ _ body _ rest =>
        Term.localNoAbort body && Term.localNoAbort rest
    | _, _, .attempt _ _ _ _ body _ rest =>
        Term.localNoAbort body && Term.localNoAbort rest

  def Arms.localNoAbort {fns : List (FnHeader V)} :
      {Γ : Ctx V.Ty} → {mid payloads : List V.Ty} →
      Arms (localDialect V fns) Γ mid payloads → Bool
    | _, _, _, .nil => true
    | _, _, _, .cons _ arm rest => Term.localNoAbort arm && Arms.localNoAbort rest
end

/-- Whether no function of the definitions has a guard of the reason `abort`, as each is
written: nothing is said of a function that could not reach its guard. -/
def Defs.fnsNoAbort : {hs : Headers V} → Defs V hs → Bool
  | _, .nil => true
  | _, .fn _ _ body _ rest _ => Term.localNoAbort body && Defs.fnsNoAbort rest
  | _, .protocol _ _ _ _ rest => Defs.fnsNoAbort rest

end

end Zkc.Core
