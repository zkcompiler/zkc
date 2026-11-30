module

public import Zkc.Core.Scheme.Identity
public import Zkc.Core.Scheme.Deployed

@[expose] public section

/-!
The identity of a deployed scheme, and the lawfulness of its suite by law.

`deployedIdentity` is the identity of a scheme (`schemeIdentity`) at a deployment's admitted
program and declaration, with what it reads and that it is injective. They are apart from
`Scheme/Identity.lean` so that the encodings of a scheme do not import the deployment's layers.
-/

namespace Zkc.Core

/-- Canonical identity bytes of a deployed scheme (`Functions.identity`). -/
def deployedIdentity {V : Vocabulary} (enc : VocabEncoder V) (d : Deployed V) : List Nat :=
  schemeIdentity enc d.admitted d.declaration

/-- `deployedIdentity` satisfies `Statements.identityReads`: it depends only on the declaration
and the reachable erased definitions in `Deployed.closure`. -/
theorem deployedIdentity_reads {V : Vocabulary} (enc : VocabEncoder V)
    (d d' : Deployed V) (hdecl : d.declaration = d'.declaration)
    (hdefs :
      (erase d.admitted.program).definitions.filter (fun defn => decide (defn.key ∈ d.closure)) =
      (erase d'.admitted.program).definitions.filter (fun defn => decide (defn.key ∈ d'.closure))) :
    deployedIdentity enc d = deployedIdentity enc d' := by
  unfold deployedIdentity schemeIdentity
  dsimp only
  have hcl :
      (erase d.admitted.program).definitions.filter
        (fun defn => decide (defn.key ∈ (d.declaration.entry :: d.declaration.definitions).flatMap
          d.admitted.program.defs.closureOf)) =
      (erase d'.admitted.program).definitions.filter
        (fun defn => decide (defn.key ∈ (d'.declaration.entry :: d'.declaration.definitions).flatMap
          d'.admitted.program.defs.closureOf)) := hdefs
  rw [hcl, hdecl]

/-- Every element of `deployedIdentity` is a valid byte (`< 256`). -/
theorem deployedIdentity_bytes {V : Vocabulary} (enc : VocabEncoder V) (d : Deployed V) :
    ∀ b, b ∈ deployedIdentity enc d → b < 256 :=
  schemeIdentity_bytes enc d.admitted d.declaration

/-- Exact converse of `deployedIdentity_reads` (`Statements.identityReads`) under an injective
`VocabEncoder`: two deployed schemes have equal identity bytes iff they agree on their declaration
and reachable erased definitions (they may still differ in unreachable definitions, associations, or
annotations). -/
theorem deployedIdentity_injective {V : Vocabulary} (enc : VocabEncoder V) (hEnc : enc.Injective)
    (d₁ d₂ : Deployed V) (hEq : deployedIdentity enc d₁ = deployedIdentity enc d₂) :
    d₁.declaration = d₂.declaration ∧
    ((erase d₁.admitted.program).definitions.filter fun d => decide (d.key ∈ d₁.closure)) =
    ((erase d₂.admitted.program).definitions.filter fun d => decide (d.key ∈ d₂.closure)) :=
  schemeIdentity_injective enc hEnc d₁.admitted d₂.admitted d₁.declaration d₂.declaration hEq

/-- Distribution-aware (`V.LawKey`-keyed) semantic lawfulness of a deployment's Fiat–Shamir suite
under vocabulary encoder `enc`:
1. Every law-specific `(SuiteSlot.derive, enc.lawKey law, defKey) ∈ suite.lawMembers` entry only
   needs to satisfy `Allows M (.coin law)` for that exact `law`, allowing distinct sampling laws
   that share one Core signature to select distinct decoders.
2. Every fallback `(SuiteSlot.derive, defKey) ∈ suite.members` entry satisfies `Allows M (.coin law)`
   for every heard coin `law` of matching signature.
3. Every `SuiteSlot.encode` function is injective on valid values. -/
def Deployed.SuiteLawfulFor {V : Vocabulary} (enc : VocabEncoder V) (M : Model V)
    (d : Deployed V) : Prop :=
  ∀ suite sessionTag, d.declaration.construction = .derived suite sessionTag →
    (∀ (e : ShapeEvent V) (law : V.LawKey) (owner h0 : Role) (hs : List Role)
        (drawIns : List V.Ty) (defKey : Key),
      e ∈ d.entry.shape.events [] id →
      e.cls = .given (.coin law) owner (h0 :: hs) →
      V.law law = some ⟨drawIns, e.τ⟩ →
      ((SuiteSlot.derive, enc.lawKey law, defKey) ∈ suite.lawMembers ∨
        (SuiteSlot.derive, defKey) ∈ suite.members) →
      ∀ (hdr : FnHeader V) (f : Member d.admitted.program.headers.fns hdr),
        d.admitted.program.find defKey = some (.fn f) →
        ∀ (stateTy : V.Ty)
          (hins : hdr.ins = stateTy :: .seq (.fin 256) none :: drawIns)
          (houts : hdr.outs = [e.τ, stateTy])
          (st : M.Val stateTy) (label : List (M.Val (.fin 256)))
          (payload : HList M.Val drawIns) (coin : M.Val e.τ) (st' : M.Val stateTy),
          M.Valid stateTy st →
          (∀ b, b ∈ label → b < 256) →
          payload.All M.Valid →
          Defs.fnTable M d.admitted.program.defs hdr f
            (cast (congrArg (HList M.Val) hins.symm) (.cons st (.cons label payload))) =
            .done (cast (congrArg (HList M.Val) houts.symm) (.cons coin (.cons st' .nil))) →
          Allows M (.coin law) drawIns payload e.τ coin) ∧
    (∀ eKey, (SuiteSlot.encode, eKey) ∈ suite.members →
      ∀ (hdr : FnHeader V) (f : Member d.admitted.program.headers.fns hdr),
        d.admitted.program.find eKey = some (.fn f) →
        ∀ (unitTy τ : V.Ty) (hIn : hdr.ins = [τ]) (hOut : hdr.outs = [.seq unitTy none])
          (v₁ v₂ : M.Val τ) (u : List (M.Val unitTy)),
          M.Valid τ v₁ → M.Valid τ v₂ →
          Defs.fnTable M d.admitted.program.defs hdr f
            (cast (congrArg (HList M.Val) hIn.symm) (.cons v₁ .nil)) =
            .done (cast (congrArg (HList M.Val) hOut.symm) (.cons u .nil)) →
          Defs.fnTable M d.admitted.program.defs hdr f
            (cast (congrArg (HList M.Val) hIn.symm) (.cons v₂ .nil)) =
            .done (cast (congrArg (HList M.Val) hOut.symm) (.cons u .nil)) →
          v₁ = v₂)

/-- Universal `SuiteLawful` implies the distribution-aware `SuiteLawfulFor` for every encoder `enc`. -/
theorem Deployed.SuiteLawful.toFor {V : Vocabulary} (enc : VocabEncoder V) (M : Model V)
    {d : Deployed V} (h : d.SuiteLawful M) : d.SuiteLawfulFor enc M := by
  intro suite tag hCon
  obtain ⟨hDer, hEnc⟩ := h suite tag hCon
  refine ⟨?_, hEnc⟩
  intro e law owner h0 hs drawIns defKey hE hCls hLaw hMem
  have hMem' : (SuiteSlot.derive, defKey) ∈ suite.members ∨
      ∃ lawBytes, (SuiteSlot.derive, lawBytes, defKey) ∈ suite.lawMembers := by
    rcases hMem with hL | hM
    · exact .inr ⟨enc.lawKey law, hL⟩
    · exact .inl hM
  intro hdr f hFind stateTy hins houts st label payload coin st' hSt hLbl hPay hRun
  exact hDer defKey hMem' hdr f hFind stateTy drawIns e law owner h0 hs hE hCls hLaw
    hins houts st label payload coin st' hSt hLbl hPay hRun

end Zkc.Core
