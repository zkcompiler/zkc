module

public import Zkc.Core.Meaning.EveryOp
public import Zkc.Core.Meaning.Program
import Zkc.Core.Meaning.ValidValues
import Zkc.Core.Program.ContextLemmas
import Zkc.Core.Program.ListsLemmas

@[expose] public section

/-!
What a role keeps of a property of values by type.

A property of the values of each type (`P`) that the structure of values keeps (`ValueLaw`: a
number has it, a sequence of values that have it has it, and so does the payload of a variant
that has it) is kept by a role: on values that have it, each operation of the role whose
local computation keeps it sends only payloads that have it and, against replies that have it
(`ROp.Answered`), returns values that have it (`roleSem_keeps`, the role's semantics under the
fold's one invariant of `Meaning/EveryOp.lean`). The condition on an effect (`ROp.Kept`) also
says of which type a message and a coin or request's result is (`flowTy`, `givenTy`), as the
operation that asks it says (`RoleOp.Kept`). So the roles of the definitions of a program
whose operations satisfy `RoleOp.Kept` keep the property (`Defs.rTable_keeps`).

Validity is this at `M.Valid` (`Admission/RoleValidity.lean`), and what a role holds of the
sealed values is this at `Ty.EverySealed` (`Meaning/SealedValues.lean`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-! ## The property, of what a role holds -/

/-- A value that a role holds has a property of values by type; a value that it does not hold
has it. -/
def RV.All (P : ∀ τ, M.Val τ → Prop) (r : Role) (a : LTy V) (v : RV M r a) : Prop :=
  ∀ h : r ∈ a.holders, P a.ty (reveal M h v)

/-- **What the structure of values keeps of a property by type.** -/
structure ValueLaw (P : ∀ τ, M.Val τ → Prop) : Prop where
  /-- A number, as the number of an iteration or an attempt is. -/
  nat : ∀ n : Nat, P .nat n
  /-- A sequence, of the size that its type says, of values that have the property. -/
  seq : ∀ (item : V.Ty) (size : Option Nat) (vs : List (M.Val item)),
    (∀ n, size = some n → vs.length = n) → (∀ v, v ∈ vs → P item v) → P (.seq item size) vs
  /-- The payload of the alternative of a variant that has the property. -/
  pick : ∀ (key : Key) (alternatives : Tys V.TypeKey) (c : alternatives.Choice M.toCarriers),
    P (.variant key alternatives) c → (Tys.pick M alternatives c).All P

/-- A reply to a role's effect has the property: a message, the result of a coin or a request
that it owns, and what it hears. -/
def ROp.Answered (P : ∀ τ, M.Val τ → Prop) : (op : ROp M) → (RSig M).Reply op → Prop
  | .give .., _ => True
  | .get _ _ _ τ, v => P τ v
  | .own _ _ _ _ _ τ, v => P τ v
  | .hear _ _ _ τ, v => P τ v
  | .begin _, _ => True
  | .settle _, _ => True

/-- What a role's effect sends has the property, and its type is one that a message
(`flowTy`) or the result of a coin or a request (`givenTy`) may have. -/
def ROp.Kept (P : ∀ τ, M.Val τ → Prop) (flowTy : V.Ty → Prop)
    (givenTy : GivenKind V → V.Ty → Prop) : ROp M → Prop
  | .give _ _ _ τ x => flowTy τ ∧ P τ x
  | .get _ _ _ τ => flowTy τ
  | .own kind _ _ _ payload τ => givenTy kind τ ∧ payload.All P
  | .hear kind _ _ τ => givenTy kind τ
  | .begin _ => True
  | .settle _ => True

/-- An operation of a role keeps the property: its local computation gives results that have
it from operands that have it, and the type of its message, coin or request is one that the
conditions allow. -/
def RoleOp.Kept (P : ∀ τ, M.Val τ → Prop) (flowTy : V.Ty → Prop)
    (givenTy : GivenKind V → V.Ty → Prop) {hs : Headers V} {r : Role} (fns : FnTable M hs.fns) :
    {ins res : List (LTy V)} → RoleOp V hs r ins res → Prop
  | _, _, .compute _ o _ _ _ _ =>
      ∀ args outs, args.All P → localOp M fns o args = .done outs → outs.All P
  | _, _, .absent .. => True
  | _, _, .give (τ := τ) .. => flowTy τ
  | _, _, .get τ .. => flowTy τ
  | _, _, .keep .. => True
  | _, _, .own kind _ _ τ _ _ => givenTy kind τ
  | _, _, .hear kind _ _ τ _ => givenTy kind τ
  | _, _, .apply .. => True

variable {M} {P : ∀ τ, M.Val τ → Prop}

/-- A value that the role does not hold. -/
theorem RV.all_out {r : Role} {a : LTy V} (h : r ∉ a.holders) (x : RV M r a) : RV.All M P r a x :=
  fun h' => absurd h' h

/-- A value hidden at a type that the role holds has the property exactly when the value has. -/
theorem RV.all_hide {r : Role} {a : LTy V} (h : r ∈ a.holders) (v : M.Val a.ty) :
    RV.All M P r a (hide M r a v) ↔ P a.ty v := by
  constructor
  · intro held
    have := held h
    rwa [reveal_hide] at this
  · intro held h'
    rwa [reveal_hide]

/-- A value whose holders change without the role. -/
theorem RV.all_carry {r : Role} {τ : V.Ty} {H H' : Holders} (same : r ∈ H ↔ r ∈ H')
    (v : RV M r ⟨τ, H⟩) : RV.All M P r ⟨τ, H⟩ v → RV.All M P r ⟨τ, H'⟩ (carry M same v) := by
  intro held h'
  have := held (same.mpr h')
  simp only [reveal, carry, cast_cast] at this ⊢
  exact this

/-- The property along an equality of types. -/
theorem ValueLaw.cast_iff {τ τ' : V.Ty} (h : τ = τ') (v : M.Val τ) :
    P τ' (cast (congrArg M.Val h) v) ↔ P τ v := by
  subst h
  rfl

theorem RV.all_cover {r : Role} {a b : LTy V} (h : a.Covers b) (v : RV M r a)
    (held : RV.All M P r a v) : RV.All M P r b (coverRV M h v) := by
  unfold coverRV
  split
  · next hb =>
      refine (RV.all_hide (a := b) hb _).mpr ?_
      exact (ValueLaw.cast_iff h.1 _).mpr (held (h.2 r hb))
  · next hb => exact RV.all_out hb _

theorem RV.all_fitAll {r : Role} : ∀ {as bs : List (LTy V)} (fits : Fits as bs)
    (vs : HList (RV M r) as), vs.All (RV.All M P r) → (fitAllRV M fits vs).All (RV.All M P r)
  | [], [], _, .nil, _ => trivial
  | _ :: _, _ :: _, fits, .cons v rest, held =>
      ⟨RV.all_cover fits.1 v held.1, RV.all_fitAll fits.2 rest held.2⟩
  | [], _ :: _, fits, _, _ => nomatch fits
  | _ :: _, [], fits, _, _ => nomatch fits

theorem RV.all_enterAll (ρ : RoleMap) (r : Role) : ∀ {items : List (LTy V)}
    (vs : HList (RV M r) (items.map (LTy.map ρ.to))), vs.All (RV.All M P r) →
    (enterAll M ρ r vs).All (RV.All M P (ρ.back r))
  | [], .nil, _ => trivial
  | a :: _, .cons v rest, held => by
      refine ⟨?_, RV.all_enterAll ρ r rest held.2⟩
      show RV.All M P (ρ.back r) a (enter M ρ r a v)
      unfold enter
      split
      · next h => exact (RV.all_hide (a := a) h _).mpr (held.1 (ρ.mem_map.mpr h))
      · next h => exact RV.all_out h _

theorem RV.all_leaveAll (ρ : RoleMap) (r : Role) : ∀ {items : List (LTy V)}
    (vs : HList (RV M (ρ.back r)) items), vs.All (RV.All M P (ρ.back r)) →
    (leaveAll M ρ r vs).All (RV.All M P r)
  | [], .nil, _ => trivial
  | a :: _, .cons v rest, held => by
      refine ⟨?_, RV.all_leaveAll ρ r rest held.2⟩
      show RV.All M P r (a.map ρ.to) (leave M ρ r a v)
      unfold leave
      split
      · next h => exact (RV.all_hide (a := a.map ρ.to) (ρ.mem_map.mpr h) _).mpr (held.1 h)
      · next h => exact RV.all_out (a := a.map ρ.to) (fun m => h (ρ.mem_map.mp m)) _

theorem RV.all_nothings {r : Role} : ∀ {items : List (LTy V)}
    (out : ∀ a ∈ items, r ∉ a.holders), (nothings M out).All (RV.All M P r)
  | [], _ => trivial
  | a :: _, out =>
      ⟨RV.all_out (out a (by simp)) _, RV.all_nothings (fun b m => out b (by simp [m]))⟩

/-- What a role holds of its operands, as the values of an effect or a computation. -/
theorem RV.all_ofLocated {r : Role} :
    ∀ {items : List (LTy V)} (here : ∀ a ∈ items, r ∈ a.holders) (vs : HList (RV M r) items),
      vs.All (RV.All M P r) → (HList.ofLocated M (revealAll M here vs)).All P
  | [], _, .nil, _ => trivial
  | a :: _, here, .cons _ vs, held =>
      ⟨held.1 (here a List.mem_cons_self),
       RV.all_ofLocated (fun b hb => here b (List.mem_cons_of_mem _ hb)) vs held.2⟩

theorem RV.all_computeArgs {r : Role} {operands : List (LTy V)} {ins : List V.Ty}
    (types : operands.map (·.ty) = ins) (here : ∀ a ∈ operands, r ∈ a.holders)
    (vs : HList (RV M r) operands) (held : vs.All (RV.All M P r)) :
    (computeArgs M types (revealAll M here vs)).All P := by
  subst types
  exact RV.all_ofLocated here vs held

/-- The results of a computation, as what the role holds of them. -/
theorem RV.all_located {r : Role} (R : Holders) :
    ∀ {outs : List V.Ty} (vs : HList M.Val outs),
      vs.All P → (hideAll M r (HList.located M R vs)).All (RV.All M P r)
  | [], .nil, _ => trivial
  | τ :: _, .cons v vs, held =>
      ⟨fun hIn => (RV.all_hide (a := ⟨τ, R⟩) hIn v).mpr held.1 hIn, RV.all_located R vs held.2⟩

/-- The payload of the alternative of a variant whose payloads the role holds. -/
theorem RV.all_pickAt {r : Role} (ps : Holders) (hps : r ∈ ps) :
    ∀ (alts : Tys V.TypeKey) (c : alts.Choice M.toCarriers), (Tys.pick M alts c).All P →
      (Tys.pickAt M ps (W := RV M r) (fun τ u => hide M r ⟨τ, ps⟩ u) alts c).All (RV.All M P r)
  | .nil, c, _ => nomatch c
  | .cons head _, .inl v, held => (RV.all_hide (a := ⟨head, ps⟩) hps v).mpr held
  | .cons _ rest, .inr c, held => RV.all_pickAt ps hps rest c held

/-- A cast of the alternative of a variant along an equality of its payload types. -/
theorem Pick.all_cast {W : LTy V → Type} {ps qs : List (LTy V)} (h : ps = qs) (p : Pick W ps)
    (Q : ∀ a, W a → Prop) : (cast (congrArg (Pick W) h) p).All Q ↔ p.All Q := by
  subst h
  rfl

/-! ## A computation and a role map -/

/-- A local computation asks nothing: on every path it only returns or stops. -/
theorem Process.Each.liftLocal {H A : Type} {permitted : ∀ op, (RSig M).Reply op → Prop}
    {opOk : ROp M → Prop} {onDone : A → Prop} {onHalt : H → Prop}
    (f : Stop → H) : ∀ (p : Local A),
    p.Every (fun _ _ => True) onDone (fun why => onHalt (f why)) →
    (Zkc.Core.liftLocal (S := RSig M) f p).Each permitted opOk onDone onHalt
  | .done _, h => h
  | .halt _, h => h
  | .call op _, _ => nomatch op

variable {flowTy : V.Ty → Prop} {givenTy : GivenKind V → V.Ty → Prop}

/-- A callee's role as the caller's role performs it. -/
theorem Process.Each.mapR_kept {B : Type} (ρ : Role → Role) {Q : B → Prop} {R : Stop → Prop} :
    ∀ (p : Program M B),
      p.Each (ROp.Answered M P) (ROp.Kept M P flowTy givenTy) Q R →
      (mapR M ρ p).Each (ROp.Answered M P) (ROp.Kept M P flowTy givenTy) Q R
  | .done _, h => h
  | .halt _, h => h
  | .call (.give ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => mapR_kept ρ (k reply) (hk reply hr)⟩
  | .call (.get ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => mapR_kept ρ (k reply) (hk reply hr)⟩
  | .call (.own ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => mapR_kept ρ (k reply) (hk reply hr)⟩
  | .call (.hear ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => mapR_kept ρ (k reply) (hk reply hr)⟩
  | .call (.begin ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => mapR_kept ρ (k reply) (hk reply hr)⟩
  | .call (.settle ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => mapR_kept ρ (k reply) (hk reply hr)⟩

/-! ## The role's semantics -/

/-- The roles of the protocols that a region may apply keep the property. -/
def RTable.Keeps (P : ∀ τ, M.Val τ → Prop) (flowTy : V.Ty → Prop)
    (givenTy : GivenKind V → V.Ty → Prop) {protocols : List (ProtocolHeader V)}
    (roles : RTable M protocols) : Prop :=
  ∀ hdr (callee : Member protocols hdr) (j : Role) (path : List Frame)
    (args : HList (RV M j) hdr.ins), args.All (RV.All M P j) →
    (roles hdr callee j path args).Each (ROp.Answered M P) (ROp.Kept M P flowTy givenTy)
      (fun ys => ys.All (RV.All M P j)) (fun _ => True)

/-- **An operation of a role that keeps the property**, on values that have it. -/
theorem roleOp_keeps {hs : Headers V} (r : Role) (fns : FnTable M hs.fns)
    (roles : RTable M hs.protocols) (callees : RTable.Keeps P flowTy givenTy roles)
    {ins res : List (LTy V)} (key : Key) (o : RoleOp V hs r ins res) (path : List Frame)
    (args : HList (RV M r) ins) (ok : RoleOp.Kept M P flowTy givenTy fns o)
    (held : args.All (RV.All M P r)) :
    (roleOp M r fns roles key o path args).Each (ROp.Answered M P)
      (ROp.Kept M P flowTy givenTy) (fun ys => ys.All (RV.All M P r)) (fun _ => True) := by
  cases o with
  | compute R op operands types mine here =>
      show ((liftLocal id (localOp M fns op (computeArgs M types (revealAll M here args)))).map
        (fun outs => hideAll M r (HList.located M R outs))).Each _ _ _ _
      rw [Process.Each.map_iff]
      cases run : localOp M fns op (computeArgs M types (revealAll M here args)) with
      | done outs =>
          exact RV.all_located R outs (ok _ outs (RV.all_computeArgs types here args held) run)
      | halt _ => trivial
      | call op' _ => cases op'
  | absent items out => exact RV.all_nothings out
  | give kind getters here =>
      obtain ⟨v, rfl⟩ := HList.one args
      exact ⟨⟨ok, held.1 here⟩, fun _ _ => ⟨fun hIn =>
        (RV.all_hide hIn _).mpr (held.1 here) hIn, trivial⟩⟩
  | get τ H kind giver getters mine =>
      exact ⟨ok, fun x answered => ⟨fun hIn => (RV.all_hide hIn _).mpr answered hIn, trivial⟩⟩
  | keep H same =>
      obtain ⟨v, rfl⟩ := HList.one args
      exact ⟨RV.all_carry same v held.1, trivial⟩
  | own kind hearers operands τ typed here =>
      exact ⟨⟨ok, RV.all_ofLocated here args held⟩, fun x answered => ⟨fun hIn =>
        (RV.all_hide hIn _).mpr answered hIn, trivial⟩⟩
  | hear kind owner hearers τ mine =>
      exact ⟨ok, fun x answered => ⟨fun hIn => (RV.all_hide hIn _).mpr answered hIn, trivial⟩⟩
  | apply callee peers distinct covers operands fits =>
      let ρ := RoleMap.ofRoles peers
      show ((mapR M ρ.to (roles _ callee (ρ.back r) (path ++ [.application key])
        (enterAll M ρ r (fitAllRV M fits args)))).map (leaveAll M ρ r)).Each _ _ _ _
      rw [Process.Each.map_iff]
      exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
        (fun ys all => RV.all_leaveAll ρ r ys all) (fun _ _ => trivial)
        (Process.Each.mapR_kept ρ.to _
          (callees _ callee _ _ _ (RV.all_enterAll ρ r _ (RV.all_fitAll fits args held))))

/-- **The role's semantics keeps the property**, on the operations that keep it. -/
theorem roleSem_keeps (law : ValueLaw M P) {hs : Headers V} (r : Role) (fns : FnTable M hs.fns)
    (roles : RTable M hs.protocols) (callees : RTable.Keeps P flowTy givenTy roles) :
    (roleSem M r fns roles).Keeps (ROp.Answered M P) (ROp.Kept M P flowTy givenTy)
      (RV.All M P r) (RoleOp.Kept M P flowTy givenTy fns) where
  op := fun key o path args ok held => roleOp_keeps r fns roles callees key o path args ok held
  pick := fun {w t payloads} ok v held => by
    have ht : r ∈ t.holders := by obtain ⟨_, _, _, _, ht, _⟩ := ok; exact ht
    have hw : r ∈ w := by obtain ⟨_, _, _, _, _, hw⟩ := ok; exact hw
    have hok : ∃ key alternatives, t.ty = .variant key alternatives ∧
        payloads = alternatives.toList.map (fun τ => (⟨τ, w⟩ : LTy V)) := by
      obtain ⟨key, alternatives, e, p, _⟩ := ok
      exact ⟨key, alternatives, e, p⟩
    show Pick.All _ (rolePick M r ok v)
    unfold rolePick locatedPick
    rw [Pick.all_cast]
    · exact RV.all_pickAt w hw _ _ (law.pick _ _ _
        ((ValueLaw.cast_iff (Ty.eq_variant hok) (reveal M ht v)).mpr (held ht)))
    · obtain ⟨_, _, e, p, _⟩ := ok
      rw [Ty.alternatives_of e, p]
  index := fun w i hIn => (RV.all_hide (a := LTy.index w) hIn i).mpr (law.nat i) hIn
  begin := fun w key path => by
    show Process.Each (S := RSig M) _ _ _ _ (if r ∈ w then _ else _)
    split
    · next hIn =>
        exact ⟨trivial, fun n _ => (RV.all_hide (a := LTy.index w) hIn n).mpr (law.nat n)⟩
    · next hOut => exact RV.all_out (a := LTy.index w) hOut _
  settle := fun w key path => by
    show Process.Each (S := RSig M) _ _ _ _ (if r ∈ w then _ else _)
    split
    · exact ⟨trivial, fun _ _ => trivial⟩
    · trivial
  collect := fun size a vs sized held => by
    show RV.All M P r (LTy.collected size a) (collectRV M r size a vs)
    unfold collectRV
    split
    · next h =>
        refine (RV.all_hide (a := LTy.collected size a) h _).mpr (law.seq _ _ _ ?_ ?_)
        · intro n e
          rw [List.length_map]
          exact sized n e
        · intro x found
          obtain ⟨v, mv, rfl⟩ := List.mem_map.mp found
          exact held v mv h
    · next h => exact RV.all_out (a := LTy.collected size a) h _

/-! ## The definitions of a program -/

/-- Every operation of every role of every protocol among the definitions keeps the
property. -/
def Defs.RolesKeep (P : ∀ τ, M.Val τ → Prop) (flowTy : V.Ty → Prop)
    (givenTy : GivenKind V → V.Ty → Prop) : {hs : Headers V} → Defs V hs → Prop
  | _, .nil => True
  | _, .fn _ _ _ _ rest _ => Defs.RolesKeep P flowTy givenTy rest
  | _, .protocol _ _ body _ rest =>
      (∀ r, (project r body).EveryOp (RoleOp.Kept M P flowTy givenTy (Defs.fnTable M rest))) ∧
        Defs.RolesKeep P flowTy givenTy rest

/-- **The roles of the definitions keep the property**: on inputs that have it, each effect of
a role satisfies `ROp.Kept` and what the role returns has the property, on every path of
replies that have it. -/
theorem Defs.rTable_keeps (law : ValueLaw M P) :
    ∀ {hs : Headers V} (defs : Defs V hs), Defs.RolesKeep P flowTy givenTy defs →
      RTable.Keeps P flowTy givenTy (Defs.rTable M defs)
  | _, .nil, _, _, callee, _, _, _, _ => nomatch callee
  | _, .fn _ _ _ _ rest _, keep, hdr, callee, r, path, args, held =>
      Defs.rTable_keeps law rest keep hdr callee r path args held
  | _, .protocol hdr inputs body _ rest, keep, _, callee, r, path, args, held => by
      cases callee with
      | head =>
          exact Term.each
            (roleSem_keeps law r (Defs.fnTable M rest) (Defs.rTable M rest)
              (Defs.rTable_keeps law rest keep.2))
            (project r body) path _ (keep.1 r)
            (Env.extend_preserves (fun _ x => nomatch (Ctx.find?_empty x.name).symm.trans x.typed)
              inputs args held)
      | tail callee => exact Defs.rTable_keeps law rest keep.2 _ callee r path args held

end

end Zkc.Core
