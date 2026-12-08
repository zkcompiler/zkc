module

public import Zkc.Core.Meaning.RoleKeeps
public import Zkc.Core.Meaning.Validity
public import Zkc.Core.Program.Sealed
import Zkc.Core.Program.ListsLemmas

@[expose] public section

/-!
The sealed values that a value holds, and what a protocol's role holds of them.

`Ty.EverySealed C Q τ v`: every value of a sealed type that the value `v` of the type `τ` holds
(itself, or in a component at any depth outside another sealed value) satisfies `Q`, a
predicate of a sealed value by its name and representation. A value of a type that holds no
sealed type holds none (`Ty.everySealed_of_plain`); a literal holds none
(`Ty.readLiteral_everySealed`); the core's own operations give only what their operands held
(`ownedOp_everySealed`); and a row or a function without a sealed type in its signature gives
none. So a local operation that has no sealed type in a signature of its own keeps the
predicate (`localOp_everySealed`).

A body in which no instruction makes a value of a sealed type (`Term.KeepsSeals`) therefore
projects to role programs whose every operation keeps the predicate, with a message's type one
that holds no sealed type or is one, and a coin's type one that holds none
(`project_keepsSealed`). So every role of a typed program, on inputs whose sealed values
satisfy `Q` and against replies whose sealed values do, sends only values whose sealed values
do (`roleMeaning_keepsSealed`): a role holds no sealed value but those that it was given, got
as a message, or got as the result of a request. It is `Defs.rTable_keeps` at this predicate.
-/

namespace Zkc.Core

/-! ## The predicate -/

mutual
  /-- Every sealed value that a value holds satisfies `Q`. -/
  def Ty.EverySealed {V : Vocabulary} (C : Carriers V)
      (Q : (name : Key) → (representation : Ty V.TypeKey) → representation.Val C → Prop) :
      (τ : Ty V.TypeKey) → τ.Val C → Prop
    | .bool, _ => True
    | .nat, _ => True
    | .fin _, _ => True
    | .seq item _, vs => ∀ v, v ∈ vs → item.EverySealed C Q v
    | .tuple items, vs => items.EverySealed C Q vs
    | .record _ _ fields, vs => fields.EverySealed C Q vs
    | .variant _ alternatives, v => alternatives.EverySealedChoice C Q v
    | .nominal _, _ => True
    | .sealed name representation, v => Q name representation v
  def Tys.EverySealed {V : Vocabulary} (C : Carriers V)
      (Q : (name : Key) → (representation : Ty V.TypeKey) → representation.Val C → Prop) :
      (τs : Tys V.TypeKey) → τs.Val C → Prop
    | .nil, _ => True
    | .cons head rest, (v, vs) => head.EverySealed C Q v ∧ rest.EverySealed C Q vs
  def Tys.EverySealedChoice {V : Vocabulary} (C : Carriers V)
      (Q : (name : Key) → (representation : Ty V.TypeKey) → representation.Val C → Prop) :
      (τs : Tys V.TypeKey) → τs.Choice C → Prop
    | .nil, v => nomatch v
    | .cons head _, .inl v => head.EverySealed C Q v
    | .cons _ rest, .inr v => rest.EverySealedChoice C Q v
end

/-- Every sealed value that a value of a model holds satisfies `Q`. -/
abbrev Model.EverySealed {V : Vocabulary} (M : Model V)
    (Q : (name : Key) → (representation : V.Ty) → M.Val representation → Prop) (τ : V.Ty)
    (v : M.Val τ) : Prop :=
  Ty.EverySealed M.toCarriers Q τ v

section
variable {V : Vocabulary} {M : Model V}
  {Q : (name : Key) → (representation : V.Ty) → M.Val representation → Prop}

mutual
  /-- A value of a type that holds no sealed type holds no sealed value. -/
  theorem Ty.everySealed_of_plain : ∀ (τ : V.Ty) (v : M.Val τ), τ.holdsSealed = false →
      M.EverySealed Q τ v
    | .bool, _, _ => trivial
    | .nat, _, _ => trivial
    | .fin _, _, _ => trivial
    | .seq item _, _, plain => fun v _ => Ty.everySealed_of_plain item v plain
    | .tuple items, vs, plain => Tys.everySealed_of_plain items vs plain
    | .record _ _ fields, vs, plain => Tys.everySealed_of_plain fields vs plain
    | .variant _ alternatives, v, plain => Tys.everySealedChoice_of_plain alternatives v plain
    | .nominal _, _, _ => trivial
    | .sealed _ _, _, plain => nomatch plain
  theorem Tys.everySealed_of_plain : ∀ (τs : Tys V.TypeKey) (vs : τs.Val M.toCarriers),
      Tys.anySealed τs = false → Tys.EverySealed M.toCarriers Q τs vs
    | .nil, _, _ => trivial
    | .cons head rest, (v, vs), plain => by
        simp only [Tys.anySealed, Bool.or_eq_false_iff] at plain
        exact ⟨Ty.everySealed_of_plain head v plain.1, Tys.everySealed_of_plain rest vs plain.2⟩
  theorem Tys.everySealedChoice_of_plain : ∀ (τs : Tys V.TypeKey) (c : τs.Choice M.toCarriers),
      Tys.anySealed τs = false → Tys.EverySealedChoice M.toCarriers Q τs c
    | .nil, c, _ => nomatch c
    | .cons head _, .inl v, plain => by
        simp only [Tys.anySealed, Bool.or_eq_false_iff] at plain
        exact Ty.everySealed_of_plain head v plain.1
    | .cons _ rest, .inr c, plain => by
        simp only [Tys.anySealed, Bool.or_eq_false_iff] at plain
        exact Tys.everySealedChoice_of_plain rest c plain.2
end

mutual
  /-- What holds of every sealed value under one condition holds under a weaker one. -/
  theorem Ty.everySealed_mono
      {Q' : (name : Key) → (representation : V.Ty) → M.Val representation → Prop}
      (weaker : ∀ name representation x, Q name representation x → Q' name representation x) :
      ∀ (τ : V.Ty) (v : M.Val τ), M.EverySealed Q τ v → M.EverySealed Q' τ v
    | .bool, _, _ => trivial
    | .nat, _, _ => trivial
    | .fin _, _, _ => trivial
    | .seq item _, _, every => fun v found => Ty.everySealed_mono weaker item v (every v found)
    | .tuple items, vs, every => Tys.everySealed_mono weaker items vs every
    | .record _ _ fields, vs, every => Tys.everySealed_mono weaker fields vs every
    | .variant _ alternatives, v, every => Tys.everySealedChoice_mono weaker alternatives v every
    | .nominal _, _, _ => trivial
    | .sealed name representation, v, every => weaker name representation v every
  theorem Tys.everySealed_mono
      {Q' : (name : Key) → (representation : V.Ty) → M.Val representation → Prop}
      (weaker : ∀ name representation x, Q name representation x → Q' name representation x) :
      ∀ (τs : Tys V.TypeKey) (vs : τs.Val M.toCarriers),
        Tys.EverySealed M.toCarriers Q τs vs → Tys.EverySealed M.toCarriers Q' τs vs
    | .nil, _, _ => trivial
    | .cons head rest, (v, vs), every =>
        ⟨Ty.everySealed_mono weaker head v every.1, Tys.everySealed_mono weaker rest vs every.2⟩
  theorem Tys.everySealedChoice_mono
      {Q' : (name : Key) → (representation : V.Ty) → M.Val representation → Prop}
      (weaker : ∀ name representation x, Q name representation x → Q' name representation x) :
      ∀ (τs : Tys V.TypeKey) (c : τs.Choice M.toCarriers),
        Tys.EverySealedChoice M.toCarriers Q τs c → Tys.EverySealedChoice M.toCarriers Q' τs c
    | .nil, c, _ => nomatch c
    | .cons head _, .inl v, every => Ty.everySealed_mono weaker head v every
    | .cons _ rest, .inr c, every => Tys.everySealedChoice_mono weaker rest c every
end

/-- Values of types none of which holds a sealed type hold no sealed value. -/
theorem HList.everySealed_of_plain : ∀ {types : List V.Ty} (vs : HList M.Val types),
    anyHoldsSealed types = false → vs.All (M.EverySealed Q)
  | [], .nil, _ => trivial
  | τ :: _, .cons v vs, plain => by
      simp only [anyHoldsSealed, List.any_cons, Bool.or_eq_false_iff] at plain
      exact ⟨Ty.everySealed_of_plain τ v plain.1, HList.everySealed_of_plain vs plain.2⟩

/-- What a role holds of values whose types hold no sealed type holds no sealed value. -/
theorem RV.all_everySealed_of_plain {r : Role} :
    ∀ {items : List (LTy V)} (vs : HList (RV M r) items),
      (∀ a ∈ items, a.ty.holdsSealed = false) → vs.All (RV.All M (M.EverySealed Q) r)
  | [], .nil, _ => trivial
  | a :: _, .cons _ vs, plain =>
      ⟨fun _ => Ty.everySealed_of_plain _ _ (plain a List.mem_cons_self),
        RV.all_everySealed_of_plain vs fun b found => plain b (List.mem_cons_of_mem _ found)⟩

/-! ## Parts of data -/

theorem Tys.ofHList_everySealed : ∀ (fields : Tys V.TypeKey) (vs : HList M.Val fields.toList),
    vs.All (M.EverySealed Q) → Tys.EverySealed M.toCarriers Q fields (Tys.ofHList M fields vs)
  | .nil, _, _ => trivial
  | .cons _ rest, .cons _ vs, held => ⟨held.1, Tys.ofHList_everySealed rest vs held.2⟩

theorem Tys.toHList_everySealed : ∀ (fields : Tys V.TypeKey) (v : fields.Val M.toCarriers),
    Tys.EverySealed M.toCarriers Q fields v → (Tys.toHList M fields v).All (M.EverySealed Q)
  | .nil, _, _ => trivial
  | .cons _ rest, (_, vs), ⟨first, others⟩ => ⟨first, Tys.toHList_everySealed rest vs others⟩

theorem Tys.getAt_everySealed : ∀ (fields : Tys V.TypeKey) {τ : V.Ty}
    (position : Member fields.toList τ) (v : fields.Val M.toCarriers),
    Tys.EverySealed M.toCarriers Q fields v → M.EverySealed Q τ (Tys.getAt M fields position v)
  | .nil, _, position, _, _ => nomatch position
  | .cons _ _, _, .head, (_, _), ⟨first, _⟩ => first
  | .cons _ rest, _, .tail position, (_, vs), ⟨_, others⟩ =>
      Tys.getAt_everySealed rest position vs others

theorem Tys.injectAt_everySealed : ∀ (alternatives : Tys V.TypeKey) {τ : V.Ty}
    (position : Member alternatives.toList τ) (v : M.Val τ), M.EverySealed Q τ v →
    Tys.EverySealedChoice M.toCarriers Q alternatives (Tys.injectAt M alternatives position v)
  | .nil, _, position, _, _ => nomatch position
  | .cons _ _, _, .head, _, held => held
  | .cons _ rest, _, .tail position, v, held => Tys.injectAt_everySealed rest position v held

theorem Tys.pick_everySealed : ∀ (alts : Tys V.TypeKey) (c : alts.Choice M.toCarriers),
    Tys.EverySealedChoice M.toCarriers Q alts c → (Tys.pick M alts c).All (M.EverySealed Q)
  | .nil, c, _ => nomatch c
  | .cons _ _, .inl _, held => held
  | .cons _ rest, .inr c, held => Tys.pick_everySealed rest c held

theorem HList.ofItems_everySealed {item : V.Ty} : ∀ (xs : List (M.Val item)),
    (∀ x ∈ xs, M.EverySealed Q item x) → (HList.ofItems M xs).All (M.EverySealed Q)
  | [], _ => trivial
  | x :: xs, held => ⟨held x List.mem_cons_self,
      HList.ofItems_everySealed xs (fun v mem => held v (List.mem_cons_of_mem _ mem))⟩

theorem HList.sizedItems_everySealed {item : V.Ty} (xs : List (M.Val item)) (n : Nat)
    (size : xs.length = n) (held : ∀ x ∈ xs, M.EverySealed Q item x) :
    (size ▸ HList.ofItems M xs : HList M.Val (List.replicate n item)).All (M.EverySealed Q) := by
  subst n
  exact HList.ofItems_everySealed xs held

theorem HList.toItems_everySealed {item : V.Ty} : ∀ (count : Nat)
    (vs : HList M.Val (List.replicate count item)), vs.All (M.EverySealed Q) →
    ∀ v, v ∈ HList.toItems M count vs → M.EverySealed Q item v
  | 0, _, _ => fun _ none => (nomatch none)
  | count + 1, .cons v vs, held => by
      intro w found
      rcases List.mem_cons.mp found with rfl | found
      · exact held.1
      · exact HList.toItems_everySealed count vs held.2 w found

/-- **The structure of values keeps the predicate.** -/
theorem everySealedLaw : ValueLaw M (M.EverySealed Q) where
  nat := fun _ => trivial
  seq := fun _ _ _ _ items => items
  pick := fun _ alternatives c held => Tys.pick_everySealed alternatives c held

/-! ## A literal -/

mutual
  /-- What a type reads holds no sealed value: nothing reads at a sealed type. -/
  theorem Ty.read_everySealed : ∀ (τ : V.Ty) (data : List Nat) (v : M.Val τ) (rest : List Nat),
      Ty.read M τ data = some (v, rest) → M.EverySealed Q τ v
    | .bool, _, _, _, _ => trivial
    | .nat, _, _, _, _ => trivial
    | .fin _, _, _, _, _ => trivial
    | .seq item (some size), data, vs, rest, e =>
        (readMany_valid (fun d w r h => Ty.read_everySealed item d w r h) size data vs rest e).1
    | .seq _ none, [], _, _, e => by simp [Ty.read] at e
    | .seq item none, size :: data, vs, rest, e =>
        (readMany_valid (fun d w r h => Ty.read_everySealed item d w r h) size data vs rest e).1
    | .tuple items, data, v, rest, e => Tys.read_everySealed items data v rest e
    | .record _ _ fields, data, v, rest, e => Tys.read_everySealed fields data v rest e
    | .variant _ _, [], _, _, e => by simp [Ty.read] at e
    | .variant _ alternatives, position :: data, v, rest, e =>
        Tys.readAt_everySealed alternatives position data v rest e
    | .nominal _, _, _, _, _ => trivial
    | .sealed _ _, _, _, _, e => by simp [Ty.read] at e
  theorem Tys.read_everySealed : ∀ (τs : Tys V.TypeKey) (data : List Nat)
      (v : τs.Val M.toCarriers) (rest : List Nat), Tys.read M τs data = some (v, rest) →
      Tys.EverySealed M.toCarriers Q τs v
    | .nil, _, _, _, _ => trivial
    | .cons head tail, data, v, rest, e => by
        simp only [Tys.read] at e
        rw [Option.bind_eq_some_iff] at e
        obtain ⟨⟨w, mid⟩, first, e⟩ := e
        rw [Option.map_eq_some_iff] at e
        obtain ⟨⟨ws, rest'⟩, others, e⟩ := e
        cases e
        exact ⟨Ty.read_everySealed head data w mid first,
          Tys.read_everySealed tail mid ws rest' others⟩
  theorem Tys.readAt_everySealed : ∀ (τs : Tys V.TypeKey) (position : Nat) (data : List Nat)
      (v : τs.Choice M.toCarriers) (rest : List Nat),
      Tys.readAt M τs position data = some (v, rest) → Tys.EverySealedChoice M.toCarriers Q τs v
    | .nil, _, _, _, _, e => by simp [Tys.readAt] at e
    | .cons head _, 0, data, v, rest, e => by
        simp only [Tys.readAt] at e
        rw [Option.map_eq_some_iff] at e
        obtain ⟨⟨w, r⟩, first, e⟩ := e
        cases e
        exact Ty.read_everySealed head data w r first
    | .cons _ tail, position + 1, data, v, rest, e => by
        simp only [Tys.readAt] at e
        rw [Option.map_eq_some_iff] at e
        obtain ⟨⟨w, r⟩, found, e⟩ := e
        cases e
        exact Tys.readAt_everySealed tail position data w r found
end

/-- The value of a literal holds no sealed value. -/
theorem Ty.readLiteral_everySealed (τ : V.Ty) (data : List Nat) (reads : V.Reads τ data) :
    M.EverySealed Q τ (Ty.readLiteral M τ data reads) :=
  Ty.read_everySealed τ data _ [] (Ty.read_readLiteral M τ data reads)

/-! ## The operations that the core owns -/

/-- One value, alone. -/
theorem everySealed_single {τ : V.Ty} (v : M.Val τ) (held : M.EverySealed Q τ v) :
    (HList.cons v HList.nil : HList M.Val [τ]).All (M.EverySealed Q) :=
  ⟨held, trivial⟩

/-- **An operation that the core owns gives only the sealed values that its operands held.** -/
theorem ownedOp_everySealed : ∀ {ins outs : List V.Ty} (o : OwnedOp V ins outs)
    (args : HList M.Val ins) (results : HList M.Val outs), args.All (M.EverySealed Q) →
    ownedOp M o args = .done results → results.All (M.EverySealed Q)
  | _, _, .natAdd, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .natSub, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .natMul, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .natDiv, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .natRem, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .natPow, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .natEqual, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .natLess, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .boolAnd, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .boolOr, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .boolNot, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .boolEqual, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .seqLength .., _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .natBelow _, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .finToNat _, _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .finWiden .., _, .cons _ .nil, _, _ => ⟨trivial, trivial⟩
  | _, _, .seqAt .., .cons xs (.cons i .nil), _, held, e => by
      have items := held.1
      simp only [ownedOp] at e
      split at e
      · rename_i v found
        cases e
        exact everySealed_single _ (items v (List.mem_of_getElem? found))
      · cases e
  | _, _, .seqSlice _ _ result _, .cons xs (.cons first (.cons second .nil)), _, held, e => by
      have items := held.1
      simp only [ownedOp] at e
      split at e
      · cases e
        exact everySealed_single _ fun v found =>
          items v (List.mem_of_mem_drop (List.mem_of_mem_take found))
      · cases e
  | _, _, .seqConcat _ first second, .cons xs (.cons ys .nil), _, held, e => by
      have before := held.1
      have after := held.2.1
      cases e
      refine everySealed_single _ fun v found => ?_
      rcases List.mem_append.mp found with found | found
      · exact before v found
      · exact after v found
  | _, _, .seqFill .., .cons v .nil, _, held, e => by
      cases e
      refine everySealed_single _ fun w found => ?_
      rw [List.eq_of_mem_replicate found]
      exact held.1
  | _, _, .seqSized _ size _, .cons xs .nil, _, held, e => by
      have items := held.1
      simp only [ownedOp] at e
      split at e
      · cases e
        exact everySealed_single _ items
      · cases e
  | _, _, .seqUnsized .., .cons xs .nil, _, held, e => by
      cases e
      exact everySealed_single _ held.1
  | _, _, .makeSeq _ count, vs, _, held, e => by
      cases e
      exact everySealed_single _ (HList.toItems_everySealed count vs held)
  | _, _, .makeTuple items, vs, _, held, e => by
      cases e
      exact everySealed_single _ (Tys.ofHList_everySealed items vs held)
  | _, _, .makeRecord _ _ fields, vs, _, held, e => by
      cases e
      exact everySealed_single _ (Tys.ofHList_everySealed fields vs held)
  | _, _, .getTuple items position _, .cons v .nil, _, held, e => by
      cases e
      exact everySealed_single _ (Tys.getAt_everySealed items position v held.1)
  | _, _, .getRecord _ fields position _, .cons v .nil, _, held, e => by
      cases e
      exact everySealed_single _ (Tys.getAt_everySealed fields position v held.1)
  | _, _, .takeSeq item count, .cons xs .nil, _, held, e => by
      simp only [ownedOp] at e
      split at e
      · rename_i size
        cases e
        exact HList.sizedItems_everySealed xs count size held.1
      · cases e
  | _, _, .takeTuple items, .cons v .nil, _, held, e => by
      cases e
      exact Tys.toHList_everySealed items v held.1
  | _, _, .takeRecord _ _ fields, .cons v .nil, _, held, e => by
      cases e
      exact Tys.toHList_everySealed fields v held.1
  | _, _, .variant _ alternatives position, .cons v .nil, _, held, e => by
      cases e
      exact everySealed_single _ (Tys.injectAt_everySealed alternatives position v held.1)

/-- **A local operation without a sealed type in a signature of its own keeps the
predicate**: the core's own give what their operands held, a literal holds none, and a row or a
function gives values of types that hold none. -/
theorem localOp_everySealed {fns : List (FnHeader V)} (table : FnTable M fns) :
    ∀ {ins outs : List V.Ty} (o : LocalOp V fns ins outs), o.signedSealed = false →
      ∀ (args : HList M.Val ins) (results : HList M.Val outs), args.All (M.EverySealed Q) →
      localOp M table o args = .done results → results.All (M.EverySealed Q)
  | _, _, .row _ signature _, plain, _, results, _, _ => by
      simp only [LocalOp.signedSealed, Bool.or_eq_false_iff] at plain
      exact HList.everySealed_of_plain results plain.2
  | _, _, .owned o, _, args, results, held, e => ownedOp_everySealed o args results held e
  | _, _, .literal τ data reads, _, _, _, _, e => by
      cases e
      exact everySealed_single _ (Ty.readLiteral_everySealed τ data reads)
  | _, _, .call (hdr := hdr) _, plain, _, results, _, _ => by
      simp only [LocalOp.signedSealed, Bool.or_eq_false_iff] at plain
      exact HList.everySealed_of_plain results plain.2

/-! ## A role of a protocol -/

/-- A message's type holds no sealed type, or is one. -/
abbrev sealedFlow (τ : V.Ty) : Prop := τ.sealedWhole = true

/-- A coin's type holds no sealed type; a request's result may. -/
abbrev sealedGiven : GivenKind V → V.Ty → Prop
  | .coin _, τ => τ.holdsSealed = false
  | .request _, _ => True

variable {hs : Headers V} (fns : FnTable M hs.fns)

/-- A role's part of an operation that makes no value of a sealed type keeps the predicate. -/
theorem ProtocolOp.project_keepsSealed (r : Role) (key : Key) {Γ : Ctx (LTy V)}
    {outs ins res : List (LTy V)} (o : ProtocolOp V hs ins res) (plain : o.unseals = false)
    (args : HList (Var Γ) ins) (results : Names res)
    (rest : Term (roleDialect V hs r) (Γ.extend results) outs)
    (later : rest.EveryOp (RoleOp.Kept M (M.EverySealed Q) sealedFlow sealedGiven fns)) :
    (ProtocolOp.project r key o args results rest).EveryOp
      (RoleOp.Kept M (M.EverySealed Q) sealedFlow sealedGiven fns) := by
  cases o with
  | compute R lo operands types held unique =>
      simp only [ProtocolOp.project]
      split
      · exact ⟨fun args outs all run => localOp_everySealed fns lo plain args outs all run, later⟩
      · exact ⟨trivial, later⟩
  | flow kind giver getters holds apart =>
      simp only [ProtocolOp.unseals, Bool.not_eq_false'] at plain
      have whole := plain
      simp only [ProtocolOp.project]
      split
      · exact ⟨whole, later⟩
      · split
        · exact ⟨whole, later⟩
        · exact ⟨trivial, later⟩
  | given kind owner hearers operands τ typed held apart =>
      have typedOk : sealedGiven kind τ := by
        cases kind with
        | coin law => simpa [ProtocolOp.unseals] using plain
        | request service => trivial
      simp only [ProtocolOp.project]
      split
      · next ho =>
          subst ho
          exact ⟨typedOk, later⟩
      · split
        · exact ⟨typedOk, later⟩
        · exact ⟨trivial, later⟩
  | narrow R among =>
      simp only [ProtocolOp.project]
      split
      · exact ⟨trivial, later⟩
      · exact ⟨trivial, later⟩
  | apply callee roles distinct covers operands fits => exact ⟨trivial, later⟩

mutual
  /-- **The role programs of a body in which no instruction makes a value of a sealed type**:
  every operation of each keeps the predicate. -/
  theorem project_keepsSealed (r : Role) :
      ∀ {Γ : Ctx (LTy V)} {outs : List (LTy V)} (t : Term (protocolDialect V hs) Γ outs)
        (blocks : List (Key × Nat)), Term.unsealedAt blocks t = none →
        (project r t).EveryOp (RoleOp.Kept M (M.EverySealed Q) sealedFlow sealedGiven fns)
    | _, _, .ret _, _, _ => trivial
    | _, _, .op key o args results rest, blocks, none_ => by
        simp only [Term.unsealedAt] at none_
        have plain : o.unseals = false := by
          cases h : o.unseals with
          | true => simp [h] at none_
          | false => rfl
        simp only [plain, Bool.cond_false] at none_
        simp only [project]
        exact ProtocolOp.project_keepsSealed fns r key o plain args results _
          (project_keepsSealed r rest blocks none_)
    | _, _, .guard key ps c ok why rest, blocks, none_ => by
        simp only [Term.unsealedAt] at none_
        simp only [project]
        by_cases h : r ∈ ps
        · rw [dite_eq_left h]
          exact ⟨trivial, project_keepsSealed r rest blocks none_⟩
        · rw [dite_eq_right h]
          exact project_keepsSealed r rest blocks none_
    | _, _, .choose key ps c ok gives onTrue onFalse results rest, blocks, none_ => by
        simp only [Term.unsealedAt] at none_
        have first : Term.unsealedAt blocks onTrue = none := by
          cases found : Term.unsealedAt blocks onTrue with
          | none => rfl
          | some _ => simp [found] at none_
        simp only [first] at none_
        have second : Term.unsealedAt blocks onFalse = none := by
          cases found : Term.unsealedAt blocks onFalse with
          | none => rfl
          | some _ => simp [found] at none_
        simp only [second] at none_
        simp only [project]
        by_cases h : r ∈ ps
        · rw [dite_eq_left h]
          exact ⟨⟨project_keepsSealed r onTrue blocks first,
            project_keepsSealed r onFalse blocks second⟩,
            project_keepsSealed r rest blocks none_⟩
        · rw [dite_eq_right h]
          exact ⟨trivial, project_keepsSealed r rest blocks none_⟩
    | _, _, .cases key ps x ok gives arms results rest, blocks, none_ => by
        simp only [Term.unsealedAt] at none_
        have first : Arms.unsealedAt blocks arms = none := by
          cases found : Arms.unsealedAt blocks arms with
          | none => rfl
          | some _ => simp [found] at none_
        simp only [first] at none_
        simp only [project]
        by_cases h : r ∈ ps
        · rw [dite_eq_left h]
          exact ⟨projectArms_keepsSealed r arms blocks first,
            project_keepsSealed r rest blocks none_⟩
        · rw [dite_eq_right h]
          exact ⟨trivial, project_keepsSealed r rest blocks none_⟩
    | _, _, .loop key ps times gives init inputs body results rest, blocks, none_ => by
        simp only [Term.unsealedAt] at none_
        have first : Term.unsealedAt blocks body = none := by
          cases found : Term.unsealedAt blocks body with
          | none => rfl
          | some _ => simp [found] at none_
        simp only [first] at none_
        simp only [project]
        by_cases h : r ∈ ps
        · rw [dite_eq_left h]
          have both := And.intro (project_keepsSealed r body blocks first)
            (project_keepsSealed r rest blocks none_)
          cases times with
          | fixed n => exact both
          | value count ok => exact both
        · rw [dite_eq_right h]
          exact ⟨trivial, project_keepsSealed r rest blocks none_⟩
    | _, _, .block key number body results rest, blocks, none_ => by
        simp only [Term.unsealedAt] at none_
        have first : Term.unsealedAt (blocks ++ [(key, number)]) body = none := by
          cases found : Term.unsealedAt (blocks ++ [(key, number)]) body with
          | none => rfl
          | some _ => simp [found] at none_
        simp only [first] at none_
        simp only [project]
        exact ⟨project_keepsSealed r body _ first, project_keepsSealed r rest blocks none_⟩
    | _, _, .attempt key w owns inputs body results rest, blocks, none_ => by
        simp only [Term.unsealedAt] at none_
        have first : Term.unsealedAt blocks body = none := by
          cases found : Term.unsealedAt blocks body with
          | none => rfl
          | some _ => simp [found] at none_
        simp only [first] at none_
        simp only [project]
        exact ⟨project_keepsSealed r body blocks first,
          project_keepsSealed r rest blocks none_⟩
  theorem projectArms_keepsSealed (r : Role) :
      ∀ {Γ : Ctx (LTy V)} {mid payloads : List (LTy V)}
        (arms : Arms (protocolDialect V hs) Γ mid payloads) (blocks : List (Key × Nat)),
        Arms.unsealedAt blocks arms = none →
        (projectArms r arms).EveryOp (RoleOp.Kept M (M.EverySealed Q) sealedFlow sealedGiven fns)
    | _, _, _, .nil, _, _ => trivial
    | _, _, _, .cons inputs arm rest, blocks, none_ => by
        simp only [Arms.unsealedAt] at none_
        have first : Term.unsealedAt blocks arm = none := by
          cases found : Term.unsealedAt blocks arm with
          | none => rfl
          | some _ => simp [found] at none_
        simp only [first] at none_
        simp only [projectArms]
        exact ⟨project_keepsSealed r arm blocks first,
          projectArms_keepsSealed r rest blocks none_⟩
end

/-- Every operation of every role of the protocols of a typed program keeps the predicate. -/
theorem Defs.rolesKeep_sealed : ∀ {hs : Headers V} (defs : Defs V hs),
    Defs.RolesKeep (M.EverySealed Q) sealedFlow sealedGiven defs
  | _, .nil => trivial
  | _, .fn _ _ _ _ rest _ => Defs.rolesKeep_sealed rest
  | _, .protocol _ _ body ok rest =>
      ⟨fun r => project_keepsSealed (Defs.fnTable M rest) r body [] ok.sealed,
        Defs.rolesKeep_sealed rest⟩

unseal roleMeaning in
/-- **A role of a typed program holds no sealed value but those that it was given or got**: on
inputs whose sealed values satisfy `Q`, against replies whose sealed values do, every value
that it sends has only sealed values that do, a message that it gives or gets has a type that
holds no sealed type or is one, a coin has a type that holds none, and what it returns has
only sealed values that satisfy `Q`. -/
theorem roleMeaning_keepsSealed (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (r : Role) (path : List Frame)
    (args : HList (RV M r) hdr.ins) (held : args.All (RV.All M (M.EverySealed Q) r)) :
    (roleMeaning M p callee r path args).Each (ROp.Answered M (M.EverySealed Q))
      (ROp.Kept M (M.EverySealed Q) sealedFlow sealedGiven)
      (fun ys => ys.All (RV.All M (M.EverySealed Q) r)) (fun _ => True) :=
  Defs.rTable_keeps everySealedLaw p.defs (Defs.rolesKeep_sealed p.defs) hdr callee r path args
    held

end

end Zkc.Core
