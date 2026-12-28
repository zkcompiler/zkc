module

public import Demonstrandum.Statement.Games
public import Demonstrandum.Statement.Messages
public import Quod.Datum.Check.Code
import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Checked.SafeLaws
import Demonstrandum.Semantics.Types.Facts
import Demonstrandum.Semantics.Types.Instantiate
import Quod.Datum.Check.Mentions

/-!
# What checked code asks and takes

The operations that code in hand can ask stand in the interface of its signature. Where the code is
checked, each of them that is none of an interaction is declared, by the vocabulary that the code is
checked at or by the core (`Quod.Datum.Resolved.declares_of_checked`). So beside the operations of
an interaction checked code asks a private draw, the oracle message at a name, and operations that
the vocabulary declares (`Quod.Datum.Resolved.asks_of_checked`).

A value that code takes can hold an oracle message only of a kind that is declared. So where the
vocabulary declares none, what checked code takes is data at every natural
(`Quod.Datum.Resolved.isData_of_checked`).
-/

namespace Quod.Datum

open Demonstrandum

section

variable {vocabulary : Vocabulary} {naturals : Nat} {families : List FamilySignature}
  {classes : Nat → Option TypeClass}

mutual

/-- A written type holds no oracle message but at a family parameter, where the vocabulary that
declares what it mentions declares no kind of them. -/
private theorem Ty.isData_of_declares (none : vocabulary.kinds = []) :
    (type : Ty) → (indices : Nat) →
      type.wellScoped naturals (families.map (·.arity)) indices = true →
        vocabulary.declares classes type = true →
          type.isData (fun position => decide (position < families.length)) = true
  | .bool, _, _, _ | .nat, _, _, _ | .bytes, _, _, _ | .bounded _, _, _, _
  | .primitive _, _, _, _ => rfl
  | .sequence item _, _, written, declared => by
    simp only [Ty.wellScoped, Bool.and_eq_true] at written
    rw [Vocabulary.declares] at declared
    rw [Ty.isData]
    exact item.isData_of_declares none _ written.1 declared
  | .tuple items, _, written, declared | .variant items, _, written, declared => by
    rw [Ty.wellScoped] at written
    rw [Vocabulary.declares] at declared
    rw [Ty.isData]
    exact Ty.isDataAll_of_declares none items _ written declared
  | .handle kind _ _, _, _, declared => by
    simp [Vocabulary.declares, Vocabulary.kind?, none] at declared
  | .parameter position _, _, written, _ => by
    simp only [Ty.wellScoped, Bool.and_eq_true, beq_iff_eq, List.getElem?_map] at written
    rw [Ty.isData, decide_eq_true_eq]
    by_contra outside
    simp [List.getElem?_eq_none (Nat.le_of_not_lt outside)] at written
termination_by structural type => type

private theorem Ty.isDataAll_of_declares (none : vocabulary.kinds = []) :
    (types : List Ty) → (indices : Nat) →
      Ty.wellScopedAll naturals (families.map (·.arity)) indices types = true →
        vocabulary.declaresAll classes types = true →
          Ty.isDataAll (fun position => decide (position < families.length)) types = true
  | [], _, _, _ => rfl
  | type :: rest, _, written, declared => by
    simp only [Ty.wellScopedAll, Bool.and_eq_true] at written
    simp only [Vocabulary.declaresAll, Bool.and_eq_true] at declared
    simp only [Ty.isDataAll, Bool.and_eq_true]
    exact ⟨type.isData_of_declares none _ written.1 declared.1,
      Ty.isDataAll_of_declares none rest _ written.2 declared.2⟩
termination_by structural types => types

end

end

namespace Resolved

public section

variable {v : Vocabulary} {statement : Bool} {code : Resolved} {key : OperationKey}

/-- **An operation that checked code asks is one that the vocabulary declares**, where it is none of
an interaction: the code's own interface is over its vocabulary, and an operation that a parameter
of the interface is bound to is declared or is one that hears. -/
theorem declares_of_checked (checked : code.checked v statement = true)
    (asked : key ∈ code.signature.interface.keys) (apart : Core.isInteraction key = false) :
    v.declaresOperation key = true := by
  obtain ⟨written, naturals, families, interfaces, slots, packages⟩ := code
  simp only [Resolved.checked, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨holds, passes⟩, fits⟩, -⟩, -⟩ := checked
  simp only [Resolved.signature, Signature.atInstance, Interface.at, List.mem_eraseDups,
    List.mem_append, List.mem_flatten, List.mem_map] at asked
  rcases asked with own | ⟨_, ⟨use, -, rfl⟩, bound⟩
  · have declared := Def.mentions_declared (ok_of_passed passes)
    rw [Def.mentions, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true,
      Signature.mentions, List.all_append, Bool.and_eq_true, Interface.mentions,
      Vocabulary.declaresMention_all] at declared
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp declared.1.2.2 key own)
    exact Option.isSome_of_eq_some (Vocabulary.operationInScope?_of_holds holds found)
  cases use with
  | direct position =>
    simp only [Header.fits, Bool.and_eq_true] at fits
    obtain ⟨⟨⟨⟨⟨⟨-, long⟩, supplied⟩, -⟩, -⟩, -⟩, -⟩ := fits
    rw [InterfaceUse.read, List.getD_eq_getElem?_getD] at bound
    by_cases within : position < interfaces.length
    · have there : position < written.toHeader.interfaces.length := (beq_iff_eq.mp long) ▸ within
      have one := List.all_eq_true.mp supplied
        (written.toHeader.interfaces[position], interfaces[position])
        (List.mem_iff_getElem.mpr ⟨position, by simp [within, there], by simp⟩)
      rw [List.getElem?_eq_getElem within] at bound
      exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp one key bound)).2
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt within)] at bound
      cases bound
  | hear position =>
    obtain ⟨said, -, hears⟩ := List.mem_filterMap.mp bound
    exfalso
    revert apart
    unfold Core.hearing at hears
    split at hears
    · next hearing _ part =>
      cases hears
      unfold Core.publicPart at part
      split at part
      · split at part
        · cases part; decide
        · split at part
          · cases part; decide
          · split at part <;> cases part
      · cases part
        simp [Core.isInteraction, Core.publicPart]
      · cases part
      · cases part
    · cases hears

/-- **What checked code asks beside an interaction**: a private draw, the query of a kind of oracle
message, or an operation that the vocabulary declares. -/
theorem asks_of_checked (checked : code.checked v statement = true)
    (asked : key ∈ code.signature.interface.keys) (apart : Core.isInteraction key = false) :
    key = Core.sample.key ∨ key ∈ storeKeys v ∨
      ∃ declaration ∈ v.operations, declaration.key = key := by
  have declares := declares_of_checked checked asked apart
  obtain ⟨declaration, found⟩ := Option.isSome_iff_exists.mp declares
  cases key with
  | ofKind kind part =>
    cases part with
    | send | receive => simp [Core.isInteraction, Core.publicPart] at apart
    | query =>
      obtain ⟨one, there, -⟩ := Option.map_eq_some_iff.mp
        (show (v.kind? kind).map (·.operation .query) = some declaration from found)
      have named : one.key = kind := by simpa using List.find?_some there
      exact .inr (.inl (List.mem_flatMap.mpr
        ⟨one, List.mem_of_find?_eq_some there, by simp [named]⟩))
  | declared key =>
    rcases Option.or_eq_some_iff.mp found with core | ⟨-, own⟩
    · left
      have same : declaration.key = .declared key := by simpa using List.find?_some core
      have member := List.mem_of_find?_eq_some core
      rw [← same] at apart ⊢
      simp only [Core.vocabulary, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | rfl
        | exact absurd apart (by decide)
    · exact .inr (.inr
        ⟨declaration, List.mem_of_find?_eq_some own, by simpa using List.find?_some own⟩)

/-- **What checked code takes is data at every natural, where the vocabulary declares no kind of
oracle message**: its own types hold one of no kind but in a family, and neither do the types that
it is given for its families. -/
theorem isData_of_checked (none : v.kinds = []) (checked : code.checked v statement = true)
    {given : List Nat} {type : GroundTy} (taken : type ∈ parametersAt code given) :
    type.isData = true := by
  obtain ⟨written, own, supplied, interfaces, slots, packages⟩ := code
  simp only [Resolved.checked, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨holds, passes⟩, fits⟩, -⟩, -⟩ := checked
  have empty : written.vocabulary.kinds = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun kind inside => by
      have found := Vocabulary.kind?_of_holds holds inside
      simp [Vocabulary.kind?, none] at found
  simp only [Header.fits, Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, count⟩, formed⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := fits
  simp only [parametersAt, Resolved.signature, Signature.atInstance, List.map_map,
    List.mem_map, Function.comp_apply] at taken
  obtain ⟨parameter, member, rfl⟩ := taken
  have signed := (rules_of_check (ok_of_passed passes)).2
  rw [Signature.scoped, Bool.and_eq_true, List.all_eq_true] at signed
  have well := signed.1 parameter (List.mem_cons_of_mem _ member)
  simp only [Vocabulary.forms, Bool.and_eq_true] at well
  rw [Ty.eval_atInstance_unscoped]
  refine isData_eval _ _ _ (fun position inside arguments => ?_) parameter []
    (parameter.isData_of_declares empty 0 well.1.1 well.2)
  have below : position < supplied.length := count ▸ of_decide_eq_true inside
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem below,
    Option.map_some, Option.getD_some, Ty.family]
  have one := List.all_eq_true.mp formed (written.families[position]'(count ▸ below),
    supplied[position]) (List.mem_iff_getElem.mpr ⟨position, by simp [below, ← count], by simp⟩)
  simp only [Vocabulary.forms, Bool.and_eq_true] at one
  exact isData_eval _ _ _ (fun _ none => absurd (of_decide_eq_true none) (Nat.not_lt_zero _)) _ _
    ((supplied[position]).isData_of_declares (families := []) none _ one.1.1.1 one.1.2)

end

end Resolved

end Quod.Datum
