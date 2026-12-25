module

public import Quod.Datum.Check.Mentions

/-!
# A checked vocabulary and the vocabularies that it holds

A vocabulary that passes its check lists its declarations in increasing order of their keys, each
key once and none of the core's. So it holds itself (`Vocabulary.holds_self`), and of the
vocabularies that one vocabulary holds each is given by the set of its declarations
(`Vocabulary.eq_of_declared`): two that pass the check and have the same declarations are one.
-/

namespace Quod.Datum

@[expose] public section

/-! ## Keys in increasing order -/

/-- Keys in increasing order are strictly so, each below every later one. -/
theorem pairwise_of_increasing : {keys : List Key} → increasing keys = true →
    keys.Pairwise fun first second => first.code < second.code
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton ..
  | first :: second :: rest, ordered => by
    rw [increasing, Bool.and_eq_true, decide_eq_true_eq] at ordered
    have later := pairwise_of_increasing ordered.2
    refine .cons (fun key member => ?_) later
    rcases List.mem_cons.mp member with rfl | member
    · exact ordered.1
    · exact Nat.lt_trans ordered.1 (List.rel_of_pairwise_cons later member)

/-- Keys of which each is below every later one are in increasing order. -/
theorem increasing_of_pairwise : {keys : List Key} →
    keys.Pairwise (fun first second => first.code < second.code) → increasing keys = true
  | [], _ | [_], _ => rfl
  | first :: second :: rest, ordered => by
    rw [increasing, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨List.rel_of_pairwise_cons ordered List.mem_cons_self,
      increasing_of_pairwise ordered.of_cons⟩

/-- Some items of a list in increasing order are in increasing order. -/
theorem increasing_filter {α : Type} {key : α → Key} {items : List α} (chosen : α → Bool)
    (ordered : increasing (items.map key) = true) :
    increasing ((items.filter chosen).map key) = true :=
  increasing_of_pairwise ((pairwise_of_increasing ordered).sublist (List.filter_sublist.map key))

/-- Two lists in increasing order of the keys of their items that hold the same items are one. -/
theorem eq_of_increasing {α : Type} (key : α → Key) {one other : List α}
    (ordered : increasing (one.map key) = true) (ordered' : increasing (other.map key) = true)
    (same : ∀ item, item ∈ one ↔ item ∈ other) : one = other := by
  have first := List.pairwise_map.mp (pairwise_of_increasing ordered)
  have second := List.pairwise_map.mp (pairwise_of_increasing ordered')
  have apart {items : List α} (sorted : items.Pairwise fun a b => (key a).code < (key b).code) :
      items.Nodup :=
    sorted.imp fun {a b} less => fun equal : a = b => Nat.lt_irrefl _ (equal ▸ less)
  exact ((List.perm_ext_iff_of_nodup (apart first) (apart second)).mpr same).eq_of_pairwise
    (fun _ _ _ _ less more => absurd less (Nat.lt_asymm more)) first second

/-- A list in increasing order has an item under its own key. -/
theorem find?_of_increasing {α κ : Type} [DecidableEq κ] {key : α → κ} {place : α → Key}
    (one : ∀ first second, key first = key second → place first = place second) :
    {items : List α} → increasing (items.map place) = true → ∀ item ∈ items,
      items.find? (key · = key item) = some item
  | [], _ => fun _ none => nomatch none
  | first :: rest, ordered => by
    have later := pairwise_of_increasing ordered
    intro item member
    rcases List.mem_cons.mp member with rfl | member
    · exact List.find?_cons_of_pos (decide_eq_true rfl)
    · have below := List.rel_of_pairwise_cons later (List.mem_map_of_mem member)
      rw [List.find?_cons_of_neg fun same => Nat.lt_irrefl _
        (one _ _ (of_decide_eq_true same) ▸ below)]
      exact find?_of_increasing one (increasing_of_pairwise later.of_cons) item member

/-! ## The operations of a vocabulary -/

/-- The key of a declaration of an operation. A vocabulary that passes its check lists no operation
of a kind, so the default is not read there. -/
def OperationDecl.listedKey (declaration : OperationDecl) : Key :=
  declaration.key.listed?.getD ⟨0⟩

/-- The rule on the operations of a vocabulary: each is a declared one, in increasing order of the
keys. -/
theorem operations_of_rule : {operations : List OperationDecl} →
    ((operations.mapM fun (declaration : OperationDecl) =>
      declaration.key.listed?).map increasing).getD false =
      true → (∀ one ∈ operations, ∃ key, one.key = .declared key) ∧
        increasing (operations.map (·.listedKey)) = true := by
  intro operations rule
  have go : (operations : List OperationDecl) → (keys : List Key) →
      operations.mapM (fun declaration : OperationDecl => declaration.key.listed?) = some keys →
        (∀ one ∈ operations, ∃ key, one.key = .declared key) ∧
          operations.map (·.listedKey) = keys := by
    intro operations
    induction operations with
    | nil => intro keys found; cases found; exact ⟨fun _ none => (nomatch none), rfl⟩
    | cons first rest ih =>
      intro keys found
      rw [List.mapM_cons] at found
      cases key : first.key with
      | ofKind _ _ => rw [key] at found; nomatch found
      | declared own =>
        rw [key] at found
        cases others : rest.mapM (fun declaration : OperationDecl => declaration.key.listed?) with
        | none => rw [others] at found; nomatch found
        | some keys =>
          rw [others] at found
          cases found
          obtain ⟨listed, same⟩ := ih keys others
          refine ⟨List.forall_mem_cons.mpr ⟨⟨own, key⟩, listed⟩, ?_⟩
          rw [List.map_cons, same, OperationDecl.listedKey, key]
          rfl
  cases keys : operations.mapM (fun declaration : OperationDecl => declaration.key.listed?) with
  | none => rw [keys] at rule; nomatch rule
  | some keys' =>
    rw [keys] at rule
    obtain ⟨listed, same⟩ := go operations keys' keys
    exact ⟨listed, same ▸ rule⟩

/-- The rule on the operations of a vocabulary, from the order of their keys. -/
theorem rule_of_operations {operations : List OperationDecl}
    (listed : ∀ one ∈ operations, ∃ key, one.key = .declared key)
    (ordered : increasing (operations.map (·.listedKey)) = true) :
    ((operations.mapM fun (declaration : OperationDecl) =>
      declaration.key.listed?).map increasing).getD false = true := by
  have go : (operations : List OperationDecl) →
      (∀ one ∈ operations, ∃ key, one.key = .declared key) →
        operations.mapM (fun declaration : OperationDecl => declaration.key.listed?) =
          some (operations.map (·.listedKey)) := by
    intro operations
    induction operations with
    | nil => exact fun _ => rfl
    | cons first rest ih =>
      intro listed
      obtain ⟨key, declared⟩ := listed first List.mem_cons_self
      rw [List.mapM_cons, ih fun one member => listed one (List.mem_cons_of_mem _ member),
        List.map_cons, OperationDecl.listedKey, declared]
      rfl
  rw [go operations listed]
  exact ordered

/-! ## What a vocabulary lists and what is in scope of it -/

/-- What is in scope of a vocabulary is in scope of every one, or the vocabulary lists it. -/
theorem Vocabulary.listed_of_declares {vocabulary : Vocabulary} {mention : Mention}
    (inScope : vocabulary.declaresMention mention = true) :
    (∀ other : Vocabulary, other.declaresMention mention = true) ∨
      ∃ declaration ∈ vocabulary.declared, declaration.1 = mention := by
  simp only [Vocabulary.declared, List.mem_append, List.mem_map]
  match mention with
  | .type key =>
    obtain ⟨found, same⟩ := Option.isSome_iff_exists.mp inScope
    have there := find?_key TypeDecl.key _ _ _ same
    exact .inr ⟨_, .inl (.inl (.inl ⟨found, there.1, rfl⟩)), congrArg Mention.type there.2⟩
  | .function key =>
    cases core : Core.vocabulary.function? key with
    | some declaration =>
      refine .inl fun other => ?_
      rw [Vocabulary.declaresMention, Vocabulary.functionInScope?, core]
      rfl
    | none =>
      rw [Vocabulary.declaresMention, Vocabulary.functionInScope?, core, Option.none_or] at inScope
      obtain ⟨found, same⟩ := Option.isSome_iff_exists.mp inScope
      have there := find?_key FunctionDecl.key _ _ _ same
      exact .inr ⟨_, .inl (.inl (.inr ⟨found, there.1, rfl⟩)),
        congrArg Mention.function there.2⟩
  | .operation (.declared key) =>
    cases core : Core.vocabulary.operation? (.declared key) with
    | some declaration =>
      refine .inl fun other => ?_
      rw [Vocabulary.declaresMention, Vocabulary.declaresOperation, Vocabulary.operationInScope?,
        core]
      rfl
    | none =>
      rw [Vocabulary.declaresMention, Vocabulary.declaresOperation, Vocabulary.operationInScope?,
        core, Option.none_or] at inScope
      obtain ⟨found, same⟩ := Option.isSome_iff_exists.mp inScope
      have there := find?_key OperationDecl.key _ _ _ same
      exact .inr ⟨_, .inl (.inr ⟨found, there.1, rfl⟩), congrArg Mention.operation there.2⟩
  | .kind key =>
    obtain ⟨found, same⟩ := Option.isSome_iff_exists.mp inScope
    have there := find?_key KindDecl.key _ _ _ same
    exact .inr ⟨_, .inr ⟨found, there.1, rfl⟩, congrArg Mention.kind there.2⟩

/-- What a vocabulary lists is in scope of it. The premise leaves out an operation of a kind, which
a vocabulary that passes its check does not list. -/
theorem Vocabulary.declares_of_listed {vocabulary other : Vocabulary}
    {declaration : Mention × List Mention} (member : declaration ∈ vocabulary.declared)
    (inScope : other.declaresMention declaration.1 = true) :
    vocabulary.declaresMention declaration.1 = true := by
  have found {α κ : Type} [DecidableEq κ] (key : α → κ) {items : List α} {item : α}
      (member : item ∈ items) : (items.find? (key · = key item)).isSome = true :=
    List.find?_isSome.mpr ⟨item, member, decide_eq_true rfl⟩
  simp only [Vocabulary.declared, List.mem_append, List.mem_map] at member
  rcases member with ((⟨own, member, rfl⟩ | ⟨own, member, rfl⟩) | ⟨own, member, rfl⟩) |
    ⟨own, member, rfl⟩
  · exact found TypeDecl.key member
  · rw [Vocabulary.declaresMention, Vocabulary.functionInScope?, Option.isSome_or,
      Bool.or_eq_true]
    exact .inr (found FunctionDecl.key member)
  · have listed := found OperationDecl.key member
    dsimp only at inScope ⊢
    cases key : own.key with
    | ofKind _ _ => rw [key] at inScope; nomatch inScope
    | declared key' =>
      rw [key] at listed
      rw [Vocabulary.declaresMention, Vocabulary.declaresOperation, Vocabulary.operationInScope?,
        Option.isSome_or, Bool.or_eq_true]
      exact .inr listed
  · exact found KindDecl.key member

section

variable {whole one other : Vocabulary}

/-- The core declares nothing that a checked vocabulary lists. -/
theorem Vocabulary.core_of_listed (checked : one.check = .ok ())
    {declaration : Mention × List Mention} (member : declaration ∈ one.declared) :
    Vocabulary.none.declaresMention declaration.1 = false := by
  have rules := holds_of_firstRefused _ checked
  simp only [Vocabulary.coreRules, List.mem_append, List.mem_map, or_imp, forall_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Option.isNone_iff_eq_none] at rules
  obtain ⟨-, -, ⟨⟨-, functions⟩, operations⟩, -⟩ := rules
  simp only [Vocabulary.declared, List.mem_append, List.mem_map] at member
  rcases member with ((⟨own, member, rfl⟩ | ⟨own, member, rfl⟩) | ⟨own, member, rfl⟩) |
    ⟨own, member, rfl⟩
  · rfl
  · rw [Vocabulary.declaresMention, Vocabulary.functionInScope?, functions own member]
    rfl
  · have absent := operations own member
    dsimp only
    cases key : own.key with
    | ofKind _ _ => rfl
    | declared _ =>
      rw [key] at absent
      rw [Vocabulary.declaresMention, Vocabulary.declaresOperation, Vocabulary.operationInScope?,
        absent]
      rfl
  · rfl

/-! ## The vocabularies that one vocabulary holds -/

/-- A vocabulary that passes its check holds itself: no key is there twice. -/
theorem Vocabulary.holds_self {vocabulary : Vocabulary} (checked : vocabulary.check = .ok ()) :
    vocabulary.holds vocabulary = true := by
  have rules := holds_of_firstRefused _ checked
  simp only [Vocabulary.formRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_imp, forall_and, forall_eq] at rules
  obtain ⟨⟨types, functions, operations, kinds, -⟩, -⟩ := rules
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  exact ⟨⟨⟨find?_of_increasing (fun _ _ same => same) types,
    find?_of_increasing (fun _ _ same => same) functions⟩,
    find?_of_increasing (fun _ _ same => by rw [OperationDecl.listedKey, same]; rfl)
      (operations_of_rule operations).2⟩,
    find?_of_increasing (fun _ _ same => same) kinds⟩

/-- Two vocabularies that one holds give one declaration to a key that both declare. -/
theorem Vocabulary.same_of_holds (held : whole.holds one = true)
    (held' : whole.holds other = true) :
    (∀ first ∈ one.types, ∀ second ∈ other.types, first.key = second.key → first = second) ∧
      (∀ first ∈ one.functions, ∀ second ∈ other.functions, first.key = second.key →
        first = second) ∧
      (∀ first ∈ one.operations, ∀ second ∈ other.operations, first.key = second.key →
        first = second) ∧
      ∀ first ∈ one.kinds, ∀ second ∈ other.kinds, first.key = second.key → first = second := by
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at held held'
  obtain ⟨⟨⟨types, functions⟩, operations⟩, kinds⟩ := held
  obtain ⟨⟨⟨types', functions'⟩, operations'⟩, kinds'⟩ := held'
  refine ⟨fun first member second member' same => ?_, fun first member second member' same => ?_,
    fun first member second member' same => ?_, fun first member second member' same => ?_⟩
  · exact Option.some.inj ((types first member).symm.trans (same ▸ types' second member'))
  · exact Option.some.inj ((functions first member).symm.trans (same ▸ functions' second member'))
  · exact Option.some.inj ((operations first member).symm.trans
      (same ▸ operations' second member'))
  · exact Option.some.inj ((kinds first member).symm.trans (same ▸ kinds' second member'))

/-- The same of the declarations as mentions, each with what it mentions. -/
theorem Vocabulary.declared_of_holds (held : whole.holds one = true)
    (held' : whole.holds other = true) {first second : Mention × List Mention}
    (member : first ∈ one.declared) (member' : second ∈ other.declared)
    (same : first.1 = second.1) : first = second := by
  obtain ⟨-, functions, operations, kinds⟩ := same_of_holds held held'
  simp only [Vocabulary.declared, List.mem_append, List.mem_map] at member member'
  rcases member with ((⟨own, member, rfl⟩ | ⟨own, member, rfl⟩) | ⟨own, member, rfl⟩) |
      ⟨own, member, rfl⟩ <;>
    rcases member' with ((⟨own', member', rfl⟩ | ⟨own', member', rfl⟩) | ⟨own', member', rfl⟩) |
      ⟨own', member', rfl⟩ <;> simp only [reduceCtorEq, Mention.type.injEq, Mention.function.injEq,
        Mention.operation.injEq, Mention.kind.injEq] at same
  · rw [same]
  · rw [functions own member own' member' same]
  · rw [operations own member own' member' same]
  · rw [kinds own member own' member' same]

/-- Each list of a vocabulary is among the lists of another where the declarations of the one are
among those of the other and one vocabulary holds both. -/
theorem Vocabulary.lists_of_declared (held : whole.holds one = true)
    (held' : whole.holds other = true)
    (among : ∀ declaration ∈ one.declared, declaration ∈ other.declared) :
    (∀ item ∈ one.types, item ∈ other.types) ∧ (∀ item ∈ one.functions, item ∈ other.functions) ∧
      (∀ item ∈ one.operations, item ∈ other.operations) ∧
      ∀ item ∈ one.kinds, item ∈ other.kinds := by
  obtain ⟨types, functions, operations, kinds⟩ := same_of_holds held held'
  simp only [Vocabulary.declared, List.mem_append, List.mem_map, or_imp, forall_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Prod.mk.injEq, reduceCtorEq, false_and,
    and_false, exists_false, or_false, false_or, Mention.type.injEq, Mention.function.injEq,
    Mention.operation.injEq, Mention.kind.injEq, and_true] at among
  obtain ⟨⟨⟨t, f⟩, o⟩, k⟩ := among
  refine ⟨fun item member => ?_, fun item member => ?_, fun item member => ?_,
    fun item member => ?_⟩
  · obtain ⟨found, there, same⟩ := t item member
    exact types item member found there same.symm ▸ there
  · obtain ⟨found, there, same, _⟩ := f item member
    exact functions item member found there same.symm ▸ there
  · obtain ⟨found, there, same, _⟩ := o item member
    exact operations item member found there same.symm ▸ there
  · obtain ⟨found, there, same, _⟩ := k item member
    exact kinds item member found there same.symm ▸ there

/-- Of two vocabularies that one holds, one that passes its check holds the other where it has every
declaration of the other. -/
theorem Vocabulary.holds_of_declared (held : whole.holds one = true)
    (held' : whole.holds other = true) (checked : one.check = .ok ())
    (among : ∀ declaration ∈ other.declared, declaration ∈ one.declared) :
    one.holds other = true := by
  have self := holds_self checked
  obtain ⟨types, functions, operations, kinds⟩ := lists_of_declared held' held among
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true] at self ⊢
  obtain ⟨⟨⟨t, f⟩, o⟩, k⟩ := self
  exact ⟨⟨⟨fun item member => t item (types item member),
    fun item member => f item (functions item member)⟩,
    fun item member => o item (operations item member)⟩,
    fun item member => k item (kinds item member)⟩

/-- **Two vocabularies that pass the check and have the same declarations are one**, where one
vocabulary holds both. -/
theorem Vocabulary.eq_of_declared (held : whole.holds one = true)
    (held' : whole.holds other = true) (checked : one.check = .ok ())
    (checked' : other.check = .ok ())
    (among : ∀ declaration ∈ one.declared, declaration ∈ other.declared)
    (among' : ∀ declaration ∈ other.declared, declaration ∈ one.declared) : one = other := by
  have rules := holds_of_firstRefused _ checked
  have rules' := holds_of_firstRefused _ checked'
  simp only [Vocabulary.formRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_imp, forall_and, forall_eq] at rules rules'
  obtain ⟨⟨t, f, o, k, -⟩, -⟩ := rules
  obtain ⟨⟨t', f', o', k', -⟩, -⟩ := rules'
  obtain ⟨types, functions, operations, kinds⟩ := lists_of_declared held held' among
  obtain ⟨types', functions', operations', kinds'⟩ := lists_of_declared held' held among'
  obtain ⟨_, _, _, _⟩ := one
  obtain ⟨_, _, _, _⟩ := other
  congr 1
  · exact eq_of_increasing _ t t' fun item => ⟨types item, types' item⟩
  · exact eq_of_increasing _ f f' fun item => ⟨functions item, functions' item⟩
  · exact eq_of_increasing _ (operations_of_rule o).2 (operations_of_rule o').2
      fun item => ⟨operations item, operations' item⟩
  · exact eq_of_increasing _ k k' fun item => ⟨kinds item, kinds' item⟩

end

end

end Quod.Datum
