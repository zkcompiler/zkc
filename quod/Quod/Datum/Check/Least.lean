module

public import Quod.Datum.Check.Header
public import Quod.Datum.Check.Held
import Quod.Datum.Induction

/-!
# The least vocabulary of checked code

Of an item that passes its check the least vocabulary (`Quod.Datum.Least`) is enough, is needed, and
is one.

- *Enough*: the item passes the check with it (`Def.least_check`, `Package.least_check`), and so
  does code in hand with the least vocabulary at every item of the tree (`Resolved.least_checked`).
- *Needed*: every vocabulary of the same declarations with which the item passes holds it
  (`Def.least_held`, `Package.least_held`), so without any one of its declarations the item is
  refused (`Def.least_erased`, `Package.least_erased`).
- *One*: with two vocabularies with which it passes, and which one vocabulary holds, an item has one
  least vocabulary (`Def.least_eq`, `Package.least_eq`). So two pieces of checked code in hand that
  differ in the vocabularies of their headers alone are the same with the least ones
  (`Resolved.least_eq`).

The premise of the last is that one vocabulary holds both. Two units may give one key to two
declarations, and code over the one is other code than the same text over the other.
-/

namespace Quod.Datum

@[expose] public section

/-! ## What is kept passes the check -/

/-- A check whose rules all hold passes. -/
theorem firstRefused_of_holds : (rules : List (Bool × CheckError)) →
    (∀ rule ∈ rules, rule.1 = true) → firstRefused rules = .ok ()
  | [], _ => rfl
  | (_, _) :: rest, holds => by
    cases holds _ List.mem_cons_self
    exact firstRefused_of_holds rest fun rule member => holds rule (List.mem_cons_of_mem _ member)

/-- What a vocabulary keeps for some mentions is among its declarations. -/
theorem Vocabulary.declared_of_mentioned {vocabulary : Vocabulary} {mentions : List Mention}
    {declaration : Mention × List Mention}
    (member : declaration ∈ (vocabulary.mentioned mentions).declared) :
    declaration ∈ vocabulary.declared := by
  rw [Vocabulary.mentioned, Vocabulary.declared_only] at member
  exact (List.mem_filter.mp member).1

/-- What is in scope of a vocabulary is in scope of what it keeps for some mentions, where every
declaration of it is kept. -/
theorem Vocabulary.declares_mentioned {vocabulary : Vocabulary} {mentions : List Mention}
    {mention : Mention} (inScope : vocabulary.declaresMention mention = true)
    (kept : ∀ declaration ∈ vocabulary.declared, declaration.1 = mention →
      declaration ∈ (vocabulary.mentioned mentions).declared) :
    (vocabulary.mentioned mentions).declaresMention mention = true := by
  rcases listed_of_declares inScope with everywhere | ⟨declaration, member, rfl⟩
  · exact everywhere _
  · exact declares_of_listed (kept _ member rfl) inScope

/-- What is mentioned and in scope of a vocabulary is in scope of what it keeps. -/
theorem Vocabulary.all_mentioned {vocabulary : Vocabulary} {mentions : List Mention}
    (inScope : mentions.all vocabulary.declaresMention = true) :
    mentions.all (vocabulary.mentioned mentions).declaresMention = true :=
  List.all_eq_true.mpr fun _ named =>
    declares_mentioned (List.all_eq_true.mp inScope _ named) fun _ declares same =>
      mem_mentioned declares (same ▸ named)

/-- **What a checked vocabulary keeps for some mentions passes the check.** -/
theorem Vocabulary.mentioned_check {vocabulary : Vocabulary} (checked : vocabulary.check = .ok ())
    (mentions : List Mention) : (vocabulary.mentioned mentions).check = .ok () := by
  have held : vocabulary.holds (vocabulary.mentioned mentions) = true :=
    holds_mentioned (holds_self checked) mentions
  -- What a kept declaration mentions is in scope of what is kept.
  have closed : ∀ declaration ∈ (vocabulary.mentioned mentions).declared,
      declaration.2.all (vocabulary.mentioned mentions).declaresMention = true := by
    intro declaration member
    exact List.all_eq_true.mpr fun mention named => declares_mentioned
      (List.all_eq_true.mp (mentions_declared checked (declared_of_mentioned member)) _ named)
      fun other declares same => mentioned_closed member declares (same ▸ named)
  simp only [Vocabulary.declared, List.mem_append, List.mem_map, or_imp, forall_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at closed
  obtain ⟨⟨⟨-, functions⟩, operations⟩, kinds⟩ := closed
  have rules := holds_of_firstRefused _ checked
  refine firstRefused_of_holds _ ?_
  simp only [Vocabulary.formRules, Vocabulary.unitRules, Vocabulary.coreRules, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map, or_imp, forall_and, forall_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at rules ⊢
  obtain ⟨⟨t, f, o, k, f₁, f₂, o₁, o₂, o₃, k₁, k₂, k₃, k₄⟩, ⟨u₁, u₂⟩,
    ⟨⟨c₁, c₂⟩, c₃⟩, c₄⟩ := rules
  have among {α : Type} {items : List α} {chosen : α → Bool} {rule : α → Bool}
      (all : items.all rule = true) : (items.filter chosen).all rule = true :=
    List.all_eq_true.mpr fun item member =>
      List.all_eq_true.mp all item (List.mem_filter.mp member).1
  have formed {α : Type} {items : List α} {naturals : α → Nat}
      {families : α → List FamilySignature} {types : α → List Ty}
      (declared : ∀ item ∈ items, (Ty.mentionsAll (types item)).all
        (vocabulary.mentioned mentions).declaresMention = true)
      (all : (items.all fun item => (types item).all
        (vocabulary.forms (naturals item) (families item) 0)) = true) :
      (items.all fun item => (types item).all
        ((vocabulary.mentioned mentions).forms (naturals item) (families item) 0)) = true :=
    (Check.all_congr fun item member =>
      Vocabulary.formsAll_eq held (declared item member)).trans all
  refine ⟨⟨increasing_filter _ t, increasing_filter _ f, ?_, increasing_filter _ k,
    formed functions (among f₁), among f₂, formed operations (among o₁), among o₂, among o₃,
    formed (fun kind member => ?_) (among k₁), among k₂, among k₃, ?_⟩, ⟨among u₁, among u₂⟩,
    ⟨⟨fun item member => c₁ item (List.mem_filter.mp member).1,
      fun item member => c₂ item (List.mem_filter.mp member).1⟩,
      fun item member => c₃ item (List.mem_filter.mp member).1⟩,
      fun item member => c₄ item (List.mem_filter.mp member).1⟩
  · obtain ⟨listed, ordered⟩ := operations_of_rule o
    exact rule_of_operations (fun one member => listed one (List.mem_filter.mp member).1)
      (increasing_filter _ ordered)
  · have declared := kinds kind member
    rw [KindDecl.mentions, List.cons_append, List.all_cons, List.all_append, Bool.and_eq_true,
      Bool.and_eq_true] at declared
    exact declared.2.2
  · exact List.all_eq_true.mpr fun kind member =>
      (Vocabulary.reads_eq held (kinds kind member)).trans
        (List.all_eq_true.mp k₄ kind (List.mem_filter.mp member).1)

/-! ## What is kept is needed -/

section

variable {whole one other : Vocabulary}

/-- **No declaration that is kept can be left out**: a vocabulary of the same declarations that
passes its check, and in which everything that is mentioned is in scope, has every declaration
that is kept. -/
theorem Vocabulary.mentioned_needed (held : whole.holds one = true)
    (held' : whole.holds other = true) (checked : one.check = .ok ())
    (checked' : other.check = .ok ()) {mentions : List Mention}
    (inScope : mentions.all other.declaresMention = true) :
    ∀ kept ∈ (one.mentioned mentions).declared, kept ∈ (other.mentioned mentions).declared := by
  have listed {declaration : Mention × List Mention} (declares : declaration ∈ one.declared)
      (inScope : other.declaresMention declaration.1 = true) :
      ∃ found ∈ other.declared, found.1 = declaration.1 :=
    (listed_of_declares inScope).resolve_left fun everywhere =>
      nomatch (core_of_listed checked declares).symm.trans (everywhere .none)
  intro kept member
  obtain ⟨found, there, same⟩ : ∃ found ∈ (other.mentioned mentions).declared,
      found.1 = kept.1 := by
    refine Vocabulary.mentioned_least (chosen := fun mention =>
      ∃ found ∈ (other.mentioned mentions).declared, found.1 = mention) ?_ ?_ member
    · intro declaration declares named
      obtain ⟨found, there, same⟩ := listed declares (List.all_eq_true.mp inScope _ named)
      exact ⟨found, other.mem_mentioned there (same ▸ named), same⟩
    · rintro declaration declares ⟨found, there, same⟩ next declaresNext named
      cases declared_of_holds held' held (declared_of_mentioned there) declares same
      obtain ⟨after, declared, same⟩ := listed declaresNext
        (List.all_eq_true.mp (mentions_declared checked' (declared_of_mentioned there)) _ named)
      exact ⟨after, other.mentioned_closed there declared (same ▸ named), same⟩
  cases declared_of_holds held' held (declared_of_mentioned there) (declared_of_mentioned member)
    same
  exact there

end

/-- What a vocabulary keeps for some mentions is held by every vocabulary of the same declarations
that passes its check and in which everything that is mentioned is in scope. -/
theorem Vocabulary.mentioned_held {one other : Vocabulary} (held : one.holds other = true)
    (checked : one.check = .ok ()) (checked' : other.check = .ok ()) {mentions : List Mention}
    (inScope : mentions.all other.declaresMention = true) :
    other.holds (one.mentioned mentions) = true :=
  have self := holds_self checked
  holds_of_declared held (holds_mentioned self mentions) checked' fun _ member =>
    declared_of_mentioned (mentioned_needed self held checked checked' inScope _ member)

/-- A vocabulary without its declaration at a mention. -/
def Vocabulary.without (vocabulary : Vocabulary) (mention : Mention) : Vocabulary where
  types := vocabulary.types.filter fun one => .type one.key ≠ mention
  functions := vocabulary.functions.filter fun one => .function one.key ≠ mention
  operations := vocabulary.operations.filter fun one => .operation one.key ≠ mention
  kinds := vocabulary.kinds.filter fun one => .kind one.key ≠ mention

/-- The declarations of a vocabulary without one are the others. -/
theorem Vocabulary.declared_without (vocabulary : Vocabulary) (mention : Mention) :
    (vocabulary.without mention).declared = vocabulary.declared.filter (·.1 ≠ mention) := by
  simp [Vocabulary.declared, Vocabulary.without, List.filter_append, List.filter_map,
    Function.comp_def]

/-- What holds a vocabulary holds it without one of its declarations. -/
theorem Vocabulary.holds_without {whole part : Vocabulary} (held : whole.holds part = true)
    (mention : Mention) : whole.holds (part.without mention) = true := by
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true] at held ⊢
  obtain ⟨⟨⟨types, functions⟩, operations⟩, kinds⟩ := held
  exact ⟨⟨⟨fun one member => types one (List.mem_filter.mp member).1,
    fun one member => functions one (List.mem_filter.mp member).1⟩,
    fun one member => operations one (List.mem_filter.mp member).1⟩,
    fun one member => kinds one (List.mem_filter.mp member).1⟩

/-- **Without any one declaration that is kept** the rest does not pass the check, or something that
is mentioned is not in scope of it. -/
theorem Vocabulary.mentioned_erased {vocabulary : Vocabulary} (checked : vocabulary.check = .ok ())
    {mentions : List Mention} {kept : Mention × List Mention}
    (member : kept ∈ (vocabulary.mentioned mentions).declared)
    (passes : ((vocabulary.mentioned mentions).without kept.1).check = .ok ())
    (inScope : mentions.all
      ((vocabulary.mentioned mentions).without kept.1).declaresMention = true) : False := by
  have self := holds_self checked
  have there := declared_of_mentioned (mentioned_needed self
    (holds_without (holds_mentioned self mentions) kept.1) checked passes inScope kept member)
  rw [Vocabulary.declared_without] at there
  exact absurd rfl (of_decide_eq_true (List.mem_filter.mp there).2)

/-! ## What is kept is one -/

/-- **What is mentioned chooses one vocabulary**: two vocabularies that pass their check, in which
everything that is mentioned is in scope, keep the same for it, where one vocabulary holds both. -/
theorem Vocabulary.mentioned_eq {whole one other : Vocabulary} (held : whole.holds one = true)
    (held' : whole.holds other = true) (checked : one.check = .ok ())
    (checked' : other.check = .ok ()) {mentions : List Mention}
    (inScope : mentions.all one.declaresMention = true)
    (inScope' : mentions.all other.declaresMention = true) :
    one.mentioned mentions = other.mentioned mentions :=
  eq_of_declared (holds_mentioned held _) (holds_mentioned held' _) (mentioned_check checked _)
    (mentioned_check checked' _) (mentioned_needed held held' checked checked' inScope')
    (mentioned_needed held' held checked' checked inScope)

/-! ## Items -/

/-- The vocabulary of a checked definition passes its own check. -/
theorem Def.vocabulary_checked {definition : Def} {statement : Bool}
    (checked : definition.check statement = .ok ()) : definition.vocabulary.check = .ok () :=
  let ⟨_, well, _⟩ := Check.of_bind checked
  well

/-- The vocabulary of a checked package passes its own check. -/
theorem Package.vocabulary_checked {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ()) : package.vocabulary.check = .ok () :=
  let ⟨_, well, _⟩ := Check.of_bind checked
  well

/-- **A checked definition passes the check with its least vocabulary.** -/
theorem Def.least_check {definition : Def} {statement : Bool}
    (checked : definition.check statement = .ok ()) :
    definition.least.check statement = .ok () :=
  (Def.check_iff checked (Vocabulary.holds_mentioned
    (Vocabulary.holds_self (Def.vocabulary_checked checked)) _)).mpr
      ⟨Vocabulary.mentioned_check (Def.vocabulary_checked checked) _,
        Vocabulary.all_mentioned (Def.mentions_declared checked)⟩

/-- **A checked package passes the check with its least vocabulary.** -/
theorem Package.least_check {package : Package} {statement : Bool}
    (checked : package.check statement = .ok ()) : package.least.check statement = .ok () :=
  (Package.check_iff checked (Vocabulary.holds_mentioned
    (Vocabulary.holds_self (Package.vocabulary_checked checked)) _)).mpr
      ⟨Vocabulary.mentioned_check (Package.vocabulary_checked checked) _,
        Vocabulary.all_mentioned (Package.mentions_declared checked)⟩

section

variable {other : Vocabulary} {statement reading : Bool}

/-- **The least vocabulary of a definition is least**: every vocabulary of the same declarations
with which the definition passes the check holds it. -/
theorem Def.least_held {definition : Def} (checked : definition.check statement = .ok ())
    (held : definition.vocabulary.holds other = true)
    (passes : ({ definition with vocabulary := other } : Def).check reading = .ok ()) :
    other.holds definition.least.vocabulary = true :=
  Vocabulary.mentioned_held held (Def.vocabulary_checked checked) (Def.vocabulary_checked passes)
    (Def.mentions_declared passes)

/-- **The least vocabulary of a package is least.** -/
theorem Package.least_held {package : Package} (checked : package.check statement = .ok ())
    (held : package.vocabulary.holds other = true)
    (passes : ({ package with vocabulary := other } : Package).check reading = .ok ()) :
    other.holds package.least.vocabulary = true :=
  Vocabulary.mentioned_held held (Package.vocabulary_checked checked)
    (Package.vocabulary_checked passes) (Package.mentions_declared passes)

/-- **Without any one declaration of its least vocabulary a definition is refused.** -/
theorem Def.least_erased {definition : Def} (checked : definition.check statement = .ok ())
    {kept : Mention × List Mention} (member : kept ∈ definition.least.vocabulary.declared) :
    ({ definition with vocabulary := definition.least.vocabulary.without kept.1 } : Def).check
      reading ≠ .ok () := fun passes =>
  Vocabulary.mentioned_erased (Def.vocabulary_checked checked) member
    (Def.vocabulary_checked passes) (Def.mentions_declared passes)

/-- **Without any one declaration of its least vocabulary a package is refused.** -/
theorem Package.least_erased {package : Package} (checked : package.check statement = .ok ())
    {kept : Mention × List Mention} (member : kept ∈ package.least.vocabulary.declared) :
    ({ package with vocabulary := package.least.vocabulary.without kept.1 } : Package).check
      reading ≠ .ok () := fun passes =>
  Vocabulary.mentioned_erased (Package.vocabulary_checked checked) member
    (Package.vocabulary_checked passes) (Package.mentions_declared passes)

end

section

variable {whole : Vocabulary} {statement reading : Bool}

/-- **One definition has one least vocabulary**: two definitions that differ in their vocabularies
alone have one, where both pass the check and one vocabulary holds both. -/
theorem Def.least_eq {one other : Def}
    (same : ({ one with vocabulary := .none } : Def) = { other with vocabulary := .none })
    (held : whole.holds one.vocabulary = true) (held' : whole.holds other.vocabulary = true)
    (checked : one.check statement = .ok ()) (checked' : other.check reading = .ok ()) :
    one.least = other.least := by
  have mentions : one.mentions = other.mentions := (congrArg Def.mentions same :)
  have kept := Vocabulary.mentioned_eq held held' (Def.vocabulary_checked checked)
    (Def.vocabulary_checked checked') (Def.mentions_declared checked)
    (mentions ▸ Def.mentions_declared checked')
  rw [Def.least, Def.least, kept, mentions]
  exact congrArg (fun item : Def =>
    { item with vocabulary := other.vocabulary.mentioned other.mentions }) same

/-- **One package has one least vocabulary.** -/
theorem Package.least_eq {one other : Package}
    (same : ({ one with vocabulary := .none } : Package) = { other with vocabulary := .none })
    (held : whole.holds one.vocabulary = true) (held' : whole.holds other.vocabulary = true)
    (checked : one.check statement = .ok ()) (checked' : other.check reading = .ok ()) :
    one.least = other.least := by
  have mentions : one.mentions = other.mentions := (congrArg Package.mentions same :)
  have kept := Vocabulary.mentioned_eq held held' (Package.vocabulary_checked checked)
    (Package.vocabulary_checked checked') (Package.mentions_declared checked)
    (mentions ▸ Package.mentions_declared checked')
  rw [Package.least, Package.least, kept, mentions]
  exact congrArg (fun item : Package =>
    { item with vocabulary := other.vocabulary.mentioned other.mentions }) same

end

/-! ## Code in hand -/

/-- A check passed exactly where it gave no refusal. -/
theorem Check.passed_iff {result : Except CheckError Unit} :
    passed result = true ↔ result = .ok () := by
  cases result with
  | ok => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | error => exact ⟨fun none => (nomatch none), fun none => (nomatch none)⟩

section

variable {whole : Vocabulary} {statement reading : Bool}

/-- Two lists of fillers that are one with `bare` are one with `least`, where this is so of each
filler of the first and every checked one. -/
private theorem fillers_least_eq {Code : Type} {bare least : Code → Code} {checked : Code → Prop} :
    (one other : List (Code × List Size)) →
      (∀ slot ∈ one, ∀ code, bare slot.1 = bare code → checked code → least slot.1 = least code) →
      (one.map fun slot => (bare slot.1, slot.2)) = (other.map fun slot => (bare slot.1, slot.2)) →
      (∀ slot ∈ other, checked slot.1) →
        (one.map fun slot => (least slot.1, slot.2)) = other.map fun slot => (least slot.1, slot.2)
  | [], [], _, _, _ => rfl
  | _ :: rest, _ :: others, each, same, checks => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same ⊢
    have ⟨here, there⟩ := List.forall_mem_cons.mp each
    have ⟨first, later⟩ := List.forall_mem_cons.mp checks
    exact ⟨⟨here _ same.1.1 first, same.1.2⟩, fillers_least_eq rest others there same.2 later⟩

private theorem inHand_least_eq :
    (∀ one : Resolved, one.checked whole statement = true → ∀ other : Resolved,
      one.bare = other.bare → other.checked whole reading = true → one.least = other.least) ∧
    ∀ one : ResolvedPackage, one.checked whole statement = true → ∀ other : ResolvedPackage,
      one.mapVocabulary (fun _ => .none) (fun _ => .none) =
        other.mapVocabulary (fun _ => .none) (fun _ => .none) →
      other.checked whole reading = true →
        one.mapVocabulary (·.least.vocabulary) (·.least.vocabulary) =
          other.mapVocabulary (·.least.vocabulary) (·.least.vocabulary) := by
  refine inHand_checked_induct ?_ ?_
  all_goals
    rintro code naturals families interfaces slots packages held passes - - - slotwise packagewise
      ⟨code', naturals', families', interfaces', slots', packages'⟩ same checks
    simp only [Resolved.bare, Resolved.mapVocabulary, ResolvedPackage.mapVocabulary,
      mapVocabularyAll_eq_map, mapVocabularyPackages_eq_map, Resolved.mk.injEq,
      ResolvedPackage.mk.injEq] at same
    obtain ⟨item, rfl, rfl, rfl, fillers, providers⟩ := same
    simp only [Resolved.checked, ResolvedPackage.checked, Bool.and_eq_true, checkedAll_iff,
      checkedPackages_iff] at checks
    obtain ⟨⟨⟨⟨held', passes'⟩, _⟩, filled⟩, packed⟩ := checks
    simp only [Resolved.least, Resolved.mapVocabulary, ResolvedPackage.mapVocabulary,
      mapVocabularyAll_eq_map, mapVocabularyPackages_eq_map, Resolved.mk.injEq,
      ResolvedPackage.mk.injEq]
    refine ⟨?_, trivial, trivial, trivial, fillers_least_eq _ _ slotwise fillers filled,
      fillers_least_eq _ _ packagewise providers packed⟩
  · exact Def.least_eq item held held' (Check.passed_iff.mp passes) (Check.passed_iff.mp passes')
  · exact Package.least_eq item held held' (Check.passed_iff.mp passes)
      (Check.passed_iff.mp passes')

/-- **Two pieces of checked code that differ in the vocabularies of their headers alone are one with
their least vocabularies**, where they are checked in one vocabulary. -/
theorem Resolved.least_eq (one other : Resolved) (same : one.bare = other.bare)
    (checked : one.checked whole statement = true) (checks : other.checked whole reading = true) :
    one.least = other.least :=
  inHand_least_eq.1 one checked other same checks

end

section

variable {ofDef : Def → Vocabulary} {ofPackage : Package → Vocabulary}

theorem ResolvedPackage.signature_mapVocabulary (code : ResolvedPackage) :
    (code.mapVocabulary ofDef ofPackage).signature = code.signature := by
  cases code
  rfl

private theorem inHand_servesApart_mapVocabulary {kinds : List Key} :
    (∀ code : Resolved,
      (code.mapVocabulary ofDef ofPackage).servesApart kinds = code.servesApart kinds) ∧
    ∀ code : ResolvedPackage,
      (code.mapVocabulary ofDef ofPackage).servesApart kinds = code.servesApart kinds := by
  refine inHand_induct ?_ ?_
  all_goals
    intro _ _ _ _ _ _ slotwise packagewise
    rw [Bool.eq_iff_iff]
    simp +contextual only [Resolved.mapVocabulary, ResolvedPackage.mapVocabulary,
      Resolved.servesApart, ResolvedPackage.servesApart, Bool.and_eq_true, fillersServeApart_iff,
      packagesServeApart_iff, mapVocabularyAll_eq_map, mapVocabularyPackages_eq_map,
      List.forall_mem_map, slotwise, packagewise]
  rfl

theorem fillersServeApart_mapVocabularyAll {kinds : List Key}
    (slots : List (Resolved × List Size)) :
    fillersServeApart kinds (mapVocabularyAll ofDef ofPackage slots) =
      fillersServeApart kinds slots := by
  rw [Bool.eq_iff_iff, fillersServeApart_iff, fillersServeApart_iff, mapVocabularyAll_eq_map]
  simp only [List.forall_mem_map, inHand_servesApart_mapVocabulary.1]

theorem packagesServeApart_mapVocabularyPackages {kinds : List Key}
    (packages : List (ResolvedPackage × List Size)) :
    packagesServeApart kinds (mapVocabularyPackages ofDef ofPackage packages) =
      packagesServeApart kinds packages := by
  rw [Bool.eq_iff_iff, packagesServeApart_iff, packagesServeApart_iff, mapVocabularyPackages_eq_map]
  simp only [List.forall_mem_map, inHand_servesApart_mapVocabulary.2]

/-- Whether an instance fits is read off the signatures of the fillers and the operations that they
serve, and so of code with other vocabularies in the headers. -/
theorem Header.fits_mapVocabulary {vocabulary : Vocabulary} {header : Header} {naturals : Nat}
    {families : List Ty} {interfaces : List (List OperationKey)}
    {slots : List (Resolved × List Size)} {packages : List (ResolvedPackage × List Size)} :
    header.fits vocabulary naturals families interfaces (mapVocabularyAll ofDef ofPackage slots)
        (mapVocabularyPackages ofDef ofPackage packages) =
      header.fits vocabulary naturals families interfaces slots packages := by
  have reach : (mapVocabularyPackages ofDef ofPackage packages).all
      (·.1.reachServesApart header.heldKinds) =
        packages.all (·.1.reachServesApart header.heldKinds) := by
    rw [mapVocabularyPackages_eq_map, List.all_map]
    refine Check.all_congr fun ⟨code, _⟩ _ => ?_
    cases code
    show (fillersServeApart _ (mapVocabularyAll _ _ _) &&
      packagesServeApart _ (mapVocabularyPackages _ _ _)) = _
    rw [fillersServeApart_mapVocabularyAll, packagesServeApart_mapVocabularyPackages]
    rfl
  unfold Header.fits Header.fillersApart
  rw [fillersServeApart_mapVocabularyAll, reach, mapVocabularyAll_eq_map,
    mapVocabularyPackages_eq_map, List.length_map, List.length_map, List.zip_map_right,
    List.zip_map_right, List.all_map, List.all_map]
  simp only [Function.comp_def, Prod.map, id, Resolved.signature_mapVocabulary,
    ResolvedPackage.signature_mapVocabulary]

end

section

variable {whole : Vocabulary} {statement : Bool}

private theorem inHand_least_checked :
    (∀ code : Resolved, code.checked whole statement = true →
      code.least.checked whole statement = true) ∧
    ∀ code : ResolvedPackage, code.checked whole statement = true →
      (code.mapVocabulary (·.least.vocabulary) (·.least.vocabulary)).checked whole statement =
        true := by
  refine inHand_checked_induct ?_ ?_
  all_goals
    intro code _ _ _ _ _ held passes fits _ _ slotwise packagewise
    simp only [Resolved.least, Resolved.mapVocabulary, ResolvedPackage.mapVocabulary,
      Resolved.checked, ResolvedPackage.checked, Bool.and_eq_true]
    refine ⟨⟨⟨⟨Vocabulary.holds_mentioned held _, Check.passed_iff.mpr ?_⟩,
      Header.fits_mapVocabulary.trans fits⟩, checkedAll_iff.mpr ?_⟩, checkedPackages_iff.mpr ?_⟩
  · exact Def.least_check (Check.passed_iff.mp passes)
  · rw [mapVocabularyAll_eq_map]; exact List.forall_mem_map.mpr slotwise
  · rw [mapVocabularyPackages_eq_map]; exact List.forall_mem_map.mpr packagewise
  · exact Package.least_check (Check.passed_iff.mp passes)
  · rw [mapVocabularyAll_eq_map]; exact List.forall_mem_map.mpr slotwise
  · rw [mapVocabularyPackages_eq_map]; exact List.forall_mem_map.mpr packagewise

/-- **Checked code in hand passes the check with the least vocabularies**, in the same
vocabulary. -/
theorem Resolved.least_checked (code : Resolved) (checked : code.checked whole statement = true) :
    code.least.checked whole statement = true :=
  inHand_least_checked.1 code checked

end

end

end Quod.Datum
