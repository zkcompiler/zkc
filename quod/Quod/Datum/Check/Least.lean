module

public import Quod.Datum.Check.Header
public import Quod.Datum.Check.Held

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

mutual

/-- **Two pieces of checked code that differ in the vocabularies of their headers alone are one with
their least vocabularies**, where they are checked in one vocabulary. -/
theorem Resolved.least_eq : (one other : Resolved) → one.bare = other.bare →
    one.checked whole statement = true → other.checked whole reading = true →
      one.least = other.least
  | .mk code naturals families interfaces slots packages,
    .mk code' naturals' families' interfaces' slots' packages', same, checked, checks => by
    rw [Resolved.bare_mk, Resolved.bare_mk] at same
    simp only [Resolved.mk.injEq] at same
    obtain ⟨item, rfl, rfl, rfl, fillers, providers⟩ := same
    simp only [Resolved.checked, Bool.and_eq_true, Check.passed_iff] at checked checks
    obtain ⟨⟨⟨⟨held, passes⟩, _⟩, slotsChecked⟩, packagesChecked⟩ := checked
    obtain ⟨⟨⟨⟨held', passes'⟩, _⟩, slotsChecked'⟩, packagesChecked'⟩ := checks
    have least := Def.least_eq item held held' passes passes'
    show Resolved.mk code.least _ _ _ _ _ = .mk code'.least _ _ _ _ _
    rw [least, leastAll_eq slots slots' fillers slotsChecked slotsChecked',
      leastPackages_eq packages packages' providers packagesChecked packagesChecked']
termination_by structural one => one

theorem ResolvedPackage.least_eq : (one other : ResolvedPackage) →
    one.mapVocabulary (fun _ => .none) (fun _ => .none) =
      other.mapVocabulary (fun _ => .none) (fun _ => .none) →
    one.checked whole statement = true → other.checked whole reading = true →
      one.mapVocabulary (·.least.vocabulary) (·.least.vocabulary) =
        other.mapVocabulary (·.least.vocabulary) (·.least.vocabulary)
  | .mk code naturals families interfaces slots packages,
    .mk code' naturals' families' interfaces' slots' packages', same, checked, checks => by
    rw [ResolvedPackage.mapVocabulary, ResolvedPackage.mapVocabulary] at same
    simp only [ResolvedPackage.mk.injEq] at same
    obtain ⟨item, rfl, rfl, rfl, fillers, providers⟩ := same
    simp only [ResolvedPackage.checked, Bool.and_eq_true, Check.passed_iff] at checked checks
    obtain ⟨⟨⟨⟨held, passes⟩, _⟩, slotsChecked⟩, packagesChecked⟩ := checked
    obtain ⟨⟨⟨⟨held', passes'⟩, _⟩, slotsChecked'⟩, packagesChecked'⟩ := checks
    have least := Package.least_eq item held held' passes passes'
    show ResolvedPackage.mk code.least _ _ _ _ _ = .mk code'.least _ _ _ _ _
    rw [least, leastAll_eq slots slots' fillers slotsChecked slotsChecked',
      leastPackages_eq packages packages' providers packagesChecked packagesChecked']
termination_by structural one => one

theorem leastAll_eq : (one other : List (Resolved × List Size)) →
    bareAll one = bareAll other → checkedAll whole statement one = true →
      checkedAll whole reading other = true →
        mapVocabularyAll (·.least.vocabulary) (·.least.vocabulary) one =
          mapVocabularyAll (·.least.vocabulary) (·.least.vocabulary) other
  | [], [], _, _, _ => rfl
  | [], _ :: _, same, _, _ | _ :: _, [], same, _, _ => nomatch same
  | (filler, leading) :: rest, (filler', leading') :: rest', same, checked, checks => by
    have first := (List.cons.inj same).1
    rw [checkedAll, Bool.and_eq_true] at checked checks
    show (filler.least, leading) :: _ = (filler'.least, leading') :: _
    rw [filler.least_eq filler' (Prod.mk.inj first).1 checked.1 checks.1, (Prod.mk.inj first).2,
      leastAll_eq rest rest' (List.cons.inj same).2 checked.2 checks.2]
termination_by structural one => one

theorem leastPackages_eq : (one other : List (ResolvedPackage × List Size)) →
    barePackages one = barePackages other → checkedPackages whole statement one = true →
      checkedPackages whole reading other = true →
        mapVocabularyPackages (·.least.vocabulary) (·.least.vocabulary) one =
          mapVocabularyPackages (·.least.vocabulary) (·.least.vocabulary) other
  | [], [], _, _, _ => rfl
  | [], _ :: _, same, _, _ | _ :: _, [], same, _, _ => nomatch same
  | (filler, leading) :: rest, (filler', leading') :: rest', same, checked, checks => by
    have first := (List.cons.inj same).1
    rw [checkedPackages, Bool.and_eq_true] at checked checks
    show (ResolvedPackage.mapVocabulary _ _ filler, leading) :: _ =
      (ResolvedPackage.mapVocabulary _ _ filler', leading') :: _
    rw [filler.least_eq filler' (Prod.mk.inj first).1 checked.1 checks.1, (Prod.mk.inj first).2,
      leastPackages_eq rest rest' (List.cons.inj same).2 checked.2 checks.2]
termination_by structural one => one

end

end

section

variable {ofDef : Def → Vocabulary} {ofPackage : Package → Vocabulary}

theorem mapVocabularyAll_eq_map : (slots : List (Resolved × List Size)) →
    mapVocabularyAll ofDef ofPackage slots =
      slots.map fun entry => (entry.1.mapVocabulary ofDef ofPackage, entry.2)
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (mapVocabularyAll_eq_map rest)

theorem mapVocabularyPackages_eq_map : (packages : List (ResolvedPackage × List Size)) →
    mapVocabularyPackages ofDef ofPackage packages =
      packages.map fun entry => (entry.1.mapVocabulary ofDef ofPackage, entry.2)
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (mapVocabularyPackages_eq_map rest)

theorem ResolvedPackage.signature_mapVocabulary (code : ResolvedPackage) :
    (code.mapVocabulary ofDef ofPackage).signature = code.signature := by
  cases code
  rfl

section

variable {kinds : List Key}

mutual

theorem Resolved.servesApart_mapVocabulary : (code : Resolved) →
    (code.mapVocabulary ofDef ofPackage).servesApart kinds = code.servesApart kinds
  | .mk _ _ _ _ slots packages => by
    rw [Resolved.mapVocabulary, Resolved.servesApart, Resolved.servesApart,
      fillersServeApart_mapVocabularyAll slots, packagesServeApart_mapVocabularyPackages packages]
termination_by structural code => code

theorem ResolvedPackage.servesApart_mapVocabulary : (code : ResolvedPackage) →
    (code.mapVocabulary ofDef ofPackage).servesApart kinds = code.servesApart kinds
  | .mk _ _ _ _ slots packages => by
    rw [ResolvedPackage.mapVocabulary, ResolvedPackage.servesApart, ResolvedPackage.servesApart,
      fillersServeApart_mapVocabularyAll slots, packagesServeApart_mapVocabularyPackages packages]
    rfl
termination_by structural code => code

theorem fillersServeApart_mapVocabularyAll : (slots : List (Resolved × List Size)) →
    fillersServeApart kinds (mapVocabularyAll ofDef ofPackage slots) = fillersServeApart kinds slots
  | [] => rfl
  | (filler, _) :: rest => by
    rw [mapVocabularyAll, fillersServeApart, fillersServeApart, filler.servesApart_mapVocabulary,
      fillersServeApart_mapVocabularyAll rest]
termination_by structural slots => slots

theorem packagesServeApart_mapVocabularyPackages :
    (packages : List (ResolvedPackage × List Size)) →
      packagesServeApart kinds (mapVocabularyPackages ofDef ofPackage packages) =
        packagesServeApart kinds packages
  | [] => rfl
  | (filler, _) :: rest => by
    rw [mapVocabularyPackages, packagesServeApart, packagesServeApart,
      filler.servesApart_mapVocabulary, packagesServeApart_mapVocabularyPackages rest]
termination_by structural packages => packages

end

end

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

mutual

/-- **Checked code in hand passes the check with the least vocabularies**, in the same
vocabulary. -/
theorem Resolved.least_checked : (code : Resolved) → code.checked whole statement = true →
    code.least.checked whole statement = true
  | .mk code naturals families interfaces slots packages, checked => by
    simp only [Resolved.checked, Bool.and_eq_true, Check.passed_iff] at checked
    obtain ⟨⟨⟨⟨held, passes⟩, fits⟩, fillers⟩, providers⟩ := checked
    show Resolved.checked whole statement (.mk code.least _ _ _ _ _) = true
    simp only [Resolved.checked, Bool.and_eq_true, Check.passed_iff]
    exact ⟨⟨⟨⟨Vocabulary.holds_mentioned held _, Def.least_check passes⟩,
      Header.fits_mapVocabulary.trans fits⟩, leastAll_checked slots fillers⟩,
      leastPackages_checked packages providers⟩
termination_by structural code => code

theorem ResolvedPackage.least_checked : (code : ResolvedPackage) →
    code.checked whole statement = true →
      (code.mapVocabulary (·.least.vocabulary) (·.least.vocabulary)).checked whole statement = true
  | .mk code naturals families interfaces slots packages, checked => by
    simp only [ResolvedPackage.checked, Bool.and_eq_true, Check.passed_iff] at checked
    obtain ⟨⟨⟨⟨held, passes⟩, fits⟩, fillers⟩, providers⟩ := checked
    show ResolvedPackage.checked whole statement (.mk code.least _ _ _ _ _) = true
    simp only [ResolvedPackage.checked, Bool.and_eq_true, Check.passed_iff]
    exact ⟨⟨⟨⟨Vocabulary.holds_mentioned held _, Package.least_check passes⟩,
      Header.fits_mapVocabulary.trans fits⟩, leastAll_checked slots fillers⟩,
      leastPackages_checked packages providers⟩
termination_by structural code => code

theorem leastAll_checked : (slots : List (Resolved × List Size)) →
    checkedAll whole statement slots = true →
      checkedAll whole statement
        (mapVocabularyAll (·.least.vocabulary) (·.least.vocabulary) slots) = true
  | [], _ => rfl
  | (filler, _) :: rest, checked => by
    rw [checkedAll, Bool.and_eq_true] at checked
    rw [mapVocabularyAll, checkedAll, Bool.and_eq_true]
    exact ⟨filler.least_checked checked.1, leastAll_checked rest checked.2⟩
termination_by structural slots => slots

theorem leastPackages_checked : (packages : List (ResolvedPackage × List Size)) →
    checkedPackages whole statement packages = true →
      checkedPackages whole statement
        (mapVocabularyPackages (·.least.vocabulary) (·.least.vocabulary) packages) = true
  | [], _ => rfl
  | (filler, _) :: rest, checked => by
    rw [checkedPackages, Bool.and_eq_true] at checked
    rw [mapVocabularyPackages, checkedPackages, Bool.and_eq_true]
    exact ⟨filler.least_checked checked.1, leastPackages_checked rest checked.2⟩
termination_by structural packages => packages

end

end

end

end Quod.Datum
