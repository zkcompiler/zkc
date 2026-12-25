module

public import Quod.Datum.Resolved

/-!
# The least vocabulary of an item

A definition and a package hold the declarations of what they mention, and may hold more: the
check of code asks that what is mentioned is declared, and of a declaration that nothing mentions
that it is well formed in the vocabulary. So one body can stand under many headers, and each header
gives other bytes.

The least vocabulary is the rule that chooses one of them. It is computed: the declarations of
the item's vocabulary that the item mentions (`Def.mentions`, `Package.mentions`), and those that
these mention in turn (`Vocabulary.mentioned`). An operation and a function mention what the types
of their signatures name, and a kind that, the function that reads it and what the static arguments
of the read name. The result is closed under this and is the least part of the vocabulary that is
(`Vocabulary.mentioned_closed`, `Vocabulary.mentioned_least`). A key that the core declares is in no
vocabulary of an item and stays outside.

An item mentions what its header, its signature and its code write by key: a type or a kind in a
written type, a function, an operation or a kind in an expression or a statement, and the
operations and kinds that an interface or the signature of a package lists. What an instance
supplies is not the item's: a type that fills a family is judged in the vocabulary of the use.

An item with its least vocabulary is `Def.least` and `Package.least`, and code in hand with the
least vocabulary at every definition and package of the tree is `Resolved.least`. No check asks
that a vocabulary is the least one. An item that passes the check passes it with its least
vocabulary and is refused without any one declaration of that, and two headers of one body that
the check passes and that one vocabulary holds have one least vocabulary
(`Quod.Datum.Check.Least`). No meaning reads more of a vocabulary than that it is held: the meaning
of code in hand is the same with other vocabularies in its headers that are held
(`Demonstrandum.meaning_mapVocabulary`).
-/

namespace Quod.Datum

@[expose] public section

/-! ## What data mentions -/

/-- A mention of a declaration, by the list of a vocabulary that declares it and its key. -/
inductive Mention where
  | type (key : Key)
  | function (key : Key)
  | operation (key : OperationKey)
  | kind (key : Key)
  deriving DecidableEq

mutual

/-- What a written type mentions: primitive types, and the kinds of handles. -/
def Ty.mentions : Ty → List Mention
  | .bool | .nat | .bytes | .bounded _ | .parameter _ _ => []
  | .primitive key => [.type key]
  | .sequence item _ => item.mentions
  | .tuple items | .variant items => Ty.mentionsAll items
  | .handle kind _ types => .kind kind :: Ty.mentionsAll types
termination_by structural type => type

/-- What the types of a list mention. -/
def Ty.mentionsAll : List Ty → List Mention
  | [] => []
  | type :: rest => type.mentions ++ Ty.mentionsAll rest
termination_by structural types => types

end

/-- What static arguments mention, in their types. -/
def StaticArgs.mentions (statics : StaticArgs) : List Mention := Ty.mentionsAll statics.families

/-- What an operation is a mention of: itself, or its kind. -/
def OperationKey.mention : OperationKey → Mention
  | .declared key => .operation (.declared key)
  | .ofKind kind _ => .kind kind

/-- What an interface mentions: the operations that it lists. -/
def Interface.mentions (interface : Interface) : List Mention :=
  interface.keys.map OperationKey.mention

/-- What the signature of a definition mentions. -/
def Signature.mentions (signature : Signature) : List Mention :=
  Ty.mentionsAll (signature.result :: signature.parameters) ++ signature.interface.mentions

/-- What the signature of a package mentions. -/
def PackageSignature.mentions (signature : PackageSignature) : List Mention :=
  Ty.mentionsAll (signature.state :: signature.parameters) ++
    signature.provides.map OperationKey.mention ++ signature.uses.mentions ++
    signature.holds.map .kind

/-- What an expression mentions. -/
def Expression.mentions : Expression → List Mention
  | .function key statics _ => .function key :: statics.mentions
  | .namedHandle kind statics _ => .kind kind :: statics.mentions
  | .natural _ | .boolean _ | .bytes _ | .tuple _ | .project _ _ | .inject _ _ | .sequence _
  | .handleName _ => []

mutual

/-- What a statement mentions, in the code inside it too. -/
def Statement.mentions : Statement → List Mention
  | .compute type value => type.mentions ++ value.mentions
  | .call type _ _ _ => type.mentions
  | .op type key statics _ => key.mention :: type.mentions ++ statics.mentions
  | .exit _ => []
  | .branch type _ _ arms => type.mentions ++ Body.mentionsAll arms
  | .loop type _ state _ _ item body => Ty.mentionsAll [type, state, item] ++ body.mentions
  | .search type _ state _ _ result body => Ty.mentionsAll [type, state, result] ++ body.mentions
  | .run type body _ _ _ _ => type.mentions ++ body.mentions
termination_by structural statement => statement

/-- What a body mentions. -/
def Body.mentions : Body → List Mention
  | .mk statements _ => Statement.mentionsAll statements
termination_by structural body => body

/-- What statements mention. -/
def Statement.mentionsAll : List Statement → List Mention
  | [] => []
  | statement :: rest => statement.mentions ++ Statement.mentionsAll rest
termination_by structural statements => statements

/-- What bodies mention. -/
def Body.mentionsAll : List Body → List Mention
  | [] => []
  | body :: rest => body.mentions ++ Body.mentionsAll rest
termination_by structural bodies => bodies

end

/-- What the slots and the packages of a header mention. -/
def Header.mentions (header : Header) : List Mention :=
  header.slots.flatMap Signature.mentions ++ header.packages.flatMap PackageSignature.mentions

/-- What a definition mentions. -/
def Def.mentions (definition : Def) : List Mention :=
  definition.toHeader.mentions ++ definition.signature.mentions ++ definition.body.mentions

/-- What a package mentions. -/
def Package.mentions (package : Package) : List Mention :=
  package.toHeader.mentions ++ package.signature.mentions ++
    Body.mentionsAll (package.operations.map (·.2)) ++ Ty.mentionsAll (package.holds.map (·.2))

/-! ## The declarations that are mentioned -/

/-- What a declaration of a function mentions. -/
def FunctionDecl.mentions (declaration : FunctionDecl) : List Mention :=
  Ty.mentionsAll (declaration.result :: declaration.parameters)

/-- What a declaration of an operation mentions. -/
def OperationDecl.mentions (declaration : OperationDecl) : List Mention :=
  Ty.mentionsAll (declaration.reply :: declaration.parameters)

/-- What a kind of oracle message mentions: the function that reads it, and its types. -/
def KindDecl.mentions (kind : KindDecl) : List Mention :=
  .function kind.read :: kind.readArgs.mentions ++
    Ty.mentionsAll [kind.payload, kind.index, kind.answer]

/-- The declarations of a vocabulary, each as its mention and with what it mentions. A primitive
type mentions nothing. -/
def Vocabulary.declared (vocabulary : Vocabulary) : List (Mention × List Mention) :=
  vocabulary.types.map (fun one => (.type one.key, [])) ++
    vocabulary.functions.map (fun one => (.function one.key, one.mentions)) ++
    vocabulary.operations.map (fun one => (.operation one.key, one.mentions)) ++
    vocabulary.kinds.map fun one => (.kind one.key, one.mentions)

/-- The declarations that are mentioned, those that these mention, and so on: a round takes the
ones that are mentioned out of the list, and the next goes on with what they mention. A round that
takes none is followed by none that does, so there are as many rounds as declarations at most. -/
def reachedIn : Nat → List (Mention × List Mention) → List Mention → List Mention
  | 0, _, _ => []
  | rounds + 1, declared, mentions =>
    let taken := declared.filter (mentions.contains ·.1)
    taken.map (·.1) ++
      reachedIn rounds (declared.filter (!mentions.contains ·.1)) (taken.flatMap (·.2))

/-- The declarations of a vocabulary at some mentions. -/
def Vocabulary.only (vocabulary : Vocabulary) (mentions : List Mention) : Vocabulary where
  types := vocabulary.types.filter fun one => mentions.contains (.type one.key)
  functions := vocabulary.functions.filter fun one => mentions.contains (.function one.key)
  operations := vocabulary.operations.filter fun one => mentions.contains (.operation one.key)
  kinds := vocabulary.kinds.filter fun one => mentions.contains (.kind one.key)

/-- **The declarations of a vocabulary that are mentioned, and those that these mention in
turn.** It is the least part of the vocabulary that holds what is mentioned
(`Vocabulary.mem_mentioned`) and what its own declarations mention (`Vocabulary.mentioned_closed`):
any such part holds it (`Vocabulary.mentioned_least`). -/
def Vocabulary.mentioned (vocabulary : Vocabulary) (mentions : List Mention) : Vocabulary :=
  vocabulary.only (reachedIn vocabulary.declared.length vocabulary.declared mentions)

/-- What holds a vocabulary holds the declarations of it that are mentioned. -/
theorem Vocabulary.holds_mentioned {whole part : Vocabulary} (held : whole.holds part = true)
    (mentions : List Mention) : whole.holds (part.mentioned mentions) = true := by
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true] at held ⊢
  obtain ⟨⟨⟨types, functions⟩, operations⟩, kinds⟩ := held
  exact ⟨⟨⟨fun one member => types one (List.mem_filter.mp member).1,
    fun one member => functions one (List.mem_filter.mp member).1⟩,
    fun one member => operations one (List.mem_filter.mp member).1⟩,
    fun one member => kinds one (List.mem_filter.mp member).1⟩

/-- The declarations at some mentions are those of the vocabulary whose mention is among them. -/
theorem Vocabulary.declared_only (vocabulary : Vocabulary) (mentions : List Mention) :
    (vocabulary.only mentions).declared =
      vocabulary.declared.filter (mentions.contains ·.1) := by
  simp [Vocabulary.declared, Vocabulary.only, List.filter_append, List.filter_map,
    Function.comp_def]

section

variable {declared : List (Mention × List Mention)} {mentions : List Mention}

/-- Nothing is reached from no mention. -/
theorem reachedIn_nil : (rounds : Nat) → (declared : List (Mention × List Mention)) →
    reachedIn rounds declared [] = []
  | 0, _ => rfl
  | rounds + 1, declared => by
    have none : declared.filter (([] : List Mention).contains ·.1) = [] :=
      List.filter_eq_nil_iff.mpr fun _ _ => by simp
    simp only [reachedIn, none, List.map_nil, List.flatMap_nil, List.nil_append,
      reachedIn_nil rounds]

/-- A round that takes a declaration leaves fewer. -/
theorem length_left_lt {one : Mention × List Mention} (member : one ∈ declared)
    (taken : one.1 ∈ mentions) :
    (declared.filter (!mentions.contains ·.1)).length < declared.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨one, member, by simpa using taken⟩

/-- What is mentioned and declared is reached, and so is what a reached declaration mentions, in
as many rounds as there are declarations. -/
theorem reachedIn_closed : (rounds : Nat) → (declared : List (Mention × List Mention)) →
    (mentions : List Mention) → declared.length ≤ rounds →
      (∀ one ∈ declared, one.1 ∈ mentions → one.1 ∈ reachedIn rounds declared mentions) ∧
        ∀ one ∈ declared, one.1 ∈ reachedIn rounds declared mentions →
          ∀ other ∈ declared, other.1 ∈ one.2 → other.1 ∈ reachedIn rounds declared mentions
  | 0, declared, mentions, short => by
    cases List.eq_nil_of_length_eq_zero (Nat.le_zero.mp short)
    exact ⟨fun _ member => (nomatch member), fun _ member => (nomatch member)⟩
  | rounds + 1, declared, mentions, short => by
    have first : ∀ one ∈ declared, one.1 ∈ mentions →
        one.1 ∈ reachedIn (rounds + 1) declared mentions := fun one member named =>
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨member, List.contains_iff_mem.mpr named⟩))
    refine ⟨first, fun one member reached other declares names => ?_⟩
    by_cases named : other.1 ∈ mentions
    · exact first other declares named
    · refine List.mem_append_right _ ?_
      have later : other ∈ declared.filter (!mentions.contains ·.1) :=
        List.mem_filter.mpr ⟨declares, by simpa using named⟩
      by_cases taken : one.1 ∈ mentions
      · -- The declaration is taken in this round, so a declaration less is left for the others.
        have fewer : (declared.filter (!mentions.contains ·.1)).length ≤ rounds :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (length_left_lt member taken) short)
        exact (reachedIn_closed rounds _ _ fewer).1 other later (List.mem_flatMap.mpr
          ⟨one, List.mem_filter.mpr ⟨member, List.contains_iff_mem.mpr taken⟩, names⟩)
      · -- It is taken in a later round, and there is one only if this round takes a declaration.
        have after : one ∈ declared.filter (!mentions.contains ·.1) :=
          List.mem_filter.mpr ⟨member, by simpa using taken⟩
        have reachedLater : one.1 ∈ reachedIn rounds (declared.filter (!mentions.contains ·.1))
            ((declared.filter (mentions.contains ·.1)).flatMap (·.2)) := by
          refine (List.mem_append.mp reached).resolve_left fun inside => ?_
          obtain ⟨same, inside, equal⟩ := List.mem_map.mp inside
          exact taken (equal ▸ List.contains_iff_mem.mp (List.mem_filter.mp inside).2)
        have fewer : (declared.filter (!mentions.contains ·.1)).length ≤ rounds := by
          cases hold : declared.filter (mentions.contains ·.1) with
          | nil =>
            rw [hold, List.flatMap_nil, reachedIn_nil] at reachedLater
            exact nomatch reachedLater
          | cons same rest =>
            have inside : same ∈ declared.filter (mentions.contains ·.1) :=
              hold ▸ List.mem_cons_self
            exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (length_left_lt
              (List.mem_filter.mp inside).1
              (List.contains_iff_mem.mp (List.mem_filter.mp inside).2)) short)
        exact (reachedIn_closed rounds _ _ fewer).2 one after reachedLater other later names

/-- Whatever holds what is mentioned and declared, and what a declaration that it holds mentions,
holds everything that is reached. -/
theorem reachedIn_least {holds : Mention → Prop} : (rounds : Nat) →
    (declared : List (Mention × List Mention)) → (mentions : List Mention) →
      (∀ one ∈ declared, one.1 ∈ mentions → holds one.1) →
      (∀ one ∈ declared, holds one.1 → ∀ other ∈ declared, other.1 ∈ one.2 → holds other.1) →
        ∀ mention ∈ reachedIn rounds declared mentions, holds mention
  | 0, _, _, _, _, _, member => nomatch member
  | rounds + 1, declared, mentions, first, closed, mention, member => by
    rcases List.mem_append.mp member with taken | later
    · obtain ⟨one, inside, rfl⟩ := List.mem_map.mp taken
      exact first one (List.mem_filter.mp inside).1
        (List.contains_iff_mem.mp (List.mem_filter.mp inside).2)
    · refine reachedIn_least rounds _ _ (fun other inside named => ?_)
        (fun one inside held other declares => closed one (List.mem_filter.mp inside).1 held other
          (List.mem_filter.mp declares).1) mention later
      obtain ⟨one, taken, names⟩ := List.mem_flatMap.mp named
      exact closed one (List.mem_filter.mp taken).1 (first one (List.mem_filter.mp taken).1
        (List.contains_iff_mem.mp (List.mem_filter.mp taken).2)) other
          (List.mem_filter.mp inside).1 names

end

section

variable {vocabulary : Vocabulary} {mentions : List Mention} {one other : Mention × List Mention}

/-- The least vocabulary holds each declaration that is mentioned. -/
theorem Vocabulary.mem_mentioned (declares : one ∈ vocabulary.declared) (named : one.1 ∈ mentions) :
    one ∈ (vocabulary.mentioned mentions).declared := by
  rw [Vocabulary.mentioned, Vocabulary.declared_only]
  exact List.mem_filter.mpr ⟨declares, List.contains_iff_mem.mpr
    ((reachedIn_closed _ _ _ (Nat.le_refl _)).1 one declares named)⟩

/-- **The least vocabulary is closed**: it holds each declaration of the vocabulary that one of
its own mentions. -/
theorem Vocabulary.mentioned_closed (held : one ∈ (vocabulary.mentioned mentions).declared)
    (declares : other ∈ vocabulary.declared) (names : other.1 ∈ one.2) :
    other ∈ (vocabulary.mentioned mentions).declared := by
  rw [Vocabulary.mentioned, Vocabulary.declared_only] at held ⊢
  obtain ⟨member, reached⟩ := List.mem_filter.mp held
  exact List.mem_filter.mpr ⟨declares, List.contains_iff_mem.mpr
    ((reachedIn_closed _ _ _ (Nat.le_refl _)).2 one member (List.contains_iff_mem.mp reached) other
      declares names)⟩

/-- **The least vocabulary is least**: where declarations of a vocabulary are chosen by their
mentions, with those that are mentioned among them and with each that a chosen one mentions, all
of the least vocabulary are chosen. -/
theorem Vocabulary.mentioned_least {chosen : Mention → Prop}
    (first : ∀ one ∈ vocabulary.declared, one.1 ∈ mentions → chosen one.1)
    (closed : ∀ one ∈ vocabulary.declared, chosen one.1 →
      ∀ other ∈ vocabulary.declared, other.1 ∈ one.2 → chosen other.1)
    (held : one ∈ (vocabulary.mentioned mentions).declared) : chosen one.1 := by
  rw [Vocabulary.mentioned, Vocabulary.declared_only] at held
  exact reachedIn_least _ _ _ first closed _
    (List.contains_iff_mem.mp (List.mem_filter.mp held).2)

end

/-- A definition with its least vocabulary. -/
def Def.least (definition : Def) : Def :=
  { definition with vocabulary := definition.vocabulary.mentioned definition.mentions }

/-- A package with its least vocabulary. -/
def Package.least (package : Package) : Package :=
  { package with vocabulary := package.vocabulary.mentioned package.mentions }

/-! ## Code in hand -/

mutual

/-- Code in hand with another vocabulary in the header of every definition and package of the
tree, each computed from the item. -/
def Resolved.mapVocabulary (ofDef : Def → Vocabulary) (ofPackage : Package → Vocabulary) :
    Resolved → Resolved
  | .mk code naturals families interfaces slots packages =>
    .mk { code with vocabulary := ofDef code } naturals families interfaces
      (mapVocabularyAll ofDef ofPackage slots) (mapVocabularyPackages ofDef ofPackage packages)

/-- A package in hand with another vocabulary in every header of the tree. -/
def ResolvedPackage.mapVocabulary (ofDef : Def → Vocabulary) (ofPackage : Package → Vocabulary) :
    ResolvedPackage → ResolvedPackage
  | .mk code naturals families interfaces slots packages =>
    .mk { code with vocabulary := ofPackage code } naturals families interfaces
      (mapVocabularyAll ofDef ofPackage slots) (mapVocabularyPackages ofDef ofPackage packages)

/-- The fillers of slots with another vocabulary in every header. -/
def mapVocabularyAll (ofDef : Def → Vocabulary) (ofPackage : Package → Vocabulary) :
    List (Resolved × List Size) → List (Resolved × List Size)
  | [] => []
  | (filler, leading) :: rest =>
    (filler.mapVocabulary ofDef ofPackage, leading) :: mapVocabularyAll ofDef ofPackage rest

/-- The fillers of packages with another vocabulary in every header. -/
def mapVocabularyPackages (ofDef : Def → Vocabulary) (ofPackage : Package → Vocabulary) :
    List (ResolvedPackage × List Size) → List (ResolvedPackage × List Size)
  | [] => []
  | (filler, leading) :: rest =>
    (filler.mapVocabulary ofDef ofPackage, leading) :: mapVocabularyPackages ofDef ofPackage rest

end

/-- **Code in hand with the least vocabulary** at every definition and package of the tree. -/
def Resolved.least : Resolved → Resolved :=
  Resolved.mapVocabulary (·.least.vocabulary) (·.least.vocabulary)

/-- The vocabulary with no declaration. -/
def Vocabulary.none : Vocabulary := ⟨[], [], [], []⟩

/-- Every vocabulary holds the one with no declaration. -/
theorem Vocabulary.holds_none (whole : Vocabulary) : whole.holds .none = true := rfl

/-- **Code in hand with no declaration in any header.** Two pieces of code in hand that are the
same here differ in the vocabularies of their headers and in nothing else. -/
def Resolved.bare : Resolved → Resolved :=
  Resolved.mapVocabulary (fun _ => .none) (fun _ => .none)

/-- The fillers of slots with no declaration in any header. -/
def bareAll : List (Resolved × List Size) → List (Resolved × List Size) :=
  mapVocabularyAll (fun _ => .none) (fun _ => .none)

/-- The fillers of packages with no declaration in any header. -/
def barePackages : List (ResolvedPackage × List Size) → List (ResolvedPackage × List Size) :=
  mapVocabularyPackages (fun _ => .none) (fun _ => .none)

theorem Resolved.bare_mk (code : Def) (naturals : Nat) (families : List Ty)
    (interfaces : List (List OperationKey)) (slots : List (Resolved × List Size))
    (packages : List (ResolvedPackage × List Size)) :
    (Resolved.mk code naturals families interfaces slots packages).bare =
      .mk { code with vocabulary := .none } naturals families interfaces (bareAll slots)
        (barePackages packages) := rfl

theorem bareAll_append (first second : List (Resolved × List Size)) :
    bareAll (first ++ second) = bareAll first ++ bareAll second := by
  induction first with
  | nil => rfl
  | cons entry rest ih => exact congrArg (_ :: ·) ih

section

variable (ofDef : Def → Vocabulary) (ofPackage : Package → Vocabulary)

/-- Another vocabulary in the headers keeps the signature of code in hand. -/
theorem Resolved.signature_mapVocabulary (code : Resolved) :
    (code.mapVocabulary ofDef ofPackage).signature = code.signature := by
  cases code
  rfl

mutual

/-- Code in hand with another vocabulary in every header differs from it in the headers alone. -/
theorem Resolved.bare_mapVocabulary : (code : Resolved) →
    (code.mapVocabulary ofDef ofPackage).bare = code.bare
  | .mk code naturals families interfaces slots packages => by
    rw [Resolved.mapVocabulary, Resolved.bare_mk, Resolved.bare_mk,
      bareAll_mapVocabularyAll slots, barePackages_mapVocabularyPackages packages]
termination_by structural code => code

theorem ResolvedPackage.bare_mapVocabulary : (code : ResolvedPackage) →
    (code.mapVocabulary ofDef ofPackage).mapVocabulary (fun _ => .none) (fun _ => .none) =
      code.mapVocabulary (fun _ => .none) (fun _ => .none)
  | .mk code naturals families interfaces slots packages => by
    show ResolvedPackage.mk _ _ _ _ (bareAll _) (barePackages _) =
      .mk _ _ _ _ (bareAll slots) (barePackages packages)
    rw [bareAll_mapVocabularyAll slots, barePackages_mapVocabularyPackages packages]
termination_by structural code => code

theorem bareAll_mapVocabularyAll : (slots : List (Resolved × List Size)) →
    bareAll (mapVocabularyAll ofDef ofPackage slots) = bareAll slots
  | [] => rfl
  | (filler, leading) :: rest => by
    show ((filler.mapVocabulary ofDef ofPackage).bare, leading) :: bareAll _ =
      (filler.bare, leading) :: bareAll rest
    rw [filler.bare_mapVocabulary, bareAll_mapVocabularyAll rest]
termination_by structural slots => slots

theorem barePackages_mapVocabularyPackages : (packages : List (ResolvedPackage × List Size)) →
    barePackages (mapVocabularyPackages ofDef ofPackage packages) = barePackages packages
  | [] => rfl
  | (filler, leading) :: rest => by
    show (ResolvedPackage.mapVocabulary _ _ _, leading) :: barePackages _ =
      (ResolvedPackage.mapVocabulary _ _ filler, leading) :: barePackages rest
    rw [filler.bare_mapVocabulary, barePackages_mapVocabularyPackages rest]
termination_by structural packages => packages

end

end

/-- Two pieces of code in hand that differ in the vocabularies of their headers alone have one
signature. -/
theorem Resolved.signature_of_bare {one other : Resolved} (same : one.bare = other.bare) :
    one.signature = other.signature := by
  rw [← one.signature_mapVocabulary (fun _ => .none) (fun _ => .none),
    ← other.signature_mapVocabulary (fun _ => .none) (fun _ => .none)]
  exact congrArg Resolved.signature same

end

end Quod.Datum
