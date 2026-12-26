module

public import Quod.Datum.Check.Least
public import Quod.Datum.Selection
public import Quod.Frontend.Type

/-!
# The units that a text uses

A text says which units it uses, each by its name and its version: `use arithmetic 1`. It says
nothing else of a unit. What a unit declares, and the functions that its operators stand for, are
data that are given beside the text (`TextUnit`). A unit whose declarations depend on numbers, as
the width of a hash, is given at its numbers. Under one name and version one unit is given.

A unit declares whatever its declarations name, also what is another unit's, and its declarations
by themselves pass the check of a vocabulary. So whether a text may use some units does not depend
on the order of its lines. The vocabulary of a text is what its units declare, in increasing order
of keys. Two units may declare one type, function, operation or kind if they declare it alike. A
name may stand for one of each: the place in a text says which of the four it names.

What the units of a text declare together passes the check of a vocabulary too, and each operator
that they give stands for a function that is declared there, and for one alone on two values of
given types (`sound_of_usingAll`).

A unit declares what it owns, so its operators stand for functions of the text. Whether another unit
owns the same is not asked of a text. The assembly of a goal asks it
(`Demonstrandum.Ownership.valid`): there each declaration has one owner.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- A unit that a text can use: its declarations, and the function that each of its operators
stands for. The declarations of a unit say no operator: whoever gives the unit to a text says them
here. -/
structure TextUnit where
  declarations : UnitData
  operators : List (Operator × Key) := []

/-! ## The vocabulary -/

/-- A list in increasing order of keys with one more entry. An entry of the list is not listed
twice, and another entry with the key of one of the list is refused with that key. -/
def inserted {α : Type} [DecidableEq α] (key : α → Key) (entry : α) :
    List α → Except Key (List α)
  | [] => .ok [entry]
  | first :: rest =>
    if key entry = key first then
      if entry = first then .ok (first :: rest) else .error (key entry)
    else if (key entry).code < (key first).code then .ok (entry :: first :: rest)
    else (inserted key entry rest).map (first :: ·)

/-- A list in increasing order of keys with the entries of another. -/
def together {α : Type} [DecidableEq α] (key : α → Key) (all : List α) :
    List α → Except Key (List α)
  | [] => .ok all
  | entry :: rest => do together key (← inserted key entry all) rest

/-- What two vocabularies declare, or the key of a type, a function, an operation or a kind that
they declare in two ways. -/
def joinedVocabulary (first second : Vocabulary) : Except Key Vocabulary := do
  return {
    types := ← together (·.key) first.types second.types
    functions := ← together (·.key) first.functions second.functions
    operations := ← together (·.listedKey) first.operations second.operations
    kinds := ← together (·.key) first.kinds second.kinds }

/-- The key of the first type, function, operation or kind of a part that a vocabulary lacks: it
declares none under this key, or another one. -/
def lacking? (whole part : Vocabulary) : Option Key :=
  (part.types.find? fun item => whole.type? item.key != some item).map (·.key) <|>
    (part.functions.find? fun item => whole.function? item.key != some item).map (·.key) <|>
    (part.operations.find? fun item =>
      whole.operations.find? (·.key = item.key) != some item).map (·.listedKey) <|>
    (part.kinds.find? fun item => whole.kind? item.key != some item).map (·.key)

/-! ## The operators -/

/-- What an operator of a unit stands for: a function of the unit on two values, with no static
argument. -/
def TextUnit.meaning? (unit : TextUnit) (operator : Operator) (function : Key) : Option Meaning :=
  match operator, unit.declarations.owned.functions.find? (·.key = function) with
  | .plus, some declaration | .minus, some declaration | .times, some declaration
  | .power, some declaration =>
    match declaration.parameters with
    | [left, right] =>
      if declaration.statics = ⟨0, []⟩ then
        some ⟨operator, left, right, function, declaration.result⟩
      else none
    | _ => none
  | _, _ => none

/-- The meanings of the operators with those of a unit. -/
def meaningsWith (position : Position) (unit : TextUnit) (all : List Meaning) :
    List (Operator × Key) → Except Refusal (List Meaning)
  | [] => .ok all
  | (operator, function) :: rest =>
    match unit.meaning? operator function with
    | none => refuse position (.operatorOf function)
    | some made =>
      match all.find? fun other =>
        other.operator = operator && other.left = made.left && other.right = made.right with
      | some other =>
        if other = made then meaningsWith position unit all rest
        else refuse position (.twoMeanings function)
      | none => meaningsWith position unit (all ++ [made]) rest

/-! ## The uses of a text -/

/-- Numbers in increasing order, each once. -/
def ascending (numbers : List Nat) : List Nat :=
  numbers.foldr (init := []) fun number rest =>
    rest.filter (· < number) ++ number :: rest.filter (number < ·)

/-- The one entry that is given under the name and the version of a unit. -/
def givenUnder {α : Type} (name : α → UnitName) (entries : List α) (item : UseItem) :
    Except Refusal α :=
  match entries.filter fun entry => name entry = ⟨item.name.key, item.version⟩ with
  | [unit] => .ok unit
  | _ :: _ :: _ => refuse item.name.position .twoUnits
  | [] =>
    match entries.filter fun entry => (name entry).key = item.name.key with
    | [] => refuse item.name.position (.unknown .unit)
    | others => refuse item.name.position (.otherVersion (ascending (others.map fun entry =>
        (name entry).version)))

/-- The declarations around a text with those of one more unit. By themselves the declarations of
the unit pass the check of a vocabulary, and what the unit owns is among them. -/
def Environment.using (environment : Environment) (units : List TextUnit) (item : UseItem) :
    Except Refusal Environment := do
  let position := item.name.position
  let unit ← givenUnder (·.declarations.name) units item
  let declared := unit.declarations.fragment
  match declared.check with
  | .error why => refuse position (.check why)
  | .ok _ =>
    match lacking? declared unit.declarations.owned with
    | some key => refuse position (.owned key)
    | none =>
      match joinedVocabulary environment.vocabulary declared with
      | .error key => refuse position (.twoDeclarations key)
      | .ok vocabulary =>
        return { environment with
          vocabulary
          units := environment.units ++ [unit.declarations.name]
          meanings := ← meaningsWith position unit environment.meanings unit.operators }

/-- The declarations around a text with those of the units that it uses. -/
def Environment.usingAll (units : List TextUnit) :
    Environment → List UseItem → Except Refusal Environment
  | environment, [] => .ok environment
  | environment, first :: rest => do usingAll units (← environment.using units first) rest

/-! ## What the units declare together -/

/-- A vocabulary that lacks nothing of a part holds it. -/
theorem holds_of_lacking? {whole part : Vocabulary} (none : lacking? whole part = none) :
    whole.holds part = true := by
  simp only [lacking?, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff,
    Option.map_eq_none_iff, List.find?_eq_none, bne_iff_ne, ne_eq, Decidable.not_not] at none
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  exact ⟨⟨⟨none.1, none.2.1⟩, none.2.2.1⟩, none.2.2.2⟩

/-- What is inserted into a list in increasing order of keys gives such a list, which has the entry
and what the list had. -/
theorem inserted_spec {α : Type} [DecidableEq α] {key : α → Key} {entry : α} :
    {all made : List α} → increasing (all.map key) = true → inserted key entry all = .ok made →
      increasing (made.map key) = true ∧ ∀ item, item ∈ made ↔ item = entry ∨ item ∈ all
  | [], _, _, given => by cases given; exact ⟨rfl, fun _ => by simp⟩
  | first :: rest, _, ordered, given => by
    unfold inserted at given
    obtain ⟨below, others⟩ := List.pairwise_cons.mp (pairwise_of_increasing ordered)
    split at given
    · split at given
      next same => cases given; subst same; exact ⟨ordered, fun _ => by simp⟩
      next => nomatch given
    next other =>
      split at given
      next lower =>
        cases given
        refine ⟨increasing_of_pairwise (List.pairwise_cons.mpr ⟨fun one member => ?_,
          pairwise_of_increasing ordered⟩), fun _ => by simp⟩
        rcases List.mem_cons.mp member with rfl | member
        · exact lower
        · exact Nat.lt_trans lower (below one member)
      next upper =>
        cases found : inserted key entry rest with
        | error => rw [found] at given; nomatch given
        | ok made =>
          rw [found] at given
          cases given
          obtain ⟨inOrder, members⟩ := inserted_spec (increasing_of_pairwise others) found
          refine ⟨increasing_of_pairwise (List.pairwise_cons.mpr ⟨fun one member => ?_,
            pairwise_of_increasing inOrder⟩), fun item => ?_⟩
          · obtain ⟨item, there, rfl⟩ := List.mem_map.mp member
            rcases (members item).mp there with rfl | member
            · have apart : (key item).code ≠ (key first).code :=
                fun same => other (congrArg Key.mk same)
              omega
            · exact below _ (List.mem_map_of_mem member)
          · rw [List.mem_cons, members, List.mem_cons]
            constructor <;> rintro (same | same | same) <;> simp [same]

/-- Two lists together are in increasing order of keys where the first is, and have the entries of
both. -/
theorem together_spec {α : Type} [DecidableEq α] {key : α → Key} : {entries all made : List α} →
    increasing (all.map key) = true → together key all entries = .ok made →
      increasing (made.map key) = true ∧ ∀ item, item ∈ made ↔ item ∈ all ∨ item ∈ entries
  | [], _, _, ordered, given => by cases given; exact ⟨ordered, fun _ => by simp⟩
  | entry :: rest, _, _, ordered, given => by
    obtain ⟨next, found, given⟩ := Check.of_bind given
    obtain ⟨ordered, first⟩ := inserted_spec ordered found
    obtain ⟨ordered, others⟩ := together_spec ordered given
    refine ⟨ordered, fun item => ?_⟩
    rw [others, first, List.mem_cons]
    constructor
    · rintro ((same | same) | same) <;> simp [same]
    · rintro (same | same | same) <;> simp [same]

/-- The lists of a vocabulary are in increasing order and have what two others declare. -/
structure Together (first second whole : Vocabulary) : Prop where
  types : increasing (whole.types.map (·.key)) = true ∧
    ∀ item, item ∈ whole.types ↔ item ∈ first.types ∨ item ∈ second.types
  functions : increasing (whole.functions.map (·.key)) = true ∧
    ∀ item, item ∈ whole.functions ↔ item ∈ first.functions ∨ item ∈ second.functions
  operations : increasing (whole.operations.map (·.listedKey)) = true ∧
    ∀ item, item ∈ whole.operations ↔ item ∈ first.operations ∨ item ∈ second.operations
  kinds : increasing (whole.kinds.map (·.key)) = true ∧
    ∀ item, item ∈ whole.kinds ↔ item ∈ first.kinds ∨ item ∈ second.kinds

section

variable {first second whole : Vocabulary}

theorem together_of_joined (passes : first.check = .ok ())
    (joined : joinedVocabulary first second = .ok whole) : Together first second whole := by
  have rules := holds_of_firstRefused _ passes
  simp only [Vocabulary.formRules, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_imp, forall_and, forall_eq] at rules
  obtain ⟨⟨types, functions, operations, kinds, -⟩, -⟩ := rules
  obtain ⟨_, foundTypes, joined⟩ := Check.of_bind joined
  obtain ⟨_, foundFunctions, joined⟩ := Check.of_bind joined
  obtain ⟨_, foundOperations, joined⟩ := Check.of_bind joined
  obtain ⟨_, foundKinds, joined⟩ := Check.of_bind joined
  cases joined
  exact ⟨together_spec types foundTypes, together_spec functions foundFunctions,
    together_spec (operations_of_rule operations).2 foundOperations, together_spec kinds foundKinds⟩

/-- A vocabulary in order that has the declarations of another one holds it. -/
theorem Together.holds (both : Together first second whole) {part : Vocabulary}
    (types : ∀ item ∈ part.types, item ∈ first.types ∨ item ∈ second.types)
    (functions : ∀ item ∈ part.functions, item ∈ first.functions ∨ item ∈ second.functions)
    (operations : ∀ item ∈ part.operations, item ∈ first.operations ∨ item ∈ second.operations)
    (kinds : ∀ item ∈ part.kinds, item ∈ first.kinds ∨ item ∈ second.kinds) :
    whole.holds part = true := by
  obtain ⟨⟨ts, tm⟩, ⟨fs, fm⟩, ⟨os, om⟩, ks, km⟩ := both
  simp only [Vocabulary.holds, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  exact ⟨⟨⟨fun item member =>
      find?_of_increasing (fun _ _ same => same) ts item ((tm item).mpr (types item member)),
    fun item member =>
      find?_of_increasing (fun _ _ same => same) fs item ((fm item).mpr (functions item member))⟩,
    fun item member => find?_of_increasing (key := OperationDecl.key)
      (fun _ _ => congrArg fun key : OperationKey => key.listed?.getD ⟨0⟩) os item
        ((om item).mpr (operations item member))⟩,
    fun item member =>
      find?_of_increasing (fun _ _ same => same) ks item ((km item).mpr (kinds item member))⟩

theorem Together.holds_first (both : Together first second whole) : whole.holds first = true :=
  both.holds (fun _ => .inl) (fun _ => .inl) (fun _ => .inl) (fun _ => .inl)

theorem Together.holds_second (both : Together first second whole) : whole.holds second = true :=
  both.holds (fun _ => .inr) (fun _ => .inr) (fun _ => .inr) (fun _ => .inr)

/-- **What two checked vocabularies declare together passes the check.** -/
theorem check_of_joined (passes : first.check = .ok ()) (passes' : second.check = .ok ())
    (joined : joinedVocabulary first second = .ok whole) : whole.check = .ok () := by
  have both := together_of_joined passes joined
  have rules := holds_of_firstRefused _ passes
  have rules' := holds_of_firstRefused _ passes'
  simp only [Vocabulary.formRules, Vocabulary.unitRules, Vocabulary.coreRules, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map, or_imp, forall_and, forall_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at rules rules'
  obtain ⟨⟨-, -, o, -, f₁, f₂, o₁, o₂, o₃, k₁, k₂, k₃, k₄⟩, ⟨u₁, u₂⟩, ⟨⟨c₁, c₂⟩, c₃⟩, c₄⟩ := rules
  obtain ⟨⟨-, -, o', -, f₁', f₂', o₁', o₂', o₃', k₁', k₂', k₃', k₄'⟩, ⟨u₁', u₂'⟩,
    ⟨⟨c₁', c₂'⟩, c₃'⟩, c₄'⟩ := rules'
  have listed := (operations_of_rule o).1
  have listed' := (operations_of_rule o').1
  have held := both.holds_first
  have held' := both.holds_second
  obtain ⟨⟨ts, tm⟩, ⟨fs, fm⟩, ⟨os, om⟩, ks, km⟩ := both
  have each {α : Type} {all left right : List α} {rule one other : α → Bool}
      (members : ∀ item, item ∈ all ↔ item ∈ left ∨ item ∈ right)
      (ones : left.all one = true) (others : right.all other = true)
      (up : ∀ item, one item = true → rule item = true)
      (up' : ∀ item, other item = true → rule item = true) : all.all rule = true :=
    List.all_eq_true.mpr fun item member => ((members item).mp member).elim
      (fun there => up item (List.all_eq_true.mp ones item there))
      (fun there => up' item (List.all_eq_true.mp others item there))
  have same {α : Type} {rule : α → Bool} (item : α) (holds : rule item = true) :
      rule item = true := holds
  -- Types that are well formed in a part of a vocabulary are well formed in the vocabulary.
  have forms {part : Vocabulary} (held : whole.holds part = true) {naturals indices : Nat}
      {families : List FamilySignature} {types : List Ty}
      (forms : types.all (part.forms naturals families indices) = true) :
      types.all (whole.forms naturals families indices) = true :=
    (Vocabulary.formsAll_eq held (Vocabulary.mentions_of_formsAll forms)).symm.trans forms
  have reads {part : Vocabulary} (checked : part.check = .ok ()) (held : whole.holds part = true)
      (all : part.kinds.all part.reads = true) (kind : KindDecl) (there : kind ∈ part.kinds) :
      whole.reads kind = true :=
    (Vocabulary.reads_eq held (Vocabulary.mentions_declared checked
      (one := (.kind kind.key, kind.mentions))
      (List.mem_append_right _ (List.mem_map_of_mem there)))).symm.trans
        (List.all_eq_true.mp all kind there)
  refine firstRefused_of_holds _ ?_
  simp only [Vocabulary.formRules, Vocabulary.unitRules, Vocabulary.coreRules, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map, or_imp, forall_and, forall_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨⟨ts, fs, rule_of_operations (fun one member => ((om one).mp member).elim (listed one)
      (listed' one)) os, ks,
    each fm f₁ f₁' (fun _ => forms held) fun _ => forms held',
    each fm f₂ f₂' same same,
    each om o₁ o₁' (fun _ => forms held) fun _ => forms held',
    each om o₂ o₂' same same, each om o₃ o₃' same same,
    each km k₁ k₁' (fun _ => forms held) fun _ => forms held',
    each km k₂ k₂' same same, each km k₃ k₃' same same,
    List.all_eq_true.mpr fun kind member => ((km kind).mp member).elim
      (reads passes held k₄ kind) (reads passes' held' k₄' kind)⟩,
    ⟨each fm u₁ u₁' same same, each fm u₂ u₂' same same⟩,
    ⟨⟨fun one member => ((tm one).mp member).elim (c₁ one) (c₁' one),
      fun one member => ((fm one).mp member).elim (c₂ one) (c₂' one)⟩,
      fun one member => ((om one).mp member).elim (c₃ one) (c₃' one)⟩,
    fun one member => ((km one).mp member).elim (c₄ one) (c₄' one)⟩

end

/-- A vocabulary declares the function that an operator stands for: on two values of the types of
the operands, with no static argument, and with the result that the operator gives. -/
def Meaning.DeclaredIn (vocabulary : Vocabulary) (meaning : Meaning) : Prop :=
  ∃ declaration, vocabulary.function? meaning.function = some declaration ∧
    declaration.statics = ⟨0, []⟩ ∧ declaration.parameters = [meaning.left, meaning.right] ∧
      declaration.result = meaning.result

theorem Meaning.DeclaredIn.of_holds {whole part : Vocabulary} (held : whole.holds part = true)
    {meaning : Meaning} (declared : meaning.DeclaredIn part) : meaning.DeclaredIn whole := by
  obtain ⟨declaration, found, rest⟩ := declared
  exact ⟨declaration, Vocabulary.function?_of_holds held found, rest⟩

theorem declared_of_meaning {unit : TextUnit} {operator : Operator} {function : Key}
    {meaning : Meaning} (made : unit.meaning? operator function = some meaning) :
    meaning.operator = operator ∧ meaning.DeclaredIn unit.declarations.owned := by
  unfold TextUnit.meaning? at made
  split at made
  case h_5 => nomatch made
  all_goals
    next declaration found =>
      split at made
      case h_2 => nomatch made
      next parameters =>
        split at made
        case isFalse => nomatch made
        next statics =>
          cases made
          exact ⟨rfl, declaration, found, statics, parameters, rfl⟩

/-- An operator has one meaning on two values of given types. -/
def OneEach (meanings : List Meaning) : Prop :=
  ∀ one ∈ meanings, ∀ other ∈ meanings, one.operator = other.operator → one.left = other.left →
    one.right = other.right → one = other

/-- A meaning beside others of which none is of the same operator at the same types. -/
theorem OneEach.append {all : List Meaning} {made : Meaning} (each : OneEach all)
    (fresh : ∀ other ∈ all, other.operator = made.operator → other.left = made.left →
      other.right ≠ made.right) : OneEach (all ++ [made]) := by
  intro one member other member' operator left right
  rcases List.mem_append.mp member with old | new <;>
    rcases List.mem_append.mp member' with old' | new'
  · exact each one old other old' operator left right
  · cases List.mem_singleton.mp new'
    exact (fresh one old operator left right).elim
  · cases List.mem_singleton.mp new
    exact (fresh other old' operator.symm left.symm right.symm).elim
  · exact (List.mem_singleton.mp new).trans (List.mem_singleton.mp new').symm

theorem sound_of_meaningsWith {position : Position} {unit : TextUnit} {vocabulary : Vocabulary}
    (owned : ∀ {meaning : Meaning}, meaning.DeclaredIn unit.declarations.owned →
      meaning.DeclaredIn vocabulary) :
    ∀ {operators : List (Operator × Key)} {all made : List Meaning},
      meaningsWith position unit all operators = .ok made →
        (∀ meaning ∈ all, meaning.DeclaredIn vocabulary) → OneEach all →
          (∀ meaning ∈ made, meaning.DeclaredIn vocabulary) ∧ OneEach made
  | [], _, _, accepted, before, each => by cases accepted; exact ⟨before, each⟩
  | (operator, function) :: rest, all, _, accepted, before, each => by
    unfold meaningsWith at accepted
    split at accepted
    · nomatch accepted
    next meaning found =>
      obtain ⟨same, declared⟩ := declared_of_meaning found
      split at accepted
      · split at accepted
        · exact sound_of_meaningsWith owned accepted before each
        · nomatch accepted
      next none =>
        refine sound_of_meaningsWith owned accepted (fun other member => ?_)
          (each.append fun other member operator left right =>
            List.find?_eq_none.mp none other member (by simp [operator, same, left, right]))
        rcases List.mem_append.mp member with old | new
        · exact before other old
        · cases List.mem_singleton.mp new
          exact owned declared

/-- What the units in use declare and what their operators stand for, together. -/
structure Environment.Sound (environment : Environment) : Prop where
  /-- The vocabulary passes the check. -/
  vocabulary : environment.vocabulary.check = .ok ()
  /-- An operator stands for a function that the vocabulary declares. -/
  meanings : ∀ meaning ∈ environment.meanings, meaning.DeclaredIn environment.vocabulary
  /-- An operator has one meaning on two values of given types: the first that is found in the list
  is the only one. -/
  each : OneEach environment.meanings

/-- Nothing is declared before the first line with `use`, and no operator has a meaning. -/
theorem sound_of_none {environment : Environment} (declared : environment.vocabulary = .none)
    (meanings : environment.meanings = []) : environment.Sound :=
  ⟨by rw [declared]; rfl, by simp [meanings], by simp [OneEach, meanings]⟩

theorem sound_of_using {environment made : Environment} {units : List TextUnit} {item : UseItem}
    (before : environment.Sound) (accepted : environment.using units item = .ok made) :
    made.Sound := by
  obtain ⟨unit, -, accepted⟩ := of_bind accepted
  dsimp only at accepted
  split at accepted
  · nomatch accepted
  next passes =>
    split at accepted
    · nomatch accepted
    next owned =>
      split at accepted
      · nomatch accepted
      next joins =>
        obtain ⟨meanings, given, accepted⟩ := of_bind accepted
        cases accepted
        have both := together_of_joined before.vocabulary joins
        obtain ⟨declared, each⟩ := sound_of_meaningsWith
          (fun there => (there.of_holds (holds_of_lacking? owned)).of_holds both.holds_second) given
          (fun meaning member => (before.meanings meaning member).of_holds both.holds_first)
          before.each
        exact ⟨check_of_joined before.vocabulary passes joins, declared, each⟩

/-- **What the units of a text declare together passes the check of a vocabulary**, though each unit
is checked alone, and each operator stands for a function that is declared there, and for one alone
on two values of given types. -/
theorem sound_of_usingAll {units : List TextUnit} : ∀ {uses : List UseItem}
    {environment made : Environment}, environment.Sound →
      Environment.usingAll units environment uses = .ok made → made.Sound
  | [], _, _, before, accepted => by cases accepted; exact before
  | _ :: _, _, _, before, accepted => by
    obtain ⟨next, first, accepted⟩ := of_bind accepted
    exact sound_of_usingAll (sound_of_using before first) accepted

end

end Quod.Frontend
