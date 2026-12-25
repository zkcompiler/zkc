module

public import Quod.Datum.Check.Least
public import Quod.Description.Least
public import Quod.Description.Linked

/-!
# The least vocabulary of a checked description

The check of a description begins with its typing (`Description.typed`), and typing looks up what
the description writes. So everything that a description that types mentions is declared
(`Description.mentions_declared`), and its least vocabulary is needed and is one, as that of a
definition is (`Quod.Datum.Check.Least`): every vocabulary of the same declarations with which the
description types holds it (`Description.least_held`), without any one of its declarations the
description does not type (`Description.least_erased`), and two checked linked descriptions that
differ in the vocabularies of their headers alone are the same with the least ones
(`ResolvedDescription.least_eq`).

That a checked description passes its check with the least vocabulary is not proved here. The
check goes on with the programs that the description gives. These hold its vocabulary, and what
they mention of it is read off the generator. So it is computed for the description at hand.
-/

namespace Quod.Datum

@[expose] public section

/-! ## What a typed description mentions is declared -/

namespace Joint

variable {d : Description}

theorem holds_of_demand {holds : Bool} {why : CheckError} (passed : demand holds why = .ok ()) :
    holds = true := by
  cases holds with
  | true => rfl
  | false => nomatch passed

theorem mentions_of_scopes {indices : Nat} {type : Ty} {why : CheckError}
    (passed : demand (d.place.scopes indices type) why = .ok ()) :
    type.mentions.all d.vocabulary.declaresMention = true :=
  Vocabulary.mentions_of_forms (holds_of_demand passed)

theorem mentions_of_scopesAll {indices : Nat} {types : List Ty} {why : CheckError}
    (passed : demand (types.all (d.place.scopes indices)) why = .ok ()) :
    (Ty.mentionsAll types).all d.vocabulary.declaresMention = true :=
  Vocabulary.mentions_of_formsAll (holds_of_demand passed)

theorem mentions_of_action {indices : Nat} {context after : List Bound} {readers : Holders}
    {effects : Interface} {task : Action}
    (passed : action d indices context readers effects task = .ok after) :
    task.mentions.all d.vocabulary.declaresMention = true := by
  cases task with
  | compute type value =>
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, written, passed⟩ := Check.of_bind passed
    obtain ⟨_, value, _⟩ := Check.of_bind passed
    rw [Action.mentions, List.all_append, Bool.and_eq_true]
    exact ⟨mentions_of_scopes written, d.place.mentions_of_checkExpression _ value⟩
  | call type slot naturals arguments =>
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, written, _⟩ := Check.of_bind passed
    exact mentions_of_scopes written

/-- What an operation that a step performs mentions beside the type of its reply. -/
theorem mentions_of_op {allowed : Interface} {indices : Nat} {context : List Ty} {type : Ty}
    {key : OperationKey} {statics : StaticArgs} {arguments : List Nat}
    (passed : d.place.checkStatement allowed indices context (.op type key statics arguments) =
      .ok ()) :
    d.vocabulary.declaresMention key.mention = true ∧
      statics.mentions.all d.vocabulary.declaresMention = true := by
  unfold Place.checkStatement at passed
  split at passed
  next => nomatch passed
  next found =>
    rw [Vocabulary.declaresMention_mention]
    exact ⟨Option.isSome_of_eq_some found, d.place.mentions_of_staticRules fun rule member =>
      holds_of_firstRefused _ passed rule
        (List.mem_append_left _ (List.mem_append_right _ member))⟩

mutual

theorem mentions_of_checkStep {allowed : Holders} {indices : Nat} : (step : Step) →
    {context : List Bound} → {node : LayoutNode} →
      checkStep d allowed indices step context = .ok node →
        step.mentions.all d.vocabulary.declaresMention = true
  | .own _ _, _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, acts, _⟩ := Check.of_bind passed
    exact mentions_of_action acts
  | .shared _, _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, acts, _⟩ := Check.of_bind passed
    exact mentions_of_action acts
  | .perform .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, written, passed⟩ := Check.of_bind passed
    obtain ⟨_, performs, _⟩ := Check.of_bind passed
    have ⟨key, statics⟩ := mentions_of_op performs
    rw [Step.mentions, List.cons_append, List.all_cons, List.all_append, Bool.and_eq_true,
      Bool.and_eq_true]
    exact ⟨key, mentions_of_scopes written, statics⟩
  | .send .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, performs, _⟩ := Check.of_bind passed
    exact Ty.mentions_of_all (mentions_of_op performs).2 _ List.mem_cons_self
  | .sendTo .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, performs, _⟩ := Check.of_bind passed
    exact Ty.mentions_of_all (mentions_of_op performs).2 _ List.mem_cons_self
  | .sendOracle .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, written, _⟩ := Check.of_bind passed
    exact mentions_of_scopes written
  | .coin .., _, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, written, _⟩ := Check.of_bind passed
    exact mentions_of_scopes written
  | .tell .., _, _, _ => rfl
  | .branch roles form subject results arms, context, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, written, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    dsimp only at passed
    split at passed
    next =>
      obtain ⟨_, _, passed⟩ := Check.of_bind passed
      obtain ⟨_, inside, _⟩ := Check.of_bind passed
      rw [Step.mentions, List.all_append, Bool.and_eq_true]
      refine ⟨Vocabulary.mentions_of_formsAll (naturals := d.signature.naturals)
        (families := d.families) (indices := indices) ?_, mentions_of_checkArms arms inside⟩
      rw [List.all_map]
      exact holds_of_demand written
    next => nomatch passed
  | .loop bound carried over (.mk steps _), context, _, passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, enters, passed⟩ := Check.of_bind passed
    obtain ⟨_, inside, _⟩ := Check.of_bind passed
    obtain ⟨_, _, enters⟩ := Check.of_bind enters
    obtain ⟨_, values, _⟩ := Check.of_bind enters
    rw [Step.mentions, List.all_append, Bool.and_eq_true]
    refine ⟨Vocabulary.mentions_of_formsAll (naturals := d.signature.naturals)
      (families := d.families) (indices := indices + 2) ?_, mentions_of_checkSteps steps inside⟩
    rw [List.all_map, List.all_eq_true]
    intro value member
    obtain ⟨_, _, rules⟩ := Check.of_bind (Check.of_forM values value member)
    obtain ⟨_, written, _⟩ := Check.of_bind rules
    exact holds_of_demand written
  | .invoke protocol naturals roles claim witnesses output results transcript, context, _,
      passed => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, passed, _⟩ := Check.of_bind passed
    unfold invoke at passed
    split at passed
    next callee _ =>
      obtain ⟨_, _, passed⟩ := Check.of_bind passed
      obtain ⟨_, _, passed⟩ := Check.of_bind passed
      obtain ⟨_, _, passed⟩ := Check.of_bind passed
      obtain ⟨_, _, passed⟩ := Check.of_bind passed
      obtain ⟨_, _, passed⟩ := Check.of_bind passed
      obtain ⟨_, _, passed⟩ := Check.of_bind passed
      obtain ⟨_, _, passed⟩ := Check.of_bind passed
      obtain ⟨_, written, _⟩ := Check.of_bind passed
      exact mentions_of_scopesAll written
    next => nomatch passed
termination_by structural step => step

theorem mentions_of_checkSteps {allowed : Holders} {indices : Nat} : (steps : List Step) →
    {context : List Bound} → {result : List LayoutNode × List Bound} →
      checkSteps d allowed indices steps context = .ok result →
        (Step.mentionsAll steps).all d.vocabulary.declaresMention = true
  | [], _, _, _ => rfl
  | step :: rest, _, _, passed => by
    obtain ⟨_, first, passed⟩ := Check.of_bind passed
    obtain ⟨_, others, _⟩ := Check.of_bind passed
    rw [Step.mentionsAll, List.all_append, Bool.and_eq_true]
    exact ⟨mentions_of_checkStep step first, mentions_of_checkSteps rest others⟩
termination_by structural steps => steps

theorem mentions_of_checkArms {roles : Holders} {indices : Nat} {results : List Bound}
    {context : List Bound} : (arms : List Protocol) → {payloads : List (Option Ty)} →
      {blocks : List LayoutBlock} →
        checkArms d roles indices results context arms payloads = .ok blocks →
          (Protocol.mentionsAll arms).all d.vocabulary.declaresMention = true
  | [], _, _, _ => rfl
  | .mk .. :: _, [], _, passed => nomatch passed
  | .mk steps _ :: rest, _ :: _, _, passed => by
    obtain ⟨_, inside, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, others, _⟩ := Check.of_bind passed
    rw [Protocol.mentionsAll, List.all_append, Bool.and_eq_true]
    exact ⟨mentions_of_checkSteps steps inside, mentions_of_checkArms rest others⟩
termination_by structural arms => arms

end

end Joint

section

variable {vocabulary : Vocabulary} {families : List FamilySignature} {bounds : List InterfaceBound}

theorem Announcement.mentions_of_keys (says : List Announcement) :
    says.flatMap Announcement.mentions = (Announcement.keys says).map OperationKey.mention := by
  induction says with
  | nil => rfl
  | cons first rest ih =>
    cases first with
    | fixed key =>
      rw [List.flatMap_cons, ih]
      rfl
    | sends _ =>
      rw [List.flatMap_cons, ih]
      rfl

theorem DescriptionSignature.mentions_of_scoped {signature : DescriptionSignature}
    (written : signature.scoped vocabulary families bounds = true) :
    signature.mentions.all vocabulary.declaresMention = true := by
  rw [DescriptionSignature.scoped, Bool.and_eq_true, Bool.and_eq_true, List.all_append,
    Bool.and_eq_true, List.all_flatMap] at written
  obtain ⟨⟨⟨types, records⟩, decision⟩, roles⟩ := written
  rw [DescriptionSignature.mentions, List.all_append, List.all_append, Bool.and_eq_true,
    Bool.and_eq_true, List.all_flatMap]
  refine ⟨⟨Vocabulary.mentions_of_formsAll types, List.all_eq_true.mpr fun role member => ?_⟩,
    Interface.mentions_of_scoped decision⟩
  have types := List.all_eq_true.mp records role member
  have rules := List.all_eq_true.mp roles role member
  rw [Bool.and_eq_true, Bool.and_eq_true] at rules
  rw [Role.mentions, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true,
    Announcement.mentions_of_keys, vocabulary.declaresMention_all]
  exact ⟨⟨Vocabulary.mentions_of_formsAll types, Interface.mentions_of_scoped rules.1.1⟩,
    rules.1.2⟩

end

/-- **What a description that types mentions is declared**, by its vocabulary or by the core. -/
theorem Description.mentions_declared {description : Description}
    (typed : description.typed = .ok ()) :
    description.mentions.all description.vocabulary.declaresMention = true := by
  unfold Description.typed at typed
  cases found : description.layout with
  | error => rw [found] at typed; nomatch typed
  | ok layout =>
    unfold Description.layout at found
    obtain ⟨_, _, found⟩ := Check.of_bind found
    obtain ⟨_, rules, found⟩ := Check.of_bind found
    have rules := holds_of_firstRefused _ rules
    simp only [Description.headerRules, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.isEmpty_iff] at rules
    obtain ⟨signature, protocols, slots, -, -, -, -, packages⟩ := rules
    rw [Description.mentions, List.all_append, List.all_append, List.all_append, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Header.mentions, packages, List.flatMap_nil,
      List.append_nil, List.all_flatMap, List.all_flatMap]
    refine ⟨⟨⟨List.all_eq_true.mpr fun slot member => Signature.mentions_of_scoped
        (List.all_eq_true.mp slots slot member),
      DescriptionSignature.mentions_of_scoped signature⟩,
      List.all_eq_true.mpr fun protocol member => DescriptionSignature.mentions_of_scoped
        (List.all_eq_true.mp protocols protocol member)⟩, ?_⟩
    cases body : description.body with
    | mk steps positions =>
      rw [body] at found
      obtain ⟨_, inside, _⟩ := Check.of_bind found
      exact Joint.mentions_of_checkSteps steps inside

/-! ## The least vocabulary is needed, and is one -/

theorem Description.vocabulary_checked {description : Description}
    (typed : description.typed = .ok ()) : description.vocabulary.check = .ok () := by
  unfold Description.typed at typed
  cases found : description.layout with
  | error => rw [found] at typed; nomatch typed
  | ok layout =>
    unfold Description.layout at found
    obtain ⟨_, well, _⟩ := Check.of_bind found
    exact well

/-- **The least vocabulary of a description is least**: every vocabulary of the same declarations
with which the description types holds it. -/
theorem Description.least_held {description : Description} {other : Vocabulary}
    (typed : description.typed = .ok ()) (held : description.vocabulary.holds other = true)
    (types : ({ description with vocabulary := other } : Description).typed = .ok ()) :
    other.holds description.least.vocabulary = true :=
  Vocabulary.mentioned_held held (Description.vocabulary_checked typed)
    (Description.vocabulary_checked types) (Description.mentions_declared types)

/-- **Without any one declaration of its least vocabulary a description is refused.** -/
theorem Description.least_erased {description : Description} (typed : description.typed = .ok ())
    {kept : Mention × List Mention} (member : kept ∈ description.least.vocabulary.declared) :
    ({ description with
      vocabulary := description.least.vocabulary.without kept.1 } : Description).typed ≠ .ok () :=
  fun types => Vocabulary.mentioned_erased (Description.vocabulary_checked typed) member
    (Description.vocabulary_checked types) (Description.mentions_declared types)

/-- **One description has one least vocabulary**: two descriptions that differ in their vocabularies
alone have one, where both type and one vocabulary holds both. -/
theorem Description.least_eq {whole : Vocabulary} {one other : Description}
    (same : ({ one with vocabulary := .none } : Description) = { other with vocabulary := .none })
    (held : whole.holds one.vocabulary = true) (held' : whole.holds other.vocabulary = true)
    (typed : one.typed = .ok ()) (types : other.typed = .ok ()) : one.least = other.least := by
  have mentions : one.mentions = other.mentions := (congrArg Description.mentions same :)
  have kept := Vocabulary.mentioned_eq held held' (Description.vocabulary_checked typed)
    (Description.vocabulary_checked types) (Description.mentions_declared typed)
    (mentions ▸ Description.mentions_declared types)
  rw [Description.least, Description.least, kept, mentions]
  exact congrArg (fun item : Description =>
    { item with vocabulary := other.vocabulary.mentioned other.mentions }) same

section

variable {whole : Vocabulary}

mutual

/-- **Two checked linked descriptions that differ in the vocabularies of their headers alone are the
same with their least vocabularies**, where they are checked in one vocabulary. -/
theorem ResolvedDescription.least_eq : (one other : ResolvedDescription) → one.bare = other.bare →
    one.checked whole = true → other.checked whole = true → one.least = other.least
  | .mk source naturals families interfaces slots packages protocols,
    .mk source' naturals' families' interfaces' slots' packages' protocols',
      same, checked, checks => by
    rw [ResolvedDescription.bare, ResolvedDescription.mapVocabulary,
      ResolvedDescription.mapVocabulary] at same
    simp only [ResolvedDescription.mk.injEq] at same
    obtain ⟨item, rfl, rfl, rfl, fillers, providers, called⟩ := same
    simp only [ResolvedDescription.checked, Bool.and_eq_true, Check.passed_iff] at checked checks
    obtain ⟨⟨⟨⟨⟨⟨⟨held, passes⟩, _⟩, slotsChecked⟩, packagesChecked⟩, _⟩, _⟩,
      protocolsChecked⟩ := checked
    obtain ⟨⟨⟨⟨⟨⟨⟨held', passes'⟩, _⟩, slotsChecked'⟩, packagesChecked'⟩, _⟩, _⟩,
      protocolsChecked'⟩ := checks
    obtain ⟨_, typed, _⟩ := Check.of_bind passes
    obtain ⟨_, types, _⟩ := Check.of_bind passes'
    have least := Description.least_eq item held held' typed types
    show ResolvedDescription.mk source.least _ _ _ _ _ _ = .mk source'.least _ _ _ _ _ _
    rw [least, leastAll_eq slots slots' fillers slotsChecked slotsChecked',
      leastPackages_eq packages packages' providers packagesChecked packagesChecked',
      leastProtocols_eq protocols protocols' called protocolsChecked protocolsChecked']
termination_by structural one => one

theorem leastProtocols_eq : (one other : List (ResolvedDescription × List Size)) →
    mapVocabularyProtocols (fun _ => .none) (fun _ => .none) (fun _ => .none) one =
      mapVocabularyProtocols (fun _ => .none) (fun _ => .none) (fun _ => .none) other →
    checkedProtocols whole one = true → checkedProtocols whole other = true →
      mapVocabularyProtocols (·.least.vocabulary) (·.least.vocabulary) (·.least.vocabulary) one =
        mapVocabularyProtocols (·.least.vocabulary) (·.least.vocabulary) (·.least.vocabulary) other
  | [], [], _, _, _ => rfl
  | [], _ :: _, same, _, _ | _ :: _, [], same, _, _ => nomatch same
  | (filler, leading) :: rest, (filler', leading') :: rest', same, checked, checks => by
    have first := (List.cons.inj same).1
    rw [checkedProtocols, Bool.and_eq_true] at checked checks
    show (filler.least, leading) :: _ = (filler'.least, leading') :: _
    rw [filler.least_eq filler' (Prod.mk.inj first).1 checked.1 checks.1, (Prod.mk.inj first).2,
      leastProtocols_eq rest rest' (List.cons.inj same).2 checked.2 checks.2]
termination_by structural one => one

end

end

end

end Quod.Datum
