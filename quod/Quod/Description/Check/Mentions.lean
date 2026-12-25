module

public import Quod.Datum.Check.Mentions
public import Quod.Description.Least
public import Quod.Description.Typing

/-!
# What a typed description mentions is declared

Typing looks up what a description writes: a type where a value is bound, a function where it is
applied, an operation where it is performed or listed in the record of a role or in the interface of
the decision. So everything that a description that types mentions is declared by its vocabulary or
by the core (`Description.mentions_declared`), as it is of a definition (`Def.mentions_declared`).
-/

namespace Quod.Datum

@[expose] public section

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

/-- The vocabulary of a description that types passes the check of vocabularies. -/
theorem Description.vocabulary_checked {description : Description}
    (typed : description.typed = .ok ()) : description.vocabulary.check = .ok () := by
  unfold Description.typed at typed
  cases found : description.layout with
  | error => rw [found] at typed; nomatch typed
  | ok layout =>
    unfold Description.layout at found
    obtain ⟨_, well, _⟩ := Check.of_bind found
    exact well

end

end Quod.Datum
