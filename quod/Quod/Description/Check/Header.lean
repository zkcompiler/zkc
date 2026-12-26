module

public import Quod.Datum.Check.Header
public import Quod.Description.Check.Mentions

/-!
# What typing asks of the vocabulary of a description

Typing reads the vocabulary of a description where it looks up what the description mentions, and
nowhere else. So a description that types, types with another vocabulary that its own holds exactly
where that one passes the check of vocabularies and declares what the description mentions
(`Description.typed_iff`), as a definition passes its check (`Def.check_iff`). The public type of a
round of a loop is made of what the steps of its body put on the transcript, which these steps
mention (`Joint.wires_of_checkSteps`).
-/

namespace Quod.Datum

@[expose] public section

namespace Joint

variable {d : Description} {part : Vocabulary}

/-! ## What a checked step puts on the transcript -/

/-- What one type mentions, as a list of types. -/
theorem mentions_single {declared : Mention → Bool} {type : Ty}
    (named : type.mentions.all declared = true) : (Ty.mentionsAll [type]).all declared = true := by
  rw [Ty.mentionsAll, Ty.mentionsAll, List.append_nil]
  exact named

section

variable {declared : Mention → Bool}

theorem mentions_of_wires : {nodes : List LayoutNode} →
    (∀ node ∈ nodes, (Ty.mentionsAll node.wire).all declared = true) →
      (Ty.mentionsAll (LayoutNode.wires nodes)).all declared = true
  | [], _ => rfl
  | node :: rest, all => by
    show (Ty.mentionsAll (node.wire ++ LayoutNode.wires rest)).all declared = true
    rw [Ty.mentionsAll_append, List.all_append, Bool.and_eq_true]
    exact ⟨all node List.mem_cons_self,
      mentions_of_wires fun one member => all one (List.mem_cons_of_mem _ member)⟩

mutual

/-- What a checked step puts on the transcript mentions nothing that the step does not. -/
theorem wire_of_checkStep {allowed : Holders} {indices : Nat} : (step : Step) →
    {context : List Bound} → {node : LayoutNode} →
      checkStep d allowed indices step context = .ok node →
        step.mentions.all declared = true → (Ty.mentionsAll node.wire).all declared = true
  | .own _ _, _, _, passed, _ => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | .shared _, _, _, passed, _ => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | .perform .., _, _, passed, _ => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | .send .., _, _, passed, named => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    exact mentions_single named
  | .sendTo .., _, _, passed, _ => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | .sendOracle .., _, _, passed, named => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    exact mentions_single named
  | .coin .., _, _, passed, named => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    exact mentions_single named
  | .tell .., _, _, passed, _ => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rfl
  | .branch roles form subject results arms, context, _, passed, named => by
    rw [Step.mentions, List.all_append, Bool.and_eq_true] at named
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    dsimp only at passed
    split at passed
    next =>
      obtain ⟨_, _, passed⟩ := Check.of_bind passed
      obtain ⟨blocks, inside, passed⟩ := Check.of_bind passed
      have within := transcripts_of_checkArms arms inside named.2
      cases passed
      cases roles with
      | everyone => exact mentions_single (type := .variant _) within
      | roles => rfl
    next => nomatch passed
  | .loop bound carried over (.mk steps _), context, _, passed, named => by
    rw [Step.mentions, List.all_append, Bool.and_eq_true] at named
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨⟨nodes, last⟩, inside, passed⟩ := Check.of_bind passed
    have within := wires_of_checkSteps steps inside named.2
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    exact mentions_single (type := .sequence (.tuple _) _) (mentions_of_wires within)
  | .invoke protocol naturals roles claim witnesses output results transcript, context, _,
      passed, named => by
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    cases passed
    rw [Step.mentions, Ty.mentionsAll, Ty.mentionsAll, List.all_append, List.all_append,
      Bool.and_eq_true, Bool.and_eq_true] at named
    exact mentions_single named.2.1
termination_by structural step => step

theorem wires_of_checkSteps {allowed : Holders} {indices : Nat} : (steps : List Step) →
    {context : List Bound} → {result : List LayoutNode × List Bound} →
      checkSteps d allowed indices steps context = .ok result →
        (Step.mentionsAll steps).all declared = true →
          ∀ node ∈ result.1, (Ty.mentionsAll node.wire).all declared = true
  | [], _, _, passed, _ => by
    cases passed
    exact fun _ none => nomatch none
  | step :: rest, _, _, passed, named => by
    rw [Step.mentionsAll, List.all_append, Bool.and_eq_true] at named
    obtain ⟨_, first, passed⟩ := Check.of_bind passed
    obtain ⟨⟨_, _⟩, others, passed⟩ := Check.of_bind passed
    cases passed
    exact List.forall_mem_cons.mpr ⟨wire_of_checkStep step first named.1,
      wires_of_checkSteps rest others named.2⟩
termination_by structural steps => steps

theorem transcripts_of_checkArms {roles : Holders} {indices : Nat} {results : List Bound}
    {context : List Bound} : (arms : List Protocol) → {payloads : List (Option Ty)} →
      {blocks : List LayoutBlock} →
        checkArms d roles indices results context arms payloads = .ok blocks →
          (Protocol.mentionsAll arms).all declared = true →
            (Ty.mentionsAll (blocks.map LayoutBlock.transcript)).all declared = true
  | [], [], _, passed, _ => by
    cases passed
    rfl
  | [], _ :: _, _, passed, _ => nomatch passed
  | .mk .. :: _, [], _, passed, _ => nomatch passed
  | .mk steps _ :: rest, _ :: _, _, passed, named => by
    rw [Protocol.mentionsAll, List.all_append, Bool.and_eq_true] at named
    obtain ⟨⟨_, _⟩, inside, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, _, passed⟩ := Check.of_bind passed
    obtain ⟨_, others, passed⟩ := Check.of_bind passed
    cases passed
    rw [List.map_cons, Ty.mentionsAll, List.all_append, Bool.and_eq_true]
    exact ⟨mentions_of_wires (wires_of_checkSteps steps inside named.1),
      transcripts_of_checkArms rest others named.2⟩
termination_by structural arms => arms

end

end

/-! ## A typed description types with what it mentions -/

section

theorem place_over : ({ d with vocabulary := part } : Description).place = d.place.over part := rfl

variable (held : d.vocabulary.holds part = true)

include held

theorem scopes_over {indices : Nat} {type : Ty}
    (declared : type.mentions.all part.declaresMention = true) :
    (d.place.over part).scopes indices type = d.place.scopes indices type :=
  Vocabulary.forms_eq held declared

theorem scopesAll_over {indices : Nat} {types : List Ty}
    (declared : (Ty.mentionsAll types).all part.declaresMention = true) :
    types.all ((d.place.over part).scopes indices) = types.all (d.place.scopes indices) :=
  Vocabulary.formsAll_eq held declared

theorem action_over {indices : Nat} {context : List Bound} {readers : Holders}
    {effects : Interface} {task : Action}
    (declared : task.mentions.all part.declaresMention = true) :
    action { d with vocabulary := part } indices context readers effects task =
      action d indices context readers effects task := by
  cases task with
  | compute type value =>
    rw [Action.mentions, List.all_append, Bool.and_eq_true] at declared
    unfold action
    dsimp only
    rw [place_over, scopes_over held declared.1,
      Place.checkExpression_over (place := d.place) held value declared.2]
  | call type slot naturals arguments =>
    unfold action
    dsimp only
    rw [place_over, scopes_over held declared]
    rfl

theorem enterLoop_over {indices : Nat} {context : List Bound} {bound : Size}
    {carried : List Carried} {over : List Nat}
    (declared : (Ty.mentionsAll (carried.map (·.type))).all part.declaresMention = true) :
    enterLoop { d with vocabulary := part } indices context bound carried over =
      enterLoop d indices context bound carried over := by
  unfold enterLoop
  rw [place_over, Check.forM_congr (items := carried) fun value member => by
    rw [scopes_over held (Ty.mentions_of_all declared _ (List.mem_map_of_mem member))]]
  rfl

theorem invoke_over {indices : Nat} {context : List Bound} {protocol : Nat}
    {naturals : List Size} {players : List Nat} {claim : Nat} {witnesses : List Nat} {output : Ty}
    {results : List Ty} {transcript : Ty}
    (declared : (Ty.mentionsAll (output :: transcript :: results)).all part.declaresMention =
      true) :
    invoke { d with vocabulary := part } indices context protocol naturals players claim witnesses
        output results transcript =
      invoke d indices context protocol naturals players claim witnesses output results
        transcript := by
  unfold invoke
  dsimp only
  rw [place_over, scopesAll_over held declared]
  rfl

end

mutual

/-- The layout of a step is one with a vocabulary and with a part of it that declares what the step
mentions. -/
theorem checkStep_over (held : d.vocabulary.holds part = true) {allowed : Holders}
    {indices : Nat} : (step : Step) → {context : List Bound} →
      step.mentions.all part.declaresMention = true →
      checkStep { d with vocabulary := part } allowed indices step context =
        checkStep d allowed indices step context
  | .own role task, context, declared => by
    unfold checkStep
    simp only [action_over held (task := task) declared]
    rfl
  | .shared task, context, declared => by
    unfold checkStep
    simp only [action_over held (task := task) declared]
    rfl
  | .perform role type key statics arguments, context, declared => by
    rw [Step.mentions, List.cons_append, List.all_cons, List.all_append, Bool.and_eq_true,
      Bool.and_eq_true, Vocabulary.declaresMention_mention] at declared
    unfold checkStep
    simp only [place_over, scopes_over held declared.2.1,
      Place.checkOp_over (place := d.place) held declared.1 declared.2.2]
    rfl
  | .send sender type value, context, declared => by
    unfold checkStep
    simp only [place_over,
      Place.checkOp_over (place := d.place) (key := Core.send.key) (statics := ⟨[], [type]⟩) held
        rfl (mentions_single declared)]
    rfl
  | .sendTo sender receiver type value, context, declared => by
    unfold checkStep
    simp only [place_over,
      Place.checkOp_over (place := d.place) (key := Core.sendTo.key)
        (statics := ⟨[.literal sender, .literal receiver], [type]⟩) held rfl
        (mentions_single declared)]
    rfl
  | .sendOracle sender kind statics payload, context, declared => by
    have named := declared
    rw [Step.mentions, List.all_cons, Bool.and_eq_true] at named
    have performed : part.declaresOperation (.ofKind kind .send) = true :=
      (part.declaresMention_mention _).symm.trans named.1
    unfold checkStep
    simp only [place_over,
      scopes_over held (type := .handle kind statics.naturals statics.families) declared,
      Place.checkOp_over (place := d.place) (key := .ofKind kind .send) (statics := statics) held
        performed named.2]
    rfl
  | .coin verifier type, context, declared => by
    unfold checkStep
    simp only [place_over, scopes_over held (type := type) declared,
      Place.checkOp_over (place := d.place) (key := Core.coin.key) (statics := ⟨[], [type]⟩) held
        rfl (mentions_single declared)]
    rfl
  | .tell check naturals arguments, context, declared => rfl
  | .branch roles form subject results arms, context, declared => by
    rw [Step.mentions, List.all_append, Bool.and_eq_true] at declared
    unfold checkStep
    rw [place_over, show (results.all fun bound => (d.place.over part).scopes indices bound.type) =
        results.all fun bound => d.place.scopes indices bound.type from
      Check.all_congr fun bound member => scopes_over held
        (Ty.mentions_of_all declared.1 _ (List.mem_map_of_mem member))]
    simp only [checkArms_over held arms declared.2]
    rfl
  | .loop bound carried over (.mk steps positions), context, declared => by
    rw [Step.mentions, List.all_append, Bool.and_eq_true] at declared
    unfold checkStep
    rw [enterLoop_over held declared.1]
    refine congrArg (within d .everyone allowed >>= ·) (funext fun _ => ?_)
    refine congrArg (enterLoop d indices context bound carried over >>= ·) (funext fun inner => ?_)
    rw [checkSteps_over held steps declared.2]
    cases inside : checkSteps d .everyone (indices + 2) steps inner with
    | error => rfl
    | ok result =>
      refine congrArg (demand _ _ >>= ·) (funext fun _ => congrArg (demand _ _ >>= ·)
        (funext fun _ => congrArg (demand · _ >>= _) ?_))
      exact scopes_over held (type := .tuple (LayoutNode.wires result.1))
        (mentions_of_wires (wires_of_checkSteps steps inside declared.2))
  | .invoke protocol naturals roles claim witnesses output results transcript, context,
      declared => by
    unfold checkStep
    rw [invoke_over held declared]
    rfl
termination_by structural step => step

theorem checkSteps_over (held : d.vocabulary.holds part = true) {allowed : Holders}
    {indices : Nat} : (steps : List Step) → {context : List Bound} →
      (Step.mentionsAll steps).all part.declaresMention = true →
      checkSteps { d with vocabulary := part } allowed indices steps context =
        checkSteps d allowed indices steps context
  | [], _, _ => rfl
  | step :: rest, context, declared => by
    rw [Step.mentionsAll, List.all_append, Bool.and_eq_true] at declared
    unfold checkSteps
    rw [checkStep_over held step declared.1]
    simp only [checkSteps_over held rest declared.2]
termination_by structural steps => steps

theorem checkArms_over (held : d.vocabulary.holds part = true) {roles : Holders}
    {indices : Nat} {results : List Bound} {context : List Bound} :
      (arms : List Protocol) → {payloads : List (Option Ty)} →
      (Protocol.mentionsAll arms).all part.declaresMention = true →
        checkArms { d with vocabulary := part } roles indices results context arms payloads =
          checkArms d roles indices results context arms payloads
  | [], [], _ | [], _ :: _, _ | .mk .. :: _, [], _ => rfl
  | .mk steps _ :: rest, _ :: _, declared => by
    rw [Protocol.mentionsAll, List.all_append, Bool.and_eq_true] at declared
    unfold checkArms
    dsimp only
    rw [checkSteps_over held steps declared.1]
    simp only [checkArms_over held rest declared.2]
termination_by structural arms => arms

end

end Joint

theorem DescriptionSignature.scoped_over {whole part : Vocabulary}
    (held : whole.holds part = true) {families : List FamilySignature}
    {bounds : List InterfaceBound} {signature : DescriptionSignature}
    (declared : signature.mentions.all part.declaresMention = true) :
    signature.scoped part families bounds = signature.scoped whole families bounds := by
  rw [DescriptionSignature.mentions, List.all_append, List.all_append, Bool.and_eq_true,
    Bool.and_eq_true, List.all_flatMap] at declared
  obtain ⟨⟨types, roles⟩, decision⟩ := declared
  have role : ∀ role ∈ signature.roles, role.mentions.all part.declaresMention = true :=
    fun role member => List.all_eq_true.mp roles role member
  have witnesses : (Ty.mentionsAll (signature.roles.flatMap fun role =>
      [role.witness, role.result])).all part.declaresMention = true := by
    rw [Ty.mentionsAll_flatMap, List.all_flatMap, List.all_eq_true]
    intro one member
    have declared := role one member
    rw [Role.mentions, List.all_append, List.all_append, Bool.and_eq_true,
      Bool.and_eq_true] at declared
    exact declared.1.1
  unfold DescriptionSignature.scoped
  rw [List.all_append, List.all_append, Vocabulary.formsAll_eq held types,
    Vocabulary.formsAll_eq held witnesses, Interface.scoped_over held decision]
  refine congrArg (_ && ·) (Check.all_congr fun one member => ?_)
  have declared := role one member
  rw [Role.mentions, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true,
    Announcement.mentions_of_keys, part.declaresMention_all] at declared
  rw [Interface.scoped_over held declared.1.2, Vocabulary.declaresOperation_eq held declared.2]

/-- What the signature of a description lists is declared where what it mentions is. -/
theorem DescriptionSignature.listed_declared {part : Vocabulary}
    {signature : DescriptionSignature}
    (declared : signature.mentions.all part.declaresMention = true) :
    signature.listed.all part.declaresOperation = true := by
  rw [DescriptionSignature.mentions, List.all_append, List.all_append, Bool.and_eq_true,
    Bool.and_eq_true, List.all_flatMap, Interface.mentions, part.declaresMention_all] at declared
  rw [DescriptionSignature.listed, List.all_append, Bool.and_eq_true, List.all_flatMap]
  refine ⟨declared.2, List.all_eq_true.mpr fun role member => ?_⟩
  have records := List.all_eq_true.mp declared.1.2 role member
  rw [Role.mentions, List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true,
    Announcement.mentions_of_keys, Interface.mentions, part.declaresMention_all,
    part.declaresMention_all] at records
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨records.1.2, records.2⟩

/-- **What typing asks of the vocabulary in a description**: a description that types, types with a
vocabulary that its own holds exactly where that vocabulary passes the check of vocabularies and
declares what the description mentions. -/
theorem Description.typed_iff {description : Description} {part : Vocabulary}
    (typed : description.typed = .ok ()) (held : description.vocabulary.holds part = true) :
    ({ description with vocabulary := part } : Description).typed = .ok () ↔
      part.check = .ok () ∧ description.mentions.all part.declaresMention = true := by
  constructor
  · exact fun types => ⟨Description.vocabulary_checked types, Description.mentions_declared types⟩
  · rintro ⟨well, declared⟩
    rw [Description.mentions, List.all_append, List.all_append, List.all_append, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Header.mentions, List.all_append, Bool.and_eq_true,
      List.all_flatMap, List.all_flatMap, List.all_flatMap] at declared
    obtain ⟨⟨⟨⟨slots, _⟩, signature⟩, protocols⟩, body⟩ := declared
    have rules : ({ description with vocabulary := part } : Description).headerRules =
        description.headerRules := by
      unfold Description.headerRules
      dsimp only
      rw [DescriptionSignature.scoped_over held signature,
        Check.all_congr fun callee member => DescriptionSignature.scoped_over held
          (List.all_eq_true.mp protocols callee member),
        Check.all_congr fun slot member => Signature.scoped_over held
          (List.all_eq_true.mp slots slot member),
        Vocabulary.refusal_over held (DescriptionSignature.listed_declared signature),
        Vocabulary.refusal_over held (List.all_flatMap.trans (List.all_eq_true.mpr
          fun callee member => DescriptionSignature.listed_declared
            (List.all_eq_true.mp protocols callee member))),
        Vocabulary.refusal_over held (List.all_flatMap.trans (List.all_eq_true.mpr
          fun slot member => Signature.keys_declared (List.all_eq_true.mp slots slot member)))]
    have same : ({ description with vocabulary := part } : Description).layout =
        description.layout := by
      unfold Description.layout
      rw [rules, show ({ description with vocabulary := part } : Description).vocabulary.check =
        description.vocabulary.check from well.trans (Description.vocabulary_checked typed).symm]
      obtain ⟨header, signature, protocols, ⟨steps, positions⟩⟩ := description
      simp only [Joint.checkSteps_over held steps body]
    exact (congrArg (·.map fun _ => ()) same).trans typed

end

end Quod.Datum
