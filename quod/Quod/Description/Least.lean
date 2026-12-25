module

public import Quod.Datum.Least
public import Quod.Description.Role

/-!
# The least vocabulary of a description

A description holds the declarations of what it mentions, as a definition does, and its least
vocabulary is computed in the same way (`Quod.Datum.Least`): what its header, its signature, the
signatures of the protocols that it calls and its steps mention, and what these declarations
mention in turn. A description with its least vocabulary is `Description.least`, and a linked
description with the least vocabulary at every item of the tree `ResolvedDescription.least`. A
description that types does not type without any one declaration of its least vocabulary
(`Quod.Description.Check.Least`).

The programs of a description hold its vocabulary, so those of the least one hold another. They
are the same but for the vocabularies in their headers, at every request at which both
descriptions have one (`ResolvedDescription.bare_emit`): typing reads a vocabulary to refuse, and
the layout that it returns, which code is generated from, holds nothing of it
(`Description.layout_agrees`). So the programs have one meaning
(`Demonstrandum.meaning_program_least`).
-/

namespace Quod.Datum

@[expose] public section

/-! ## What a description mentions -/

/-- What an announcement mentions: the operation that it names, if it names one. -/
def Announcement.mentions : Announcement → List Mention
  | .fixed key => [key.mention]
  | .sends _ => []

/-- What the record of a role mentions. -/
def Role.mentions (role : Role) : List Mention :=
  Ty.mentionsAll [role.witness, role.result] ++ role.own.mentions ++
    role.says.flatMap Announcement.mentions

/-- What the signature of a description mentions. -/
def DescriptionSignature.mentions (signature : DescriptionSignature) : List Mention :=
  Ty.mentionsAll [signature.claim, signature.output, signature.transcript] ++
    signature.roles.flatMap Role.mentions ++ signature.decisionInterface.mentions

/-- What an action mentions. -/
def Action.mentions : Action → List Mention
  | .compute type value => type.mentions ++ value.mentions
  | .call type _ _ _ => type.mentions

mutual

/-- What a step mentions, in the blocks inside it too. -/
def Step.mentions : Step → List Mention
  | .own _ action | .shared action => action.mentions
  | .perform _ type key statics _ => key.mention :: type.mentions ++ statics.mentions
  | .send _ type _ | .sendTo _ _ type _ | .coin _ type => type.mentions
  | .sendOracle _ kind statics _ => .kind kind :: statics.mentions
  | .tell _ _ _ => []
  | .branch _ _ _ results arms =>
    Ty.mentionsAll (results.map (·.type)) ++ Protocol.mentionsAll arms
  | .loop _ carried _ body => Ty.mentionsAll (carried.map (·.type)) ++ body.mentions
  | .invoke _ _ _ _ _ output results transcript =>
    Ty.mentionsAll (output :: transcript :: results)
termination_by structural step => step

/-- What a block mentions. -/
def Protocol.mentions : Protocol → List Mention
  | .mk steps _ => Step.mentionsAll steps
termination_by structural protocol => protocol

/-- What steps mention. -/
def Step.mentionsAll : List Step → List Mention
  | [] => []
  | step :: rest => step.mentions ++ Step.mentionsAll rest
termination_by structural steps => steps

/-- What blocks mention. -/
def Protocol.mentionsAll : List Protocol → List Mention
  | [] => []
  | protocol :: rest => protocol.mentions ++ Protocol.mentionsAll rest
termination_by structural protocols => protocols

end

/-- What a description mentions. -/
def Description.mentions (description : Description) : List Mention :=
  description.toHeader.mentions ++ description.signature.mentions ++
    description.protocols.flatMap DescriptionSignature.mentions ++ description.body.mentions

/-- A description with its least vocabulary. -/
def Description.least (description : Description) : Description :=
  { description with vocabulary := description.vocabulary.mentioned description.mentions }

/-! ## A linked description -/

mutual

/-- A linked description with another vocabulary in the header of every description, definition
and package of the tree, each computed from the item. -/
def ResolvedDescription.mapVocabulary (ofDescription : Description → Vocabulary)
    (ofDef : Def → Vocabulary) (ofPackage : Package → Vocabulary) :
    ResolvedDescription → ResolvedDescription
  | .mk source naturals families interfaces slots packages protocols =>
    .mk { source with vocabulary := ofDescription source } naturals families interfaces
      (mapVocabularyAll ofDef ofPackage slots) (mapVocabularyPackages ofDef ofPackage packages)
      (mapVocabularyProtocols ofDescription ofDef ofPackage protocols)

/-- The fillers of protocol slots with another vocabulary in every header. -/
def mapVocabularyProtocols (ofDescription : Description → Vocabulary)
    (ofDef : Def → Vocabulary) (ofPackage : Package → Vocabulary) :
    List (ResolvedDescription × List Size) → List (ResolvedDescription × List Size)
  | [] => []
  | (filler, leading) :: rest =>
    (filler.mapVocabulary ofDescription ofDef ofPackage, leading) ::
      mapVocabularyProtocols ofDescription ofDef ofPackage rest

end

/-- **A linked description with the least vocabulary** at every item of the tree. -/
def ResolvedDescription.least : ResolvedDescription → ResolvedDescription :=
  ResolvedDescription.mapVocabulary (·.least.vocabulary) (·.least.vocabulary)
    (·.least.vocabulary)

/-- **A linked description with no declaration in any header.** Two that are the same here differ in
the vocabularies of their headers and in nothing else. -/
def ResolvedDescription.bare : ResolvedDescription → ResolvedDescription :=
  ResolvedDescription.mapVocabulary (fun _ => .none) (fun _ => .none) (fun _ => .none)

/-! ## The layout holds nothing of the vocabulary -/

/-- Whether the results of two computations that may refuse are related where both have one. -/
def Agree {ε α β : Type} (related : α → β → Prop) (first : Except ε α) (second : Except ε β) :
    Prop :=
  ∀ one other, first = .ok one → second = .ok other → related one other

namespace Agree

variable {ε α β γ δ : Type}

theorem refl (result : Except ε α) : Agree Eq result result :=
  fun _ _ first second => Except.ok.inj (first.symm.trans second)

theorem pure {related : α → β → Prop} {one : α} {other : β} (holds : related one other) :
    Agree (ε := ε) related (.ok one) (.ok other) := by
  intro _ _ first second
  cases first
  cases second
  exact holds

/-- A computation that refuses agrees with every one. -/
theorem refused {related : α → β → Prop} {why : ε} {second : Except ε β} :
    Agree related (.error why) second := fun _ _ first _ => nomatch first

/-- Refusals that are read otherwise change no result. -/
theorem mapError {η : Type} {related : α → β → Prop} {first : Except ε α} {second : Except ε β}
    {read : ε → η} (agree : Agree related first second) :
    Agree related (first.mapError read) (second.mapError read) := by
  intro one other left right
  cases first with
  | error => nomatch left
  | ok value =>
    cases second with
    | error => nomatch right
    | ok value' =>
      cases left
      cases right
      exact agree _ _ rfl rfl

/-- Two results that are related, and then two computations that agree on them. -/
theorem chain {related : α → β → Prop} {after : γ → δ → Prop} {first : Except ε α}
    {second : Except ε β} {next : α → Except ε γ} {next' : β → Except ε δ}
    (agree : Agree related first second)
    (rest : ∀ one other, related one other → Agree after (next one) (next' other)) :
    Agree after (first >>= next) (second >>= next') := by
  intro one other left right
  cases first with
  | error => nomatch left
  | ok value =>
    cases second with
    | error => nomatch right
    | ok value' => exact rest value value' (agree value value' rfl rfl) one other left right

/-- One result, and then two computations that agree on it. -/
theorem bind {after : γ → δ → Prop} {first second : Except ε α} {next : α → Except ε γ}
    {next' : α → Except ε δ} (agree : Agree Eq first second)
    (rest : ∀ value, Agree after (next value) (next' value)) :
    Agree after (first >>= next) (second >>= next') :=
  agree.chain fun value _ same => same ▸ rest value

/-- Two checks, which give nothing to agree on, and then two computations that agree. -/
theorem after {after : γ → δ → Prop} {first second : Except ε Unit} {next : Unit → Except ε γ}
    {next' : Unit → Except ε δ} (rest : Agree after (next ()) (next' ())) :
    Agree after (first >>= next) (second >>= next') :=
  bind (fun _ _ _ _ => rfl) fun _ => rest

end Agree

namespace Joint

variable (d : Description) (v : Vocabulary)

theorem action_agrees (indices : Nat) (context : List Bound) (readers : Holders)
    (effects : Interface) (task : Action) :
    Agree Eq (action d indices context readers effects task)
      (action { d with vocabulary := v } indices context readers effects task) := by
  cases task with
  | compute type value =>
    exact .bind (.refl _) fun _ => .after (.after (.refl _))
  | call type slot naturals arguments =>
    exact .after (.after (.after (.refl _)))

theorem invoke_agrees (indices : Nat) (context : List Bound) (protocol : Nat)
    (naturals : List Size) (players : List Nat) (claim : Nat) (witnesses : List Nat) (output : Ty)
    (results : List Ty) (transcript : Ty) :
    Agree Eq (invoke d indices context protocol naturals players claim witnesses output results
        transcript)
      (invoke { d with vocabulary := v } indices context protocol naturals players claim witnesses
        output results transcript) := by
  unfold invoke
  dsimp only
  cases d.protocols[protocol]? with
  | none => exact .refl _
  | some callee =>
    exact .after (.bind (.refl _) fun _ => .after (.after (.after (.after (.after (.after
      (.after (.after (.refl _)))))))))

theorem enterLoop_agrees (indices : Nat) (context : List Bound) (bound : Size)
    (carried : List Carried) (over : List Nat) :
    Agree Eq (enterLoop d indices context bound carried over)
      (enterLoop { d with vocabulary := v } indices context bound carried over) :=
  .after (.after (.bind (.refl _) fun _ => .refl _))

mutual

/-- The node of a step holds nothing of the vocabulary. -/
theorem checkStep_agrees (allowed : Holders) (indices : Nat) :
    (step : Step) → (context : List Bound) →
      Agree Eq (checkStep d allowed indices step context)
        (checkStep { d with vocabulary := v } allowed indices step context)
  | .own role task, context =>
    .after (.bind (.refl _) fun _ => .bind (action_agrees d v _ _ _ _ _) fun _ => .refl _)
  | .perform .., _ =>
    .after (.bind (.refl _) fun _ => .after (.after (.after (.after (.refl _)))))
  | .shared task, _ => .after (.bind (action_agrees d v _ _ _ _ _) fun _ => .refl _)
  | .send .., _ => .after (.bind (.refl _) fun _ => .after (.after (.refl _)))
  | .sendTo .., _ =>
    .after (.bind (.refl _) fun _ => .after (.after (.after (.after (.refl _)))))
  | .sendOracle .., _ => .after (.bind (.refl _) fun _ => .after (.after (.after (.refl _))))
  | .coin .., _ => .after (.bind (.refl _) fun _ => .after (.after (.refl _)))
  | .tell .., _ => .after (.after (.after (.refl _)))
  | .branch roles form subject results arms, context =>
    .after (.after (.after (.after (by
      cases (context[subject]?).bind (form.payloads ·.type arms.length) with
      | none => exact .refl _
      | some payloads =>
        exact .bind (.refl _) fun payloads =>
          .bind (checkArms_agrees roles indices results context arms payloads) fun _ => .refl _))))
  | .loop bound carried over (.mk steps _), context =>
    .after (.bind (enterLoop_agrees d v _ _ _ _ _) fun inner =>
      .bind (checkSteps_agrees .everyone (indices + 2) steps inner) fun _ =>
        .after (.after (.after (.refl _))))
  | .invoke .., _ => .after (.bind (invoke_agrees d v _ _ _ _ _ _ _ _ _ _) fun _ => .refl _)
termination_by structural step => step

theorem checkSteps_agrees (allowed : Holders) (indices : Nat) :
    (steps : List Step) → (context : List Bound) →
      Agree Eq (checkSteps d allowed indices steps context)
        (checkSteps { d with vocabulary := v } allowed indices steps context)
  | [], _ => .refl _
  | step :: rest, context =>
    .bind (checkStep_agrees allowed indices step context) fun _ =>
      .bind (checkSteps_agrees allowed indices rest _) fun _ => .refl _
termination_by structural steps => steps

theorem checkArms_agrees (roles : Holders) (indices : Nat) (results : List Bound)
    (context : List Bound) : (arms : List Protocol) → (payloads : List (Option Ty)) →
      Agree Eq (checkArms d roles indices results context arms payloads)
        (checkArms { d with vocabulary := v } roles indices results context arms payloads)
  | [], [] => .refl _
  | .mk steps _ :: rest, _ :: payloads =>
    .bind (checkSteps_agrees roles indices steps _) fun _ => .after (.after
      (.bind (checkArms_agrees roles indices results context rest payloads) fun _ => .refl _))
  | [], _ :: _ | .mk .. :: _, [] => .refl _
termination_by structural arms => arms

end

end Joint

/-- **The layout of a description holds nothing of its vocabulary**: under two vocabularies at
which typing returns one, it returns the same. -/
theorem Description.layout_agrees (d : Description) (v : Vocabulary) :
    Agree Eq d.layout { d with vocabulary := v }.layout := by
  refine .after (.after ?_)
  obtain ⟨_, _, _, steps, positions⟩ := d
  exact .bind (Joint.checkSteps_agrees _ v _ _ _ _) fun _ => by
    cases positions with
    | nil => exact .refl _
    | cons => exact .after (.after (.after (.after (.refl _))))

/-! ## The programs of a description under other vocabularies -/

/-- The code that a description gives at a request holds the description's vocabulary, and beside
it nothing of it; the calls hold nothing of it. -/
theorem Request.generate_agrees (request : Request) (d : Description) (v : Vocabulary) :
    Agree (fun one other => other = { one with code := { one.code with vocabulary := v } })
      (request.generate d) (request.generate { d with vocabulary := v }) :=
  .bind (.mapError (d.layout_agrees v)) fun _ => .bind (.refl _) fun _ => .bind (.refl _) fun _ =>
    .pure rfl

section

variable (ofDescription : Description → Vocabulary) (ofDef : Def → Vocabulary)
  (ofPackage : Package → Vocabulary)

/-- The fillers that calls get from two lists of children differ in the vocabularies of headers
alone where those of each call do. -/
theorem bind_agrees {children others : List (ProtocolView × List Size)}
    (each : ∀ call : ProjectedCall, Agree (fun one other =>
      one.1.bare = other.1.bare ∧ one.2 = other.2) (call.bind children) (call.bind others)) :
    (calls : List ProjectedCall) → Agree (fun one other => bareAll one = bareAll other)
      (calls.mapM (ProjectedCall.bind children)) (calls.mapM (ProjectedCall.bind others))
  | [] => .pure rfl
  | call :: rest => by
    rw [List.mapM_cons, List.mapM_cons]
    exact .chain (each call) fun one other same =>
      .chain (bind_agrees each rest) fun after after' sameAfter => .pure (by
        obtain ⟨one, leading⟩ := one
        obtain ⟨other, leading'⟩ := other
        cases same.2
        show (one.bare, leading) :: bareAll after = (other.bare, leading) :: bareAll after'
        rw [same.1, sameAfter])

mutual

/-- **The programs of a linked description under other vocabularies are the same but for the
vocabularies in their headers**, at every request at which both descriptions have one. -/
theorem ResolvedDescription.bare_emit : (d : ResolvedDescription) → (request : Request) →
    Agree (fun one other => one.bare = other.bare) (d.emit request)
      ((d.mapVocabulary ofDescription ofDef ofPackage).emit request)
  | .mk source naturals families interfaces slots packages protocols, request =>
    .chain (request.generate_agrees source (ofDescription source)) fun one other same =>
      same ▸ .chain (bind_agrees (fun call =>
        protocolViews_agree protocols call.site.protocol call.site.protocol call.request) _)
          fun calls calls' sameCalls => .pure (by
            rw [Resolved.bare_mk, Resolved.bare_mk, bareAll_append, bareAll_append, sameCalls,
              bareAll_mapVocabularyAll, barePackages_mapVocabularyPackages])
termination_by structural d => d

theorem protocolViews_agree : (protocols : List (ResolvedDescription × List Size)) →
    (position asked : Nat) → (request : Request) →
      Agree (fun (one other : Resolved × List Size) => one.1.bare = other.1.bare ∧ one.2 = other.2)
        (do
          let some (emit, leading) := (protocolViews protocols)[position]? | throw (.call asked)
          return (← emit request, leading))
        (do
          let some (emit, leading) := (protocolViews
            (mapVocabularyProtocols ofDescription ofDef ofPackage protocols))[position]? |
              throw (.call asked)
          return (← emit request, leading))
  | [], _, _, _ => .refused
  | (child, _) :: _, 0, _, request =>
    .chain (child.bare_emit request) fun _ _ same => .pure ⟨same, rfl⟩
  | _ :: rest, position + 1, asked, request => protocolViews_agree rest position asked request
termination_by structural protocols => protocols

end

end

end

end Quod.Datum
