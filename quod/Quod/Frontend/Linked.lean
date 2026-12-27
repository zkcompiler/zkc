module

public import Quod.Datum.Check.Code
public import Quod.Description.Least
public import Quod.Description.Linked
public import Quod.Frontend.Type

/-!
# Code with what it calls

The code of a declaration speaks of what it calls by the number of a slot, and the declaration
keeps the name of the definition that fills each slot (`Definition.calls`). Where the file gives
the code of all of them, the declaration has its code in hand: the code with what fills its slots,
and with what fills theirs.

The code in hand is made of that of the declarations before, which has passed the check of code in
hand. So what is asked of it here is that the parts fit (`joins`), and it passes the check whole
(`Environment.inHand_of_link`): `Resolved.checked`, in the vocabulary of the text. Each item of it
declares what it mentions and nothing else (`Resolved.least`).

A description speaks in the same way of the definitions and of the protocols that it calls
(`ProtocolDefinition.slots`, `ProtocolDefinition.calls`), and in hand it passes
`ResolvedDescription.checked` (`Environment.checked_of_linkProtocol`), and each item of it declares
what it mentions and nothing else (`ResolvedDescription.least`).
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- What fills the slots of code: the definitions of these names in hand, where all of them are. -/
def Environment.fillers (environment : Environment) :
    List Key → Option (List (Resolved × List Size))
  | [] => some []
  | name :: rest =>
    match (environment.definitions.find? (·.name = name)).bind (·.linked),
        environment.fillers rest with
    | some code, some others => some ((code, []) :: others)
    | _, _ => none

/-- Whether code and what fills its slots fit, and the code itself makes no handle. -/
def joins (vocabulary : Vocabulary) (code : Def) (slots : List (Resolved × List Size)) : Bool :=
  vocabulary.holds code.vocabulary && code.toHeader.fits vocabulary 0 [] [] slots [] &&
    code.body.makesNoHandle

/-- Code with what it calls, where the file gives the code of all of that. -/
def Environment.link (environment : Environment) (position : Position) (code : Def)
    (calls : List Key) : Except Refusal (Option Resolved) :=
  match environment.fillers calls with
  | none => .ok none
  | some slots =>
    if joins environment.vocabulary code slots then .ok (some (.mk code 0 [] [] slots []))
    else refuse position (.check (.type "what is called"))

/-- What fills a slot, where code that the text writes in place declares what it mentions and
nothing else. -/
def Called.least : Called → Called
  | .named name => .named name
  | .made code calls => .made code.least calls

/-- Whether code that the text writes in place has passed the check of code. -/
def Called.passes : Called → Bool
  | .named _ => true
  | .made code _ => passed code.check

/-- What fills the slots of a description, where the file gives the code of all of it. -/
def Environment.slotFillers (environment : Environment) (position : Position) :
    List Called → Except Refusal (Option (List (Resolved × List Size)))
  | [] => .ok (some [])
  | first :: rest =>
    let here : Except Refusal (Option Resolved) := match first with
      | .named name =>
        .ok ((environment.definitions.find? (·.name = name)).bind (·.linked))
      | .made code calls => environment.link position code calls
    match here, environment.slotFillers position rest with
    | .ok (some code), .ok (some others) => .ok (some ((code, []) :: others))
    | .ok _, .ok _ => .ok none
    | .error refusal, _ | _, .error refusal => .error refusal

/-- The protocols of these names in hand, where all of them are. -/
def Environment.protocolFillers (environment : Environment) :
    List Key → Option (List (ResolvedDescription × List Size))
  | [] => some []
  | name :: rest =>
    match (environment.protocols.find? (·.name = name)).bind (·.linked),
        environment.protocolFillers rest with
    | some code, some others => some ((code, []) :: others)
    | _, _ => none

/-- Whether a description and what it calls fit. -/
def joinsProtocols (vocabulary : Vocabulary) (code : Description)
    (slots : List (Resolved × List Size)) (protocols : List (ResolvedDescription × List Size)) :
    Bool :=
  vocabulary.holds code.vocabulary && code.fits vocabulary 0 [] [] slots [] protocols

/-- A description with what it calls, where the file gives the code of all of that. -/
def Environment.linkProtocol (environment : Environment) (position : Position)
    (code : Description) (slots : List Called) (calls : List Key) :
    Except Refusal (Option ResolvedDescription) :=
  match environment.slotFillers position slots, environment.protocolFillers calls with
  | .error refusal, _ => .error refusal
  | .ok (some slots), some protocols =>
    if joinsProtocols environment.vocabulary code slots protocols then
      .ok (some (.mk code 0 [] [] slots [] protocols))
    else refuse position (.check (.type "what is called"))
  | .ok _, _ => .ok none

/-! ## Code in hand is checked -/

/-- The fillers of slots with the least vocabulary at every item. -/
abbrev leastAll : List (Resolved × List Size) → List (Resolved × List Size) :=
  mapVocabularyAll (·.least.vocabulary) (·.least.vocabulary)

/-- The fillers of protocol slots with the least vocabulary at every item. -/
abbrev leastProtocols : List (ResolvedDescription × List Size) →
    List (ResolvedDescription × List Size) :=
  mapVocabularyProtocols (·.least.vocabulary) (·.least.vocabulary) (·.least.vocabulary)

/-- What holds of code in hand: it passes the check of code in hand in a vocabulary, no code in its
reach makes a handle, and each of its items declares what the item mentions and nothing else. -/
structure InHand (vocabulary : Vocabulary) (whole : Resolved) : Prop where
  checked : whole.checked vocabulary = true
  makesNoHandle : whole.makesNoHandle = true
  least : whole.least = whole

/-- What holds of the definitions of a file in a vocabulary. -/
structure Definition.Checked (vocabulary : Vocabulary) (definition : Definition) : Prop where
  /-- The code that the file gives has passed the check of code. -/
  code : ∀ code, definition.code = some code → code.check = .ok ()
  /-- It declares what it mentions and nothing else. -/
  least : ∀ code, definition.code = some code → code.least = code
  /-- The code in hand is that code, with what fills its slots. -/
  source : ∀ whole, definition.linked = some whole → definition.code = some whole.source
  linked : ∀ whole, definition.linked = some whole → InHand vocabulary whole

theorem Environment.fillers_checked {environment : Environment}
    (before : ∀ definition ∈ environment.definitions,
      definition.Checked environment.vocabulary) :
    ∀ {calls : List Key} {slots : List (Resolved × List Size)},
      environment.fillers calls = some slots →
        checkedAll environment.vocabulary false slots = true ∧
          fillersMakeNoHandle slots = true ∧ leastAll slots = slots
  | [], _, found => by cases found; exact ⟨rfl, rfl, rfl⟩
  | name :: rest, slots, found => by
    unfold Environment.fillers at found
    split at found
    next whole others first second =>
      cases found
      obtain ⟨definition, named, given⟩ := Option.bind_eq_some_iff.mp first
      have here := (before definition (List.mem_of_find?_eq_some named)).linked whole given
      obtain ⟨checked, plain, least⟩ := Environment.fillers_checked before second
      refine ⟨?_, ?_, ?_⟩
      · simp only [checkedAll, here.checked, checked, Bool.and_self]
      · simp only [fillersMakeNoHandle, here.makesNoHandle, plain, Bool.and_self]
      · show (whole.least, []) :: leastAll others = _
        rw [here.least, least]
    next => nomatch found

/-- **Code that has passed its check is in hand with what it calls**, where that is linked. -/
theorem Environment.inHand_of_link {environment : Environment} {position : Position} {code : Def}
    {calls : List Key} {linked : Option Resolved} (passes : code.check = .ok ())
    (least : code.least = code)
    (before : ∀ definition ∈ environment.definitions,
      definition.Checked environment.vocabulary)
    (accepted : environment.link position code calls = .ok linked) :
    ∀ whole, linked = some whole →
      whole.source = code ∧ InHand environment.vocabulary whole := by
  intro whole same
  unfold Environment.link at accepted
  split at accepted
  · cases accepted; nomatch same
  next slots found =>
    split at accepted
    next fits =>
      cases accepted
      cases same
      obtain ⟨checked, plain, others⟩ := Environment.fillers_checked before found
      simp only [joins, Bool.and_eq_true] at fits
      refine ⟨rfl, ⟨?_, ?_, ?_⟩⟩
      · simp only [Resolved.checked, checkedPackages, passed, passes, checked, fits.1.1,
          fits.1.2, Bool.and_self]
      · simp only [Resolved.makesNoHandle, packagesMakeNoHandle, plain, fits.2, Bool.and_self]
      · show Resolved.mk code.least 0 [] [] (leastAll slots) [] = _
        rw [least, others]
    next => nomatch accepted

/-- What holds of a description in hand: it passes the check of a description in hand in a
vocabulary, and each of its items declares what the item mentions and nothing else. -/
structure ProtocolInHand (vocabulary : Vocabulary) (whole : ResolvedDescription) : Prop where
  checked : whole.checked vocabulary = true
  least : whole.least = whole

/-- What holds of the protocols of a file in a vocabulary. -/
structure ProtocolDefinition.Checked (vocabulary : Vocabulary) (protocol : ProtocolDefinition) :
    Prop where
  /-- The description has passed the check of descriptions. -/
  code : protocol.code.check = .ok ()
  /-- It declares what it mentions and nothing else. -/
  least : protocol.code.least = protocol.code
  /-- Each definition that the text writes in place has passed the check of code, and declares what
  it mentions and nothing else. -/
  made : ∀ code calls, Called.made code calls ∈ protocol.slots →
    code.check = .ok () ∧ code.least = code
  /-- The description in hand is that description, with what it calls. -/
  source : ∀ whole, protocol.linked = some whole → whole.source = protocol.code
  linked : ∀ whole, protocol.linked = some whole → ProtocolInHand vocabulary whole

theorem check_of_passes {slots : List Called}
    (passes : (slots.map Called.least).all Called.passes = true) :
    ∀ code calls, Called.made code calls ∈ slots.map Called.least →
      code.check = .ok () ∧ code.least = code := by
  intro code calls member
  constructor
  · have here := List.all_eq_true.mp passes _ member
    unfold Called.passes at here
    dsimp only at here
    cases found : code.check with
    | error => rw [found] at here; nomatch here
    | ok => rfl
  · obtain ⟨written, -, same⟩ := List.mem_map.mp member
    cases written with
    | named => nomatch same
    | made source => cases same; exact source.least_least

theorem Environment.slotFillers_checked {environment : Environment} {position : Position}
    (before : ∀ definition ∈ environment.definitions,
      definition.Checked environment.vocabulary) :
    ∀ {slots : List Called} {found : List (Resolved × List Size)},
      (∀ code calls, Called.made code calls ∈ slots → code.check = .ok () ∧ code.least = code) →
      environment.slotFillers position slots = .ok (some found) →
        checkedAll environment.vocabulary false found = true ∧
          fillersMakeNoHandle found = true ∧ leastAll found = found
  | [], _, _, same => by cases same; exact ⟨rfl, rfl, rfl⟩
  | first :: rest, found, passes, same => by
    unfold Environment.slotFillers at same
    dsimp only at same
    split at same
    next whole others one more =>
      cases same
      obtain ⟨checked, plain, least⟩ := Environment.slotFillers_checked before
        (fun code calls member => passes code calls (List.mem_cons_of_mem _ member)) more
      have here : InHand environment.vocabulary whole := by
        split at one
        next name =>
          obtain ⟨definition, named, given⟩ := Option.bind_eq_some_iff.mp (Except.ok.inj one)
          exact (before definition (List.mem_of_find?_eq_some named)).linked whole given
        next code calls =>
          have written := passes code calls List.mem_cons_self
          exact (Environment.inHand_of_link written.1 written.2 before one whole rfl).2
      refine ⟨?_, ?_, ?_⟩
      · simp only [checkedAll, here.checked, checked, Bool.and_self]
      · simp only [fillersMakeNoHandle, here.makesNoHandle, plain, Bool.and_self]
      · show (whole.least, []) :: leastAll others = _
        rw [here.least, least]
    all_goals nomatch same

theorem Environment.protocolFillers_checked {environment : Environment}
    (before : ∀ protocol ∈ environment.protocols, protocol.Checked environment.vocabulary) :
    ∀ {calls : List Key} {found : List (ResolvedDescription × List Size)},
      environment.protocolFillers calls = some found →
        checkedProtocols environment.vocabulary found = true ∧ leastProtocols found = found
  | [], _, same => by cases same; exact ⟨rfl, rfl⟩
  | name :: rest, found, same => by
    unfold Environment.protocolFillers at same
    split at same
    next whole others one more =>
      cases same
      obtain ⟨protocol, named, given⟩ := Option.bind_eq_some_iff.mp one
      have here := (before protocol (List.mem_of_find?_eq_some named)).linked whole given
      obtain ⟨checked, least⟩ := Environment.protocolFillers_checked before more
      constructor
      · simp only [checkedProtocols, here.checked, checked, Bool.and_self]
      · show (whole.least, []) :: leastProtocols others = _
        rw [here.least, least]
    next => nomatch same

/-- **A description that has passed its check is in hand with what it calls**, where that is
linked. -/
theorem Environment.checked_of_linkProtocol {environment : Environment} {position : Position}
    {code : Description} {slots : List Called} {calls : List Key}
    {linked : Option ResolvedDescription} (passes : code.check = .ok ())
    (least : code.least = code)
    (made : ∀ code calls, Called.made code calls ∈ slots →
      code.check = .ok () ∧ code.least = code)
    (definitions : ∀ definition ∈ environment.definitions,
      definition.Checked environment.vocabulary)
    (protocols : ∀ protocol ∈ environment.protocols, protocol.Checked environment.vocabulary)
    (accepted : environment.linkProtocol position code slots calls = .ok linked) :
    ∀ whole, linked = some whole →
      whole.source = code ∧ ProtocolInHand environment.vocabulary whole := by
  intro whole same
  unfold Environment.linkProtocol at accepted
  split at accepted
  · nomatch accepted
  next slots protocols' first second =>
    split at accepted
    next fits =>
      cases accepted
      cases same
      obtain ⟨checked, plain, fillers⟩ := Environment.slotFillers_checked definitions made first
      obtain ⟨others, called⟩ := Environment.protocolFillers_checked protocols second
      simp only [joinsProtocols, Bool.and_eq_true] at fits
      refine ⟨rfl, ?_, ?_⟩
      · simp only [ResolvedDescription.checked, checkedPackages, packagesMakeNoHandle, passed,
          passes, checked, plain, others, fits.1, fits.2, Bool.and_self]
      · show ResolvedDescription.mk code.least 0 [] [] (leastAll _) [] (leastProtocols _) = _
        rw [least, fillers, called]
    next => nomatch accepted
  · cases accepted; nomatch same

end

end Quod.Frontend
