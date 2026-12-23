module

public import Quod.Datum.Check.Code
public import Quod.Frontend.Type

/-!
# Code with what it calls

The code of a declaration speaks of what it calls by the number of a slot, and the declaration
keeps the name of the definition that fills each slot (`Definition.calls`). Where the file gives
the code of all of them, the declaration has its code in hand: the code with what fills its slots,
and with what fills theirs.

The code in hand is made of that of the declarations before, which has passed the check of code in
hand. So what is asked of it here is that the parts fit (`joins`), and it passes the check whole
(`Environment.inHand_of_link`): `Resolved.checked`, in the vocabulary of the text, which is what
the store asks of a definition that it links.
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

/-! ## Code in hand is checked -/

/-- What holds of code in hand: it passes the check of code in hand in a vocabulary, and no code
in its reach makes a handle. -/
structure InHand (vocabulary : Vocabulary) (whole : Resolved) : Prop where
  checked : whole.checked vocabulary = true
  makesNoHandle : whole.makesNoHandle = true

/-- What holds of the definitions of a file in a vocabulary. -/
structure Definition.Checked (vocabulary : Vocabulary) (definition : Definition) : Prop where
  /-- The code that the file gives has passed the check of code. -/
  code : ∀ code, definition.code = some code → code.check = .ok ()
  /-- The code in hand is that code, with what fills its slots. -/
  source : ∀ whole, definition.linked = some whole → definition.code = some whole.source
  linked : ∀ whole, definition.linked = some whole → InHand vocabulary whole

theorem Environment.fillers_checked {environment : Environment}
    (before : ∀ definition ∈ environment.definitions,
      definition.Checked environment.vocabulary) :
    ∀ {calls : List Key} {slots : List (Resolved × List Size)},
      environment.fillers calls = some slots →
        checkedAll environment.vocabulary false slots = true ∧ fillersMakeNoHandle slots = true
  | [], _, found => by cases found; exact ⟨rfl, rfl⟩
  | name :: rest, slots, found => by
    unfold Environment.fillers at found
    split at found
    next whole others first second =>
      cases found
      obtain ⟨definition, named, given⟩ := Option.bind_eq_some_iff.mp first
      have here := (before definition (List.mem_of_find?_eq_some named)).linked whole given
      have after := Environment.fillers_checked before second
      constructor
      · simp only [checkedAll, here.checked, after.1, Bool.and_self]
      · simp only [fillersMakeNoHandle, here.makesNoHandle, after.2, Bool.and_self]
    next => nomatch found

/-- **Code that has passed its check is in hand with what it calls**, where that is linked. -/
theorem Environment.inHand_of_link {environment : Environment} {position : Position} {code : Def}
    {calls : List Key} {linked : Option Resolved} (passes : code.check = .ok ())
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
      obtain ⟨checked, plain⟩ := Environment.fillers_checked before found
      simp only [joins, Bool.and_eq_true] at fits
      refine ⟨rfl, ⟨?_, ?_⟩⟩
      · simp only [Resolved.checked, checkedPackages, passed, passes, checked, fits.1.1,
          fits.1.2, Bool.and_self]
      · simp only [Resolved.makesNoHandle, packagesMakeNoHandle, plain, fits.2, Bool.and_self]
    next => nomatch accepted

end

end Quod.Frontend
