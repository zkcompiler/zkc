module

public import Quod.Datum.Check.Least
public import Quod.Description.Check.Header
public import Quod.Description.Linked

/-!
# The least vocabulary of a description that types

The check of a description begins with its typing (`Description.typed`), and typing asks of a
vocabulary what the check of a definition asks (`Description.typed_iff`). So the least vocabulary of
a description is enough for typing, is needed and is one, as that of a definition is
(`Quod.Datum.Check.Least`): a description that types, types with its least vocabulary
(`Description.least_typed`); every vocabulary of the same declarations with which it types holds the
least one (`Description.least_held`); without any one declaration of the least one it does not type
(`Description.least_erased`); and two checked linked descriptions that differ in the vocabularies of
their headers alone are the same with the least ones (`ResolvedDescription.least_eq`).

That a checked description passes its whole check with the least vocabulary is not proved here. The
check goes on with the programs that the description gives. These hold its vocabulary, and what
they mention of it is read off the generator. So it is computed for the description at hand.
-/

namespace Quod.Datum

@[expose] public section

/-- **A description that types, types with its least vocabulary.** -/
theorem Description.least_typed {description : Description}
    (typed : description.typed = .ok ()) : description.least.typed = .ok () :=
  (Description.typed_iff typed (Vocabulary.holds_mentioned
    (Vocabulary.holds_self (Description.vocabulary_checked typed)) _)).mpr
      ⟨Vocabulary.mentioned_check (Description.vocabulary_checked typed) _,
        Vocabulary.all_mentioned (Description.mentions_declared typed)⟩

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
