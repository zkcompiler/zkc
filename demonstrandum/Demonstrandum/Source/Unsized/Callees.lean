module

public import Demonstrandum.Source.Law.Owes.Nothing
public import Demonstrandum.Source.Law.Sound.Callee
public import Demonstrandum.Source.Law.Inside.Callee
public import Demonstrandum.Source.Round.Plain
public import Demonstrandum.Source.Unsized.Site

/-!
# The protocols that a description calls, one at a time

What a caller takes of each protocol that it calls is asked of a list of exports. Here the list is
made of what is known of each (`Callees.nil`, `Callees.cons`). The test of a description at its root
link reads the descriptions of the exports alone (`acceptsLinked_congr`), so it is decided at one
vocabulary. A round that calls nothing and starts with a message starts at no coin
(`hears_of_plain`).
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- The nodes of the loop at a place among nodes. -/
def bodyAt (nodes : List LayoutNode) (place : Nat) : List LayoutNode :=
  match nodes[place]? with
  | some (.node _ _ _ [.mk nodes _]) => nodes
  | _ => []

/-- The count of a loop is a round of it, what is left after the round and one. -/
theorem count_of_below {count round : Nat} (below : round < count) :
    count = round + (count - round - 1) + 1 := by omega

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Message : Type}
  {read : Reader I Message} {answers : QueryImpl (Asks I) Id}

/-- What a caller takes of each of some exports, at the sizes that a call gives. -/
def Callees (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
    (exports : List (Exported vocabulary × List Nat)) : Prop :=
  ∀ entry ∈ exports, ∀ sizes : List Nat,
    (entry.2 ++ sizes).length = naturalsOf entry.1.description → ∀ claim,
      Callee (I := I) read (fixedAnswers Message answers) entry.1 (entry.2 ++ sizes) claim

theorem Callees.nil : Callees read answers [] := fun _ member => nomatch member

theorem Callees.cons {entry : Exported vocabulary × List Nat}
    {rest : List (Exported vocabulary × List Nat)}
    (first : ∀ sizes : List Nat, sizes.length = naturalsOf entry.1.description → ∀ claim,
      Callee (I := I) read (fixedAnswers Message answers) entry.1 sizes claim)
    (others : Callees read answers rest) : Callees read answers (entry :: rest) :=
  fun other member sizes long => by
    rcases List.mem_cons.mp member with rfl | member
    · exact first _ long
    · exact others other member sizes long

/-! ## The test of a root link, at another vocabulary -/

section

variable {first second : Vocabulary}

/-- What the test of a root link reads of an export: its description and its leading sizes. -/
abbrev readOf {vocabulary : Vocabulary} (entry : Exported vocabulary × List Nat) :
    ResolvedDescription × List Nat :=
  (entry.1.description, entry.2)

theorem callsLinked_congr {one : List (Exported first × List Nat)}
    {other : List (Exported second × List Nat)} (same : one.map readOf = other.map readOf)
    (signature : DescriptionSignature) (node : LayoutNode) :
    callsLinked signature one node = callsLinked signature other node := by
  obtain ⟨step, _, _, _⟩ := node
  cases step with
  | invoke protocol _ _ _ _ _ _ _ =>
    have entries : (one[protocol]?).map readOf = (other[protocol]?).map readOf := by
      rw [← List.getElem?_map, ← List.getElem?_map, same]
    unfold callsLinked
    refine congrArg _ ?_
    dsimp only
    cases mine : one[protocol]? with
    | none =>
      cases theirs : other[protocol]? with
      | none => rfl
      | some entry => rw [mine, theirs] at entries; cases entries
    | some entry =>
      cases theirs : other[protocol]? with
      | none => rw [mine, theirs] at entries; cases entries
      | some another =>
        rw [mine, theirs] at entries
        obtain ⟨⟨_, _⟩, _⟩ := entry
        obtain ⟨⟨_, _⟩, _⟩ := another
        cases entries
        rfl
  | _ => rfl

/-- **The test of a root link reads the descriptions of the exports alone**, so it is decided at any
vocabulary that has them. -/
theorem acceptsLinked_congr {one : List (Exported first × List Nat)}
    {other : List (Exported second × List Nat)} (same : one.map readOf = other.map readOf)
    (root : ResolvedDescription) : acceptsLinked one root = acceptsLinked other root := by
  have covered (slots : List (Resolved × List Size)) (signature : DescriptionSignature) :
      coveredWith slots signature one = coveredWith slots signature other :=
    funext fun depth => funext fun node => by
      unfold coveredWith coveredBy
      rw [callsLinked_congr same]
  obtain ⟨_, _, _, _, _, _, _⟩ := root
  unfold acceptsLinked
  simp only [covered]

end

/-- Whether the first entry that public steps have, where they have one, is a message. -/
def opensHeard : List Local → Bool
  | [] | .hear _ :: _ | .hearHandle _ _ :: _ => true
  | .shared _ :: rest | .check _ _ _ :: rest => opensHeard rest
  | _ => false

/-- What starts as such steps do starts at no coin. -/
theorem atCoin_of_opens {Later : Type} {scale : Round.Scale} : (steps : List Local) →
    {hearing : Hearing Message (CoinTypeOf vocabulary) (CoinOf I) Later} →
    Round.Opens scale steps hearing → opensHeard steps = true → hearing.atCoin = false
  | [], _, ⟨_, rfl⟩, _ => rfl
  | .hear _ :: _, _, ⟨_, rfl⟩, _ => rfl
  | .hearHandle _ _ :: _, _, ⟨_, rfl⟩, _ => rfl
  | .shared _ :: _, _, .inl rfl, _ => rfl
  | .shared _ :: rest, _, .inr opens, heard => atCoin_of_opens rest opens heard
  | .check _ _ _ :: rest, _, opens, heard => atCoin_of_opens rest opens heard

/-- **A round that calls nothing and starts with a message starts at no coin.** -/
theorem hears_of_plain {exported : Exported vocabulary}
    (plain : Round.isPlain exported.description = true)
    (heard : opensHeard (Round.publicView exported.description).body.steps = true)
    {sizes : List Nat} (long : sizes.length = naturalsOf exported.description)
    (claim : Val I.carrier × Unit) :
    ((exported.detailedAt I read (fixedAnswers Message answers) sizes).hearing claim).atCoin =
      false :=
  atCoin_of_opens _ (Round.callableAt_of_plain exported long plain read _ claim).starts heard

end

end Demonstrandum.Source.Law
