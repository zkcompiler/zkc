module

public import DemonstrandumTests.Theory.Opening.Repeated
public import Demonstrandum.Theory.Opening.Uncommitted

/-!
# Controls of formats, checks, budgets, hearing bounds and notes

A format exists for all rules and every interaction at names: the carrier of a plain value or a
reply with its evidence at a label (`Envelope`), the interaction that reads plain values of the
carrier (`expand`), its format (`envelope`) and the compiled interaction at it (`universal`).
`Setup` is the record of a primitive whose public setup and state are drawn once, with the
rules and the prover at each public value; no statement here uses it.

Controls of the check, at a primitive with one answer (`Occurrences.OneAnswer`): rules that check
each occurrence apart (`Occurrences.individual`) pass two different replies, and rules whose
check refuses a batch of more than one (`Occurrences.joint`) pass one and refuse two. The joint
check is no conjunction of tests of each occurrence (`Occurrences.joint_not_separate`), and
though every single opening of a prover passes it (`Occurrences.every_singleton_passes`), the
prover does not open it (`Occurrences.singletons_not_enough`). Binding rules
(`Occurrences.binding`) have no extractor (`Occurrences.no_extraction`); two openings of one
commitment at one position with two values break them (`Occurrences.binding_conflict`), and two
with one value do not (`Occurrences.binding_consistent`). The same rules at commitments of the
empty type (`Occurrences.absent`) are broken at no list and their game is bounded by zero
(`Occurrences.absent_unbroken`, `Occurrences.absent_bounded`).

Controls of a sum of rules. The law of the prover of a sum asks for the law of each side: `sender`
opens `individual` and not `joint`, and the sum of the two provers does not open the sum of the
rules (`Occurrences.sum_needs_both`), whose check keeps what the side that passes accepted
(`Occurrences.sum_keeps`). The bound of a sum asks for the bound of each side: the game of `absent`
is bounded by zero, and a player wins the game of `absent` and `binding` with certainty, over one
function (`Occurrences.shared_won`) and over two (`Occurrences.independent_won`).

A control of completeness (`speaking_ends`), whose premise asks that the speaker return the view of
the transcript. Two speakers say the same at payloads, and the ideal interaction accepts both runs
(`Occurrences.ideal_ends`). The compiled run of the one that returns the position drawn is accepted
(`Occurrences.same_view`), and the compiled run of the one that returns the other position is not
(`Occurrences.other_view`).

Controls of the budget and of the opening phase: a decision that asks twice fits a count of two
and a work of two, and fits neither a count of one nor a work of one (`Occurrences.two_fits`,
`Occurrences.one_short`, `Occurrences.underpaid`). The run of the opening phase rejects a handle
in the place of a reply, and is no path at a third value or at a coin and has no end at one value
(`Occurrences.no_extra_value`, `Occurrences.no_added_coin`, `Occurrences.missing_value`). A
query at a wrong label or at a name with no handle opens nothing (`byPosition`).

Controls of the hearing bounds, at the folding protocol: a coin can change the parent asked at
one place (`Folding.parent`); the hearing at one round hears more than two values
(`Occurrences.initial_bound_needed`), at zero rounds has more than one block
(`Occurrences.block_bound_needed`), and is neither within a width of zero
(`Occurrences.width_needed`) nor within a width of one where no coin type is allowed
(`Occurrences.allowed_coin_needed`). A reader that reads two words alike is not one-to-one, and
`Tree.layout` gives the length and the depth of a tree at lengths zero, one and three.

Controls of the notes: a commitment noted at its declaration keeps the log of that declaration
when it is noted again later (`Occurrences.declaration_frozen`), and a commitment first seen in
the final answer is noted at the log at the check (`Occurrences.undeclared_noted`).
-/

namespace DemonstrandumTests.Theory.Opening

open Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

@[expose] public section

section Envelope

variable {ι : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

/-- A carrier always exists, including for interactions with no plain messages.
The injection is a mathematical representation. A deployment can use untagged
chunks instead, as in Folding.format. -/
abbrev Envelope (Plain : Type) (Reply Evidence : Label → Type) :=
  Plain ⊕ ((l : Label) × Reply l × Evidence l)

/-- The interaction at names that hears plain values of the carrier: a plain value as itself, a
reply with its evidence as a rejection; its decision is the interaction's. -/
def expand (Evidence : Label → Type)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output) :
    NamedInteraction (Envelope Plain Reply Evidence) Label CoinType Coin
      Position Reply Claim View Output where
  hearing claim := (names.hearing claim).reading fun
    | .plain (.inl x) => some (.plain x)
    | .plain (.inr _) => none
    | .oracle l n => some (.oracle l n)
  decision := names.decision

/-- The format of the carrier: a reply with its evidence at a label, read at that label only. -/
def envelope [DecidableEq Label] : Format (Envelope Plain Reply Evidence) Reply Evidence where
  read l
    | .inl _ => none
    | .inr ⟨k, x⟩ => if h : k = l then some (h ▸ x) else none
  write l x := .inr ⟨l, x⟩
  roundtrip := by intros; simp

/-- The compiled interaction of any rules and any interaction at names, at the format of the
carrier. -/
def universal [DecidableEq Label] (P : Rules prim Com Payload Position Reply Evidence)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output) :=
  P.compile envelope (expand Evidence names)

/-- A primitive with setup sampled once and held across the whole experiment. -/
structure Setup (prim : OracleSpec.{0, 0} ι)
    (Com Payload Position Reply Evidence : Label → Type) where
  Public : Type
  State : Type
  draw : ProbComp (Public × State)
  world : QueryImpl prim (StateT State ProbComp)
  verifier : Public → Rules prim Com Payload Position Reply Evidence
  prover : Public → Prover prim Com Payload Position Evidence

end Envelope

namespace Occurrences

/-- A primitive with one query and one answer. -/
abbrev OneAnswer : OracleSpec.{0, 0} Unit := fun _ => Unit

/-- Rules that read the payload as the reply, extract a constant, and check each occurrence
apart by a test that always passes. -/
def individual : Rules OneAnswer One BoolValue One BoolValue One where
  read _ payload _ := payload
  holding _ := .extracts fun _ _ => false
  check := checkEach fun _ => pure ⟨⟩

/-- The rules `individual` with commitments that bind only. -/
def binding : Rules OneAnswer One BoolValue One BoolValue One :=
  { individual with holding := fun _ => .binds }

/-- A batch can be refused even though each singleton passes. -/
def joint : Rules OneAnswer One BoolValue One BoolValue One :=
  { individual with check := fun xs => pure (if xs.length ≤ 1 then .pass else .fail []) }

/-- The one function that answers the primitive `OneAnswer`. -/
def fixed : QueryImpl OneAnswer Id := ⟨fun _ => ()⟩

example : (simulateQ fixed (individual.check [offer true, offer false])).run = .pass := rfl
example : (simulateQ fixed (joint.check [offer true])).run = .pass := rfl
example : (simulateQ fixed (joint.check [offer true, offer false])).run = .fail [] := rfl

/-- Two openings of one commitment at one position with two values break the binding rules. -/
theorem binding_conflict : binding.Broken [] [offer false, offer true] := by
  right
  refine ⟨(), (), rfl, ⟨(), false, (), by simp [offer]⟩, ?_⟩
  rintro (_ | _)
  · exact ⟨(), true, (), by simp [offer], by decide⟩
  · exact ⟨(), false, (), by simp [offer], by decide⟩

/-- The rules `binding` at commitments of the empty type. -/
def absent : Rules OneAnswer (fun _ : Unit => Empty) BoolValue One BoolValue One where
  read _ payload _ := payload
  holding _ := .binds
  check := checkEach fun _ => pure ⟨⟩

/-- The rules `absent` are broken at no log and no list, where `binding` is broken at two
openings (`binding_conflict`). -/
theorem absent_unbroken (seen : Seen OneAnswer Unit fun _ => Empty)
    (accepted : List (Assertion (fun _ : Unit => Empty) One BoolValue One)) :
    ¬absent.Broken seen accepted :=
  absent.not_broken_of_isEmpty seen accepted

/-- The game of `absent` is bounded by zero at every tariff, count, work, world, start and list
of classes. -/
theorem absent_bounded {τ : Type} (tariff : Unit → Nat) (count work : Nat)
    (world : QueryImpl OneAnswer (StateT τ ProbComp)) (start : τ)
    (classes : List (Quod.Datum.Key × (Unit → Bool))) :
    (absent.game tariff count work world start classes).bounded fun _ => 0 :=
  absent.game_bounded_of_isEmpty tariff count work world start classes

/-- Two openings of one commitment at one position with one value do not break the binding
rules. -/
theorem binding_consistent : ¬binding.Broken [] [offer false, offer false] := by
  rintro (⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, noPayload⟩)
  · cases h
  · obtain ⟨pos, val, proof, member, ne⟩ := noPayload false
    simp [offer] at member
    exact ne member

/-- The decision that asks twice is within a count of two and a work of two at a tariff of
one. -/
theorem two_fits : PFunctor.FreeM.IsChargeBound two (charge fun _ => 1) (2, 2) :=
  (isChargeBound_query_bind_iff _ _).2 ⟨by decide, by decide, fun _ =>
    (isChargeBound_query_bind_iff _ _).2 ⟨by decide, by decide, fun _ =>
      PFunctor.FreeM.isChargeBound_pure _⟩⟩

/-- The decision that asks twice is not within a count of one. -/
theorem one_short : ¬ PFunctor.FreeM.IsChargeBound two (charge fun _ => 1) (1, 2) := by
  intro h
  exact (Nat.lt_irrefl 0)
    ((isChargeBound_query_bind_iff _ _).1 (((isChargeBound_query_bind_iff _ _).1 h).2.2 false)).1

/-- The decision that asks twice is not within a work of one. -/
theorem underpaid : ¬ PFunctor.FreeM.IsChargeBound two (charge fun _ => 1) (2, 1) := by
  intro h
  exact (by decide : ¬ 1 ≤ 0)
    ((isChargeBound_query_bind_iff _ _).1 (((isChargeBound_query_bind_iff _ _).1 h).2.2 false)).2.1

/-- Reject a handle in place of a reply. -/
example : (driveDecision (Coin := fun _ : Unit => Unit) chunks two).advance
    [.heard (.oracle () ())] = some .reject := rfl

/-- A wrong label and an absent name cannot trigger an opening. -/
example : (byPosition (Position := fun _ : Bool => Unit) (Reply := fun _ => Bool)
    (Handle := fun _ => Unit) [⟨true, ()⟩] ⟨false, 0, ()⟩).run = pure none := rfl
example : (byPosition (Position := One) (Reply := BoolValue) (Handle := One)
    [] ⟨(), 3, ()⟩).run = pure none := rfl

/-- A coin can change the opening position at a fixed place. -/
example : Folding.parent 3 (0 : Fin 2) 0 ≠ Folding.parent 3 (0 : Fin 2) 6 := by decide

/-- A decoder that identifies two wire words cannot give the required reading. -/
example : ¬ (∀ a b : Bool, (some () : Option Unit) = some () →
    (some () : Option Unit) = some () → a = b) := fun h => by
  cases h true false rfl rfl

example : (Tree.layout (fun _ : Unit => 0)).length () = 0 := rfl
example : (Tree.layout (fun _ : Unit => 3)).depth () = 2 := by decide
example : (Tree.layout (fun _ : Unit => 1)).depth () = 0 := by decide

/-- The joint check is no conjunction of tests of each occurrence (`Separate`). -/
theorem joint_not_separate : ¬ ∃ good, Separate joint fixed good := by
  rintro ⟨good, separate⟩
  have one : good (offer true) := (separate [offer true]).mp rfl _ List.mem_cons_self
  have two := (separate [offer true, offer true]).mpr (by simpa using one)
  cases two

/-- A prover that keeps nothing, commits every payload to the one commitment and presents no
evidence. -/
def sender : Prover OneAnswer One BoolValue One One where
  Kept _ := Unit
  commit _ _ := pure ((), ())
  present _ _ _ _ := pure ()

/-- Every single honest opening of `sender` passes the joint check. -/
theorem every_singleton_passes (v : Bool) :
    (simulateQ fixed (joint.check [honestAssertion joint sender fixed () v ()])).run = .pass := rfl

/-- The prover `sender` does not open the joint rules: two honest openings are refused. -/
theorem singletons_not_enough : ¬ Opens joint sender := by
  intro all
  have invalid := all fixed [offer true, offer true] (by
    intro x h
    simp at h
    subst x
    exact ⟨(), true, (), rfl⟩)
  cases invalid

/-- The prover `sender` opens the rules that check each occurrence apart. -/
theorem individual_opens : Opens individual sender := fun answers items _ =>
  (checkEach_iff answers _ items).mpr fun _ _ => rfl

/-- **The law of a sum asks for the law of each side** (`sum_opens`). The prover `sender` opens
`individual` and not `joint` (`singletons_not_enough`), and the sum of the two provers does not open
the sum of the rules: two honest openings of the right side are refused. -/
theorem sum_needs_both : ¬ Opens (individual.sum joint) (sender.sum sender) := by
  intro all
  have invalid := all fixed [inRight (offer true), inRight (offer true)] (by
    intro x h
    simp at h
    subst x
    exact ⟨.inr (), true, (), rfl⟩)
  cases invalid

/-- The check of a sum fails where the check of one side fails, and keeps what each side accepted:
the opening of the left side, and neither of the two of the right side. -/
theorem sum_keeps : (simulateQ fixed ((individual.sum joint).check
    [inLeft (offer true), inRight (offer false), inRight (offer true)])).run =
      .fail [inLeft (offer true)] := rfl

/-- **A player wins with certainty** where it gives occurrences that the check passes and that break
the rules at every table of what was seen. -/
theorem always_won {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Label : Type}
    {Com Payload Position Reply Evidence : Label → Type} [DecidableEq Label]
    [∀ label, DecidableEq (Com label)] (P : Rules prim Com Payload Position Reply Evidence)
    (tariff : Label → Nat) (count work : Nat) (world : QueryImpl prim (StateT τ ProbComp))
    (start : τ) (classes : List (Quod.Datum.Key × (ι → Bool)))
    (items : List (Assertion Com Position Reply Evidence))
    (short : items.length ≤ count ∧ cost tariff items ≤ work) (passes : P.check items = pure .pass)
    (broken : ∀ seen, P.Broken seen items) :
    (P.game tariff count work world start classes).advantage (fun _ => pure items) = 1 := by
  change Pr{let won ← P.referee tariff count work world (start, [], []) items}[won = true] = 1
  rw [Rules.referee, ite_eq_left short, passes]
  simp [Report.accepted, broken]

/-- The two openings of the right side that break `binding`, at the sum with `absent`. -/
def conflicting : List (Joined (fun _ : Unit => Empty) One BoolValue One One One BoolValue One) :=
  [inRight (offer false), inRight (offer true)]

/-- **The bound of a sum asks for the bound of each side** (`Split.bounded`, at `Rules.shared`). The
game of `absent` is bounded by zero (`absent_bounded`), and the game of `absent` and `binding` as
one is won with certainty. -/
theorem shared_won :
    ((absent.sum binding).game (Sum.elim (fun _ => 1) fun _ => 1) 2 2 OneAnswer.randomOracle ∅
      []).advantage (fun _ => pure conflicting) = 1 := by
  refine always_won _ _ _ _ _ _ _ _ ⟨by decide, by decide⟩ rfl fun seen => .inr ?_
  refine ⟨.inr (), (), rfl, ⟨(), false, (), List.mem_cons_self⟩, fun payload => ?_⟩
  change Bool at payload
  cases payload
  · exact ⟨(), true, (), List.mem_cons_of_mem _ List.mem_cons_self, Bool.noConfusion⟩
  · exact ⟨(), false, (), List.mem_cons_self, Bool.noConfusion⟩

/-- The same over two functions, each with a cache of its own (`Rules.independent`). -/
theorem independent_won :
    ((absent.separate binding).game (Sum.elim (fun _ => 1) fun _ => 1) 2 2
      (OneAnswer + OneAnswer).randomOracle ∅ (twoClasses [] [])).advantage
        (fun _ => pure conflicting) = 1 := by
  refine always_won _ _ _ _ _ _ _ _ ⟨by decide, by decide⟩ rfl fun seen => .inr ?_
  refine ⟨.inr (), (), rfl, ⟨(), false, (), List.mem_cons_self⟩, fun payload => ?_⟩
  change Bool at payload
  cases payload
  · exact ⟨(), true, (), List.mem_cons_of_mem _ List.mem_cons_self, Bool.noConfusion⟩
  · exact ⟨(), false, (), List.mem_cons_self, Bool.noConfusion⟩

/-- A vector of two bits, at the one label. -/
abbrev Pair := fun _ : Unit => Bool → Bool

/-- Rules that read a vector of two bits at a position, and check each occurrence by a test that
always passes. -/
def lax : Rules OneAnswer One Pair BoolValue BoolValue One where
  read _ payload pos := payload pos
  holding _ := .extracts fun _ _ _ => false
  check := checkEach fun _ => pure ⟨⟩

/-- Their prover: it keeps nothing and presents no evidence. -/
def laxSender : Prover OneAnswer One Pair BoolValue One where
  Kept _ := Unit
  commit _ _ := pure ((), ())
  present _ _ _ _ := pure ()

/-- Every honest opening passes the check. -/
theorem lax_opens : Opens lax laxSender := fun answers items _ =>
  (checkEach_iff answers _ items).mpr fun _ _ => rfl

/-- An interaction that hears one commitment and draws a position; its decision asks there and
accepts where the reply is the position. -/
def drawnAt :
    NamedInteraction Bool Unit Unit (fun _ => Bool) BoolValue BoolValue Unit Bool Unit where
  hearing _ := .hear fun
    | .oracle () _ => .coin () .done
    | .plain _ => .reject
  decision _ position := OptionT.mk do
    let reply ← liftM ((Queries Unit (Name Unit) BoolValue BoolValue).query ⟨(), 0, position⟩)
    pure (if reply = position then some () else none)

/-- A speaker that says the vector whose bit at each position is the position, awaits the position
drawn, and returns what `view` makes of it. -/
def returning (view : Bool → Bool) :
    Speaking []ₒ (Heard Bool Unit (Provider.Unsalted Pair)) (fun _ : Unit => Bool) Bool := do
  Speaking.say (.oracle () ((), id))
  let position ← Speaking.await ()
  pure (view position)

/-- The run of a speaker at payloads, where the position drawn is `drawn`. -/
abbrev ran (view : Bool → Bool) (drawn : Bool) :=
  Speaking.said (⟨fun asked => nomatch asked⟩ : QueryImpl []ₒ Option)
    (fun _ (_ : Unit) => some drawn) (returning view) []

/-- The run of the program made of a speaker and the prover of the rules. -/
abbrev ranCompiled (view : Bool → Bool) (drawn : Bool) :=
  Speaking.said ((⟨fun asked => nomatch asked⟩ : QueryImpl []ₒ Option) + answering fixed)
    (fun _ (_ : Unit) => some drawn) (speaking lax laxSender chunks drawnAt (returning view) ()) []

/-- Whatever view the speaker returns, its run at payloads ends the interaction at a transcript that
the ideal interaction accepts. -/
theorem ideal_ends (view : Bool → Bool) (drawn : Bool) :
    Ends ((drawnAt.over (Provider.Unsalted Pair)).hearing ())
      (fun transcript _ => (drawnAt.ideal (fun _ => Unit) lax.read).accepts () transcript ())
      (ran view drawn) := by
  refine ⟨_, _, (drawn, [⟨(), ((), id)⟩]), rfl, rfl, ?_⟩
  cases drawn <;> rfl

/-- The speaker that returns the view of the transcript: its compiled run is accepted, by
`speaking_ends`. -/
theorem same_view (drawn : Bool) :
    Ends ((lax.compile chunks drawnAt).hearing ())
      (fun transcript (_ : Unit) =>
        ((lax.compile chunks drawnAt).answered fixed).accepts () transcript ())
      (ranCompiled id drawn) := by
  refine speaking_ends lax laxSender chunks drawnAt lax_opens fixed (returning id) _ () ()
    (fun _ _ => drawn) ?_
  refine ⟨_, _, (drawn, [⟨(), ((), id)⟩]), rfl, rfl, rfl, ?_⟩
  cases drawn <;> rfl

/-- **The view that the speaker returns has to be the transcript's.** The speaker that returns the
other position says the same at payloads, and the ideal interaction accepts it (`ideal_ends`). Its
prover then opens the other position, and the compiled interaction rejects. -/
theorem other_view (drawn : Bool) :
    ¬ Ends ((lax.compile chunks drawnAt).hearing ())
      (fun transcript (_ : Unit) =>
        ((lax.compile chunks drawnAt).answered fixed).accepts () transcript ())
      (ranCompiled not drawn) := by
  have run : ranCompiled not drawn =
      some ((), [.heard (.oracle () ()), .coin () drawn, .heard (.plain (!drawn))]) := rfl
  rw [run, Ends.some_iff]
  rintro ⟨transcript, reached, _⟩
  cases drawn <;> cases reached

/-- The binding rules have no extractor. -/
theorem no_extraction : ¬ ∃ ex : Unit → Unit → QueryLog OneAnswer → Bool,
    ∀ l, binding.holding l = .extracts (ex l) := by
  rintro ⟨_, h⟩
  cases h ()

/-- The hearing of the folding protocol at one round hears more than two values. -/
theorem initial_bound_needed :
    ¬ (Folding.hear 3 1 2).heardAtMost 2 := by
  intro h
  have after := h (.oracle (.inl ()) 0) (0, fun _ => 0) (.oracle (.inr 0) 1)
  exact after (0, fun _ => 0)

/-- The hearing of the folding protocol at zero rounds has more than one block. -/
theorem block_bound_needed : ¬ (Folding.hear 3 0 2).blocksAtMost 1 := by
  intro h
  exact h (.oracle (.inl ()) 0) (0, fun _ => 0) (.plain 0)

/-- The hearing of the folding protocol at one round is not within a width of zero. -/
theorem width_needed : ¬ (Folding.hear 3 1 2).permitsWithin (fun _ => True) 0 0 :=
  fun h => h (.oracle (.inl ()) 0)

/-- The hearing of the folding protocol at one round is not within a width of one where no coin
type is allowed. -/
theorem allowed_coin_needed : ¬ (Folding.hear 3 1 2).permitsWithin (fun _ => False) 1 1 :=
  fun h => (h (.oracle (.inl ()) 0)).1

/-- The decision that asks twice, driven, is no path at a third value. -/
theorem no_extra_value (x y z : Bool) :
    (driveDecision (Coin := fun _ : Unit => Unit) chunks two).advance
      [.heard (.plain x), .heard (.plain y), .heard (.plain z)] = none := rfl

/-- The decision that asks twice, driven, is no path at a coin. -/
theorem no_added_coin :
    (driveDecision (Coin := fun _ : Unit => Unit) chunks two).advance [.coin () ()] = none := rfl

/-- The decision that asks twice, driven, has no end at one value. -/
theorem missing_value (x : Bool) :
    ¬ ∃ result,
      (driveDecision (Coin := fun _ : Unit => Unit) chunks two).advance [.heard (.plain x)] =
      some (.done result) := by
  rintro ⟨result, h⟩
  cases h

/-- A commitment noted at its declaration keeps the log of that declaration when it is noted
again later. -/
theorem declaration_frozen :
    let early : Seen OneAnswer Unit One := Seen.note [] [] [⟨(), ()⟩]
    (early.note [⟨(), ()⟩] [⟨(), ()⟩]).logOf ⟨(), ()⟩ = [] := rfl

/-- A commitment first seen in the final answer is noted at the log at the check. -/
theorem undeclared_noted :
    let late : Seen OneAnswer Unit One := Seen.note [] [⟨(), ()⟩] (roots [offer true])
    late.logOf ⟨(), ()⟩ = [⟨(), ()⟩] := rfl

end Occurrences

end

end DemonstrandumTests.Theory.Opening
