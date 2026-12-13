module

public import Demonstrandum.Theory.Commitment.Route
public import Demonstrandum.Theory.StateRestoration.Bound
public import DemonstrandumTests.Theory.Commitment
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Card
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds
import Mathlib.Algebra.Field.ZMod

/-!
A protocol with an oracle message, and its round-by-round record.

The claim is two elements of a finite field, and the relation is that they are the same. An
oracle message of one item is heard and a coin of the field is said; the decision asks the
item and accepts where it is the first element plus the coin times the difference of the
two. The item is heard before the coin, so where the two elements differ, one coin at most
passes: the error is one over the size of the field.
-/

namespace DemonstrandumTests.Theory.SameNumber

open Demonstrandum Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Theory.Commitment

@[expose] public section

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-! ## The protocol -/

/-- An oracle message of one item is heard and a coin is said; the decision asks the item and
accepts where it is the first element of the claim plus the coin times the difference of the
two. -/
def names : NamedInteraction (List Nat) Nat Unit (fun _ => F) Fin (fun _ => Nat) (F × F)
    (Nat × F) Unit where
  hearing := fun _ => .hear fun
    | .oracle label name => if label = 1 then .coin () fun coin => .done (name, coin) else .reject
    | .plain _ => .reject
  decision := fun claim view => do
    let reply : Nat ← OptionT.lift (liftM ((Queries Nat (Name Nat) Fin fun _ => Nat).query
      ⟨1, view.1, 0⟩))
    if (reply : F) = claim.1 + view.2 * (claim.1 - claim.2) then pure () else failure

/-- The two elements of a claim are the same. -/
def same (claim : F × F) (_ : Unit) : Prop := claim.1 = claim.2

/-- Backward maps that keep the candidate, a unit: the instance of soundness. -/
def keeps : Backward (Heard (List Nat) Nat (Salted (fun _ => Unit) Items)) Unit (fun _ => F)
    (F × F) Unit Unit Unit Unit where
  step := fun _ _ _ candidate => some candidate
  first := fun _ candidate => some candidate
  last := fun _ _ _ witness => some witness

/-! ## The hearing process -/

-- A plain value heard first is a rejection, as is an oracle message of another label.
example (claim : F × F) :
    (((names F).ideal (fun _ => Unit) read).hearing claim).advance [.heard (.plain [1])] =
      some .reject := rfl
example (claim : F × F) :
    (((names F).ideal (fun _ => Unit) read).hearing claim).advance
      [.heard (.oracle 2 ((), [7, 9]))] = some .reject := rfl

-- After an oracle message of label one the process stands at a coin, and after the coin it
-- ends with the name zero, the coin and the handle heard.
example (claim : F × F) :
    ((((names F).ideal (fun _ => Unit) read).hearing claim).advance
      [.heard (.oracle 1 ((), [7]))]).map (·.atCoin) = some true := rfl
example (claim : F × F) (coin : F) :
    (((names F).ideal (fun _ => Unit) read).hearing claim).advance
      [.heard (.oracle 1 ((), [7])), .coin () coin] = some (.done ((0, coin), [⟨1, ((), [7])⟩])) :=
  rfl

/-! ## The round-by-round record -/

variable {F}

/-- An item passes at a coin: the item that the decision reads from the payload is the first
element of the claim plus the coin times the difference of the two. -/
def passes (claim : F × F) (items : List Nat) (coin : F) : Prop :=
  ((read 1 items 0 : Nat) : F) = claim.1 + coin * (claim.1 - claim.2)

omit [Fintype F] [SampleableType F] in
/-- The decision accepts the transcript of an oracle message of label one and a coin exactly
where the item of its payload passes at the coin. -/
theorem accepts_iff (claim : F × F) (coin : F) (handle : Unit × List Nat) :
    ((names F).ideal (fun _ => Unit) read).accepts claim ((0, coin), [⟨1, handle⟩]) () ↔
      passes claim handle.2 coin := by
  simp [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over, decideWith,
    byPosition, names, reads, passes]
  split_ifs with passing <;> simp <;> exact passing

/-- The predicate of the record: the two elements are the same, or the path is an oracle
message of label one and a coin at which its item passes. -/
def sameOrPasses (claim : F × F)
    (path : Path (Heard (List Nat) Nat (Salted (fun _ => Unit) Items)) Unit (fun _ => F))
    (_ : Unit) : Prop :=
  same F claim () ∨ ∃ items coin, passes claim items coin ∧
    path = [.heard (.oracle 1 ((), items)), .coin () coin]

omit [Fintype F] [DecidableEq F] [SampleableType F] in
/-- The one fact of the protocol: where the two elements differ, two coins at which one item
passes are the same coin, since the difference of the elements is not zero. -/
theorem coin_eq_of_not_same {claim : F × F} (different : ¬ same F claim ()) {items : List Nat}
    {coin coin' : F} (first : passes claim items coin) (second : passes claim items coin') :
    coin = coin' :=
  mul_right_cancel₀ (sub_ne_zero.mpr different) (add_left_cancel (first.symm.trans second))

/-- The hearing process after an oracle message of label one with a payload: a coin, and the
transcript of the name zero, the coin and the handle. -/
def afterItems (items : List Nat) : Hearing (Heard (List Nat) Nat (Salted (fun _ => Unit) Items))
    Unit (fun _ => F) ((Nat × F) × Handles Nat (Salted (fun _ => Unit) Items)) :=
  .coin () fun coin => .done ((0, coin), [⟨1, ((), items)⟩])

omit [Fintype F] [SampleableType F] in
/-- The only paths that end with a transcript are an oracle message of label one and a coin,
with the transcript of the two. -/
theorem path_of_advance_done {claim : F × F}
    {path : Path (Heard (List Nat) Nat (Salted (fun _ => Unit) Items)) Unit (fun _ => F)}
    {transcript : (Nat × F) × Handles Nat (Salted (fun _ => Unit) Items)}
    (found : (((names F).ideal (fun _ => Unit) read).hearing claim).advance path =
      some (.done transcript)) :
    ∃ items coin, path = [.heard (.oracle 1 ((), items)), .coin () coin] ∧
      transcript = ((0, coin), [⟨1, ((), items)⟩]) := by
  rcases path with _ | ⟨⟨_ | ⟨label, ⟨⟨⟩, items⟩⟩⟩ | ⟨⟨⟩, coin⟩, rest⟩
  all_goals simp [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over, names,
    Hearing.positioned, Hearing.advance, Heard.named, Heard.handles] at found
  · cases rest <;> simp [Hearing.advance] at found
  · by_cases one : label = 1
    · subst one
      rcases rest with _ | ⟨⟨_⟩ | ⟨⟨⟩, coin⟩, _ | ⟨step, rest⟩⟩
      all_goals simp [Hearing.positioned, Hearing.advance] at found
      exact ⟨items, coin, rfl, found.symm⟩
    · simp only [one, ite_false, Hearing.positioned] at found
      cases rest <;> simp [Hearing.advance] at found

omit [Fintype F] [SampleableType F] in
/-- The only paths after which the process stands at a coin are an oracle message of label
one, and the process after it is the coin of its payload. -/
theorem path_of_advance_coin {claim : F × F}
    {path : Path (Heard (List Nat) Nat (Salted (fun _ => Unit) Items)) Unit (fun _ => F)}
    {after : Hearing (Heard (List Nat) Nat (Salted (fun _ => Unit) Items)) Unit (fun _ => F)
      ((Nat × F) × Handles Nat (Salted (fun _ => Unit) Items))}
    (found : (((names F).ideal (fun _ => Unit) read).hearing claim).advance path = some after)
    (coin : after.atCoin = true) :
    ∃ items, path = [.heard (.oracle 1 ((), items))] ∧ after = afterItems items := by
  rcases path with _ | ⟨⟨_ | ⟨label, ⟨⟨⟩, items⟩⟩⟩ | ⟨⟨⟩, coin'⟩, rest⟩
  all_goals simp [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over, names,
    Hearing.positioned, Hearing.advance, Heard.named, Heard.handles] at found
  · subst found
    simp [Hearing.atCoin] at coin
  · cases rest <;> simp [Hearing.advance] at found
    subst found
    simp [Hearing.atCoin] at coin
  · by_cases one : label = 1
    · subst one
      rcases rest with _ | ⟨⟨_⟩ | ⟨⟨⟩, coin'⟩, _ | ⟨step, rest⟩⟩
      all_goals simp [Hearing.positioned, Hearing.advance] at found
      · exact ⟨items, rfl, found.symm⟩
      · subst found
        simp [Hearing.atCoin] at coin
    · simp only [one, ite_false, Hearing.positioned] at found
      cases rest <;> simp [Hearing.advance] at found
      subst found
      simp [Hearing.atCoin] at coin

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] in
/-- The maps that keep the candidate take it back along any segment. -/
theorem keeps_along (claim : F × F)
    (segment before : Path (Heard (List Nat) Nat (Salted (fun _ => Unit) Items)) Unit
      (fun _ => F))
    (candidate : Unit) : (keeps F).along claim before segment candidate = some candidate := by
  induction segment generalizing before with
  | nil => rfl
  | cons step rest kept =>
    show ((keeps F).along claim (before ++ [step]) rest candidate).bind _ = _
    rw [kept]
    rfl

omit [Fintype F] [DecidableEq F] in
/-- The event of the block after an oracle message of label one: the predicate holds after the
coin and not before it exactly where the two elements differ and the item passes at the
coin. -/
theorem block_event (claim : F × F) (items : List Nat) :
    Pr{let drawn ← (afterItems (F := F) items).block}[
      ∃ candidate, sameOrPasses claim ([.heard (.oracle 1 ((), items))] ++ drawn.1) candidate ∧
        ¬ ∃ before, (keeps F).along claim [.heard (.oracle 1 ((), items))] drawn.1 candidate =
          some before ∧ sameOrPasses claim [.heard (.oracle 1 ((), items))] before] =
      Pr{let coin ← $ᵗ F}[(same F claim () ∨ passes claim items coin) ∧ ¬ same F claim ()] := by
  simp [afterItems, Hearing.block, keeps_along, sameOrPasses]

omit [DecidableEq F] in
/-- Where the two elements differ, one coin at most passes with an item: the event of the
block has probability at most one over the size of the field. -/
theorem bound_after_message (claim : F × F) (items : List Nat) :
    Pr{let coin ← $ᵗ F}[(same F claim () ∨ passes claim items coin) ∧ ¬ same F claim ()] ≤
      1 / Fintype.card F := by
  by_cases one : ∃ coin, ¬ same F claim () ∧ passes claim items coin
  · obtain ⟨coin, different, passing⟩ := one
    calc _ ≤ Pr{let x ← $ᵗ F}[x = coin] := prEvent_mono _ _ _ fun x event => by
          obtain ⟨held | passing', -⟩ := event
          · exact absurd held different
          · exact coin_eq_of_not_same different passing' passing
      _ = _ := by rw [SampleableType.prEvent_uniformSample_eq_singleton, one_div]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun x event => one ?_) zero_le
    obtain ⟨held | passing, different⟩ := event
    · exact absurd held different
    · exact ⟨x, different, passing⟩

omit [DecidableEq F] in
/-- Where the two elements differ, exactly one coin passes with an item, the item less the
first element over the difference of the two: the event of the block has probability exactly
one over the size of the field, so the error cannot be smaller. -/
theorem bound_attained (claim : F × F) (different : ¬ same F claim ()) (items : List Nat) :
    Pr{let coin ← $ᵗ F}[(same F claim () ∨ passes claim items coin) ∧ ¬ same F claim ()] =
      1 / Fintype.card F := by
  have nonzero : claim.1 - claim.2 ≠ 0 := sub_ne_zero.mpr different
  rw [one_div, ← SampleableType.prEvent_uniformSample_eq_singleton
    ((((read 1 items 0 : Nat) : F) - claim.1) / (claim.1 - claim.2))]
  refine prEvent_congr _ _ _ fun coin => ?_
  rw [eq_div_iff nonzero]
  constructor
  · rintro ⟨held | passing, -⟩
    · exact absurd held different
    · unfold passes at passing
      linear_combination -passing
  · intro solved
    refine ⟨Or.inr ?_, different⟩
    unfold passes
    linear_combination -solved

variable (F)

/-- The protocol is round by round sound with the error one over the size of the field at its
one block: where the two elements differ, the item heard passes at one coin at most. -/
noncomputable def sound :
    RoundByRound ((names F).ideal (fun _ => Unit) read) (same F) (fun _ (_ : Unit) => True)
      (keeps F) (fun _ _ => (1 : ENNReal) / Fintype.card F) where
  holds := sameOrPasses
  start := fun _ candidate held => ⟨candidate, rfl, by
    rcases held with held | ⟨items, coin, -, empty⟩
    · exact held
    · simp at empty⟩
  heard := fun _ path _ candidate held => ⟨candidate, rfl, by
    rcases held with held | ⟨items, coin, -, extended⟩
    · exact Or.inl held
    · have last := congrArg List.getLast? extended
      simp at last⟩
  finish := fun claim _ _ _ _ found accepted _ => by
    obtain ⟨items, coin, rfl, rfl⟩ := path_of_advance_done found
    exact ⟨(), rfl, Or.inr ⟨items, coin, (accepts_iff claim coin ((), items)).mp accepted, rfl⟩⟩
  bound := fun claim _ _ found coin => by
    obtain ⟨items, rfl, rfl⟩ := path_of_advance_coin found coin
    exact le_of_eq_of_le (block_event claim items) (bound_after_message claim items)

omit [Fintype F] [SampleableType F] in
/-- No path of the compiled interaction hears more than two values: the commitment and the
opening. -/
theorem heardTwo (claim : F × F) :
    ((package.compile (names F)).hearing claim).heardAtMost 2 := by
  intro message
  cases message with
  | plain value => simp [Heard.named, Hearing.positioned, Hearing.bind, Hearing.heardAtMost]
  | oracle label handle =>
    by_cases one : label = 1
    · simp [Heard.named, Hearing.positioned, Hearing.bind, Hearing.heardAtMost, one]
      intro coin opening
      cases opening <;> simp [Hearing.heardAtMost]
    · simp [Heard.named, Hearing.positioned, Hearing.bind, Hearing.heardAtMost, one]

omit [Fintype F] [SampleableType F] in
/-- No path of the ideal interaction has more than one block. -/
theorem oneBlock (claim : F × F) :
    (((names F).ideal Byte read).hearing claim).blocksAtMost 1 := by
  intro message
  cases message with
  | plain value => simp [Heard.named, Hearing.positioned, Hearing.blocksAtMost]
  | oracle label handle =>
    by_cases one : label = 1 <;>
      simp [Heard.named, Hearing.positioned, Hearing.blocksAtMost, Hearing.blocksInside, one]

-- The process after an oracle message of label one is the coin of its payload, and the error
-- of the record is attained there: where the two elements differ, the event of the bound has
-- probability exactly one over the size of the field.
example (claim : F × F) (items : List Nat) :
    (((names F).ideal (fun _ => Unit) read).hearing claim).advance
      [.heard (.oracle 1 ((), items))] = some (afterItems items) := rfl

example (claim : F × F) (different : ¬ same F claim ()) (items : List Nat) :
    Pr{let drawn ← (afterItems (F := F) items).block}[
      ∃ candidate, (sound F).holds claim ([.heard (.oracle 1 ((), items))] ++ drawn.1) candidate ∧
        ¬ ∃ before, (keeps F).along claim [.heard (.oracle 1 ((), items))] drawn.1 candidate =
          some before ∧ (sound F).holds claim [.heard (.oracle 1 ((), items))] before] =
      1 / Fintype.card F :=
  (block_event claim items).trans (bound_attained claim different items)

end

/-! ## At the field of five elements -/

/-- Five is prime, so its integers modulo it are a field. -/
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

-- The claim `(1, 2)` has different elements. The item 3 passes at the coin 3, since
-- `1 + 3 * (1 - 2) = 3`, and the decision accepts there; at the coin 0 it does not pass.
example : ¬ same (ZMod 5) (1, 2) () := by
  unfold same
  decide

example : ((names (ZMod 5)).ideal (fun _ => Unit) read).accepts (1, 2)
    ((0, 3), [⟨1, ((), [3])⟩]) () := rfl

example : ¬ ((names (ZMod 5)).ideal (fun _ => Unit) read).accepts (1, 2)
    ((0, 0), [⟨1, ((), [3])⟩]) () := by
  show ¬ (none : Option Unit) = some ()
  decide

-- So the predicate of the record holds at the oracle message of the item 3 and the coin 3,
-- and not at the same message and the coin 0.
example : sameOrPasses ((1, 2) : ZMod 5 × ZMod 5) [.heard (.oracle 1 ((), [3])), .coin () 3] () :=
  Or.inr ⟨[3], 3, by unfold passes; decide, rfl⟩

example :
    ¬ sameOrPasses ((1, 2) : ZMod 5 × ZMod 5) [.heard (.oracle 1 ((), [3])), .coin () 0] () := by
  rintro (held | ⟨items, coin, passing, path⟩)
  · revert held
    unfold same
    decide
  · simp at path
    obtain ⟨rfl, rfl⟩ := path
    revert passing
    unfold passes
    decide

end DemonstrandumTests.Theory.SameNumber
