module

public import Demonstrandum.Theory.Provider.Route
public import Demonstrandum.Theory.Transport.Reduction
public import DemonstrandumTests.Theory.Provider.Compile
public import DemonstrandumTests.Theory.Provider
public import Mathlib.Data.Fintype.Card
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.ProbabilityBounds
import Mathlib.Algebra.Field.ZMod

/-!
The deployed route of a message read whole and one challenge, at the trivial provider.

The record of the shape (`sound`): the two elements of the claim are the same, or the path is
an element and a coin at which it passes. Where the two elements differ, one coin at most
passes, so the error at the one block is one over the size of the field, and it is attained.
From the record, the deployed route at the trivial provider bounds the game of the
non-interactive argument over any line (`whole_bounded`).

At the drawing of the exact profile of the field of five elements, whose ratio is one, the
bound is the budget of cells plus one, over five.

The controls of the record. The hearing has one block and not none, so the count of blocks of
the bound is needed. A protocol that hears no coin has no record (the tests of
`Interaction.Coinless`): its evidence is a route to a problem, and the bound of the record does
not reach it.

The bound rests on the carrying of the committed game at the trivial provider onto the ideal
game (`Provider.trivial_committed_le`), with no loss and within the given budget; the deployed
bound here is its instance. Its reduction is written and exercised: the built player answers
the primitive by its own world and asks cells at the same keys. Its control: the carrying rests
on the compiled hearing being the interaction's, which holds at the trivial provider and fails
at the hash provider, whose compiled hearing has not ended where the interaction has.
-/

namespace DemonstrandumTests.Theory.Provider.Route

open Demonstrandum OracleSpec OracleComp
open DemonstrandumTests.Theory.Provider.Compile

@[expose] public section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-- What the ideal interaction of the whole shape hears. -/
abbrev Message (F : Type) : Type := Heard F Empty (Salted (fun _ => Unit) Empty.elim)

/-- The ideal interaction of the whole shape: there is no payload to read. -/
abbrev ideal (F : Type) [Field F] [DecidableEq F] :
    Interaction (Message F) Unit (fun _ => F) (F × F)
      ((F × F) × Handles Empty (Salted (fun _ => Unit) Empty.elim)) Unit :=
  (whole F).ideal (Payload := Empty.elim) (fun _ => Unit) fun label => label.elim

/-- The two elements of a claim are the same. -/
def same (claim : F × F) : Prop := claim.1 = claim.2

/-- An element passes at a coin: it is the first element of the claim plus the coin times the
difference of the two. -/
def passes (claim : F × F) (value coin : F) : Prop :=
  value = claim.1 + coin * (claim.1 - claim.2)

/-- The predicate of the record: the two elements are the same, or the path is an element and
a coin at which it passes. -/
def sameOrPasses (claim : F × F) (path : Path (Message F) Unit fun _ => F) (_ : Unit) : Prop :=
  same claim ∨ ∃ value coin, passes claim value coin ∧ path = [.heard (.plain value), .coin () coin]

/-- The process after an element: a coin, and the transcript of the two. -/
def afterValue (value : F) :
    Hearing (Message F) Unit (fun _ => F)
      ((F × F) × Handles Empty (Salted (fun _ => Unit) Empty.elim)) :=
  .coin () fun coin => .done ((value, coin), [])

omit [Fintype F] [SampleableType F] in
/-- The decision accepts an element and a coin exactly where the element passes at the
coin. -/
theorem accepts_iff (claim : F × F) (value coin : F) :
    (ideal F).accepts claim ((value, coin), []) () ↔ passes claim value coin := by
  simp only [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over,
    decideWith, whole, passes]
  split_ifs with passing <;> simp [passing]

omit [Fintype F] [SampleableType F] in
/-- The only paths that end with a transcript are an element and a coin. -/
theorem path_of_advance_done {claim : F × F} {path : Path (Message F) Unit fun _ => F}
    {transcript : (F × F) × Handles Empty (Salted (fun _ => Unit) Empty.elim)}
    (found : ((ideal F).hearing claim).advance path = some (.done transcript)) :
    ∃ value coin, path = [.heard (.plain value), .coin () coin] ∧
      transcript = ((value, coin), []) := by
  rcases path with _ | ⟨⟨value | ⟨⟨⟩, _⟩⟩ | ⟨⟨⟩, coin⟩, rest⟩
  all_goals simp [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over,
    whole, Hearing.positioned, Hearing.advance, Heard.named] at found
  rcases rest with _ | ⟨⟨_⟩ | ⟨⟨⟩, coin⟩, _ | ⟨step, rest⟩⟩
  all_goals simp [Hearing.advance] at found
  exact ⟨value, coin, rfl, found.symm⟩

omit [Fintype F] [SampleableType F] in
/-- The only path after which the process stands at a coin is one element, and the process
after it is the coin. -/
theorem path_of_advance_coin {claim : F × F} {path : Path (Message F) Unit fun _ => F}
    {after : Hearing (Message F) Unit (fun _ => F)
      ((F × F) × Handles Empty (Salted (fun _ => Unit) Empty.elim))}
    (found : ((ideal F).hearing claim).advance path = some after) (coin : after.atCoin = true) :
    ∃ value, path = [.heard (.plain value)] ∧ after = afterValue value := by
  rcases path with _ | ⟨⟨value | ⟨⟨⟩, _⟩⟩ | ⟨⟨⟩, coin'⟩, rest⟩
  all_goals simp [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over,
    whole, Hearing.positioned, Hearing.advance, Heard.named] at found
  · subst found
    simp [Hearing.atCoin] at coin
  · rcases rest with _ | ⟨⟨_⟩ | ⟨⟨⟩, coin'⟩, _ | ⟨step, rest⟩⟩
    all_goals simp [Hearing.advance] at found
    · exact ⟨value, rfl, found.symm⟩
    · subst found
      simp [Hearing.atCoin] at coin

omit [Fintype F] [DecidableEq F] in
/-- The event of the block after an element: the predicate holds after the coin and not
before it exactly where the two elements differ and the element passes at the coin. -/
theorem block_event (claim : F × F) (value : F) :
    Pr{let drawn ← (afterValue value).block}[
      ∃ candidate, sameOrPasses claim ([.heard (.plain value)] ++ drawn.1) candidate ∧
        ¬ ∃ before, (Backward.unit (Message F) Unit (fun _ => F) (F × F)).along claim
          [.heard (.plain value)] drawn.1 candidate = some before ∧
            sameOrPasses claim [.heard (.plain value)] before] =
      Pr{let coin ← $ᵗ F}[(same claim ∨ passes claim value coin) ∧ ¬ same claim] := by
  simp [afterValue, Hearing.block, Backward.unit_along, sameOrPasses]

omit [DecidableEq F] in
/-- Where the two elements differ, one coin at most passes with an element. -/
theorem bound_after_value (claim : F × F) (value : F) :
    Pr{let coin ← $ᵗ F}[(same claim ∨ passes claim value coin) ∧ ¬ same claim] ≤
      1 / Fintype.card F := by
  by_cases one : ∃ coin, ¬ same claim ∧ passes claim value coin
  · obtain ⟨coin, different, passing⟩ := one
    calc _ ≤ Pr{let x ← $ᵗ F}[x = coin] := prEvent_mono _ _ _ fun x event => by
          obtain ⟨held | passing', -⟩ := event
          · exact absurd held different
          · exact mul_right_cancel₀ (sub_ne_zero.mpr different)
              (add_left_cancel (passing'.symm.trans passing))
      _ = _ := by rw [SampleableType.prEvent_uniformSample_eq_singleton, one_div]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun x event => one ?_) zero_le
    obtain ⟨held | passing, different⟩ := event
    · exact absurd held different
    · exact ⟨x, different, passing⟩

omit [DecidableEq F] in
/-- Where the two elements differ, exactly one coin passes: the error is attained. -/
theorem bound_attained (claim : F × F) (different : ¬ same claim) (value : F) :
    Pr{let coin ← $ᵗ F}[(same claim ∨ passes claim value coin) ∧ ¬ same claim] =
      1 / Fintype.card F := by
  have nonzero : claim.1 - claim.2 ≠ 0 := sub_ne_zero.mpr different
  rw [one_div, ← SampleableType.prEvent_uniformSample_eq_singleton
    ((value - claim.1) / (claim.1 - claim.2))]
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

/-- **The record of the whole shape**, with the error one over the size of the field at its
one block. -/
noncomputable def sound :
    RoundByRound (ideal F) (fun claim (_ : Unit) => same claim) (fun _ (_ : Unit) => True)
      (Backward.unit (Message F) Unit (fun _ => F) (F × F))
      (fun _ _ => (1 : ENNReal) / Fintype.card F) where
  holds := sameOrPasses
  start := fun _ _ held => ⟨(), rfl, by
    rcases held with held | ⟨_, _, -, empty⟩
    · exact held
    · simp at empty⟩
  heard := fun _ _ _ _ held => ⟨(), rfl, by
    rcases held with held | ⟨_, _, -, extended⟩
    · exact Or.inl held
    · have last := congrArg List.getLast? extended
      simp at last⟩
  finish := fun claim _ _ _ _ found accepted _ => by
    obtain ⟨value, coin, rfl, rfl⟩ := path_of_advance_done found
    exact ⟨(), rfl, Or.inr ⟨value, coin, (accepts_iff claim value coin).mp accepted, rfl⟩⟩
  bound := fun claim _ _ found coin => by
    obtain ⟨value, rfl, rfl⟩ := path_of_advance_coin found coin
    exact le_of_eq_of_le (block_event claim value) (bound_after_value claim value)

omit [Fintype F] [SampleableType F] in
/-- The ideal interaction at the commitments of the trivial provider has one block. -/
theorem oneBlock (claim : F × F) :
    (((whole F).ideal (Payload := Empty.elim) Empty.elim fun label => label.elim).hearing
      claim).blocksAtMost 1 := by
  intro message
  rcases message with value | ⟨⟨⟩, _⟩
  simp [Heard.named, Hearing.positioned, Hearing.blocksAtMost, Hearing.blocksInside]

/-- **The deployed bound of the whole shape at the trivial provider.** Over any line, drawing,
primitive and world, the game of the non-interactive argument is bounded by the budget of
cells plus one, times the ratio of the drawing over the size of the field. -/
theorem whole_bounded {ι τ Bytes : Type} [DecidableEq Bytes] (prim : OracleSpec.{0, 0} ι)
    (line : Line (F × F) (Heard F Empty Empty.elim) Bytes) (drawing : Drawing Unit fun _ => F)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ)
    (classes : List (Quod.Datum.Key × (ι → Bool))) :
    ((Provider.trivial prim F Unit fun _ => F).nonInteractive (fun label => label.elim)
        (whole F) line drawing world start classes same).bounded
      fun budget => ((budget cells + 1 : Nat) : ENNReal) *
        (drawing.ratio * ((1 : ENNReal) / Fintype.card F)) :=
  Provider.trivial_bounded _ (whole F) line drawing world start classes same
    ((NamedInteraction.acceptance_unit (whole F)).symm ▸ sound F) 1 (oneBlock F) _
    fun _ _ => le_rfl

end

/-! ## Controls -/

/-- Five is prime, so its integers modulo it are a field. -/
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

-- The hearing has a block: the count of blocks of the bound cannot be zero.
example : ¬ (((whole (ZMod 5)).ideal (Payload := Empty.elim) Empty.elim
    fun label => label.elim).hearing (1, 2)).blocksAtMost 0 := by
  intro none
  have := none (.plain 0)
  simp [Heard.named, Hearing.positioned, Hearing.blocksAtMost] at this

-- Where the elements differ, the event of the block has probability exactly one over five:
-- the error of the record cannot be smaller.
example (value : ZMod 5) :
    Pr{let drawn ← (afterValue value).block}[
      ∃ candidate, (sound (ZMod 5)).holds (1, 2) ([.heard (.plain value)] ++ drawn.1)
          candidate ∧
        ¬ ∃ before, (Backward.unit (Message (ZMod 5)) Unit (fun _ => ZMod 5)
          (ZMod 5 × ZMod 5)).along (1, 2) [.heard (.plain value)] drawn.1 candidate =
            some before ∧ (sound (ZMod 5)).holds (1, 2) [.heard (.plain value)] before] =
      1 / 5 := by
  rw [show (sound (ZMod 5)).holds = sameOrPasses from rfl, block_event,
    bound_attained _ (by unfold same; decide) value, ZMod.card]
  rfl

/-- The exact profile of a coin of the field of five elements: a chunk below five, read as the
coin itself. -/
noncomputable abbrev fiveProfile : Profile Unit fun _ => ZMod 5 :=
  Profile.exact 5 (fun _ => 5) (fun _ => Equiv.refl _) (fun _ => true)
    (fun _ _ => dvd_refl 5) 1

-- The profile permits the hearing of the whole shape: one coin, of a supported type.
example (claim : ZMod 5 × ZMod 5) : fiveProfile.permits ((whole (ZMod 5)).hearing claim) := by
  intro message
  rcases message with value | ⟨⟨⟩, _⟩
  exact ⟨rfl, fun _ => trivial⟩

-- At the drawing of the exact profile, whose ratio is one, the bound of the whole shape over
-- any line is the budget of cells plus one, over five.
example {ι τ Bytes : Type} [DecidableEq Bytes] (prim : OracleSpec.{0, 0} ι)
    (line : Line (ZMod 5 × ZMod 5) (Heard (ZMod 5) Empty Empty.elim) Bytes)
    (world : QueryImpl prim (StateT τ ProbComp)) (start : τ) :
    ((Provider.trivial prim (ZMod 5) Unit fun _ => ZMod 5).nonInteractive
        (fun label => label.elim) (whole (ZMod 5)) line fiveProfile.drawing world start []
        same).bounded
      fun budget => ((budget cells + 1 : Nat) : ENNReal) * (1 * ((1 : ENNReal) / 5)) := by
  have ratio : fiveProfile.drawing.ratio = 1 := one_pow 1
  simpa only [ZMod.card, Nat.cast_ofNat, ratio] using whole_bounded (ZMod 5) prim line
    fiveProfile.drawing world start []

-- The bound at the field of five elements: the budget of cells plus one, times the ratio of
-- the drawing, over five.
example {ι τ Bytes : Type} [DecidableEq Bytes] (prim : OracleSpec.{0, 0} ι)
    (line : Line (ZMod 5 × ZMod 5) (Heard (ZMod 5) Empty Empty.elim) Bytes)
    (drawing : Drawing Unit fun _ => ZMod 5) (world : QueryImpl prim (StateT τ ProbComp))
    (start : τ) :
    ((Provider.trivial prim (ZMod 5) Unit fun _ => ZMod 5).nonInteractive
        (fun label => label.elim) (whole (ZMod 5)) line drawing world start [] same).bounded
      fun budget => ((budget cells + 1 : Nat) : ENNReal) * (drawing.ratio * ((1 : ENNReal) / 5))
    := by
  simpa only [ZMod.card, Nat.cast_ofNat] using whole_bounded (ZMod 5) prim line drawing world
    start []

/-! ## The built player of the transfer at the trivial provider -/

/-- What a player of the committed game at the trivial provider asks: draws, the primitive, and
cells at a claim and heard values. -/
abbrev CommittedAsks :
    OracleSpec.{0, 0} ((ℕ ⊕ Bool) ⊕ (Bool × List (Heard Bool Empty Empty.elim))) :=
  (unifSpec + BitHash) + Cells Bool (Heard Bool Empty Empty.elim) Bool

/-- What a player of the ideal game asks: draws and cells at heard values at payloads. -/
abbrev IdealAsks :
    OracleSpec.{0, 0} (ℕ ⊕ (Bool × List (Heard Bool Empty (Salted Empty.elim Empty.elim)))) :=
  unifSpec + Cells Bool (Heard Bool Empty (Salted Empty.elim Empty.elim)) Bool

/-- A world of the primitive that answers a bit by its negation. -/
def negation : QueryImpl BitHash (StateT Unit ProbComp) := ⟨fun bit => pure (!bit)⟩

/-- A player that asks the primitive at one, asks the cell at the answer and the answer heard,
and gives the seed of the cell as the claim. -/
def asksBoth : Unit → OracleComp CommittedAsks (Bool × List (Heard Bool Empty Empty.elim) × Unit) :=
  fun _ => do
    let answer ← liftM (CommittedAsks.query (.inl (.inr true)))
    let seed ← liftM (CommittedAsks.query (.inr (answer, [.plain answer])))
    pure (seed, [.plain answer], ())

-- The built player answers the primitive by its own world, and asks no primitive of the ideal
-- game, which has none; it asks the cell at the same claim and heard values, at payloads.
example : Provider.toIdealAtTrivial negation () asksBoth () =
    (fun seed => (seed, [.plain false], ((), ()))) <$>
      liftM (IdealAsks.query (.inr (false, [.plain false]))) := by
  simp [Provider.toIdealAtTrivial, Provider.idealAtTrivialHandler, asksBoth, negation,
    Heard.noHandle]
  rfl

/-! ## The control of the transfer at the trivial provider

The carrying of the committed game onto the ideal game holds at the trivial provider, whose
compiled hearing is the interaction's: after the interaction there is nothing to hear. At a
provider with a label it does not: after the commitment and the coin of the point shape, the
compiled hearing of the hash provider still hears the opening, where the interaction has
ended. -/

/-- Whether a hearing process has ended with a transcript. -/
def ended {Message CoinType Transcript : Type} {Coin : CoinType → Type} :
    Hearing Message CoinType Coin Transcript → Bool
  | .done _ => true
  | _ => false

open DemonstrandumTests.Theory.Provider in
example : ((((point Vec).over fun _ => Digest).hearing false).advance
    [.heard (.oracle () (pack sample)), .coin () 1]).map ended = some true := rfl

open DemonstrandumTests.Theory.Provider in
example : ((((hashProvider Unit (Coin := Positions)).compile (fun _ => 1) (point Vec)).hearing
    false).advance [.heard (.oracle () (pack sample)), .coin () 1]).map ended = some false := by
  simp [Provider.compile, NamedInteraction.over, Hearing.positioned, Hearing.bind,
    Hearing.advance, Heard.named, Heard.handles, Hearing.reading, Hearing.map, point,
    hashProvider, hearList_succ, ended]

-- At the trivial provider, the compiled hearing of the whole shape has ended after the element
-- and the coin, as the interaction has.
example : ((((Provider.trivial BitHash (ZMod 5) Unit fun _ => ZMod 5).compile
    (fun label => label.elim) (whole (ZMod 5))).hearing (1, 2)).advance
      [.heard (.plain 3), .coin () 3]).map ended = some true := by
  rw [Provider.trivial_hearing]
  rfl

/-! ## The route to an ideal game at other payloads -/

open DemonstrandumTests.Theory.Provider in
/-- The ideal game of the point shape at the hash provider, from the ideal game whose payloads are
lists of bits, read at a position with false beyond the list: a vector is carried to the list of
its bits. A list of another length is carried from no vector, so the map is not onto. -/
noncomputable example (drawing : Drawing Unit Positions) (valid : Bool → Prop) :
    Route ((hashProvider Unit).ideal (point Vec) drawing valid)
      [(point Vec).idealGame (Salted (fun _ => Digest) fun _ => Vec)
        (fun _ (bits : List Bool) position => bits.getD position false) drawing valid] :=
  (hashProvider Unit).payloadRoute (point Vec) _ (fun _ => List.ofFn)
    (fun _ vector position => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, position.isLt]
      rfl) drawing valid

end DemonstrandumTests.Theory.Provider.Route
