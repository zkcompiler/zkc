module

public import Demonstrandum.Theory.StateRestoration.Bound
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Card
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.ProbabilityBounds
import Mathlib.Algebra.Field.ZMod

/-! A three-move protocol over a finite field, as an interaction of the theory. A claim is two
bases and two values, related where one value is the same multiple of both bases. The prover
commits to two values, the verifier says a coin, and the prover responds with one value, which
the verifier checks against both bases.

The round-by-round record has the error one over the size of the field at every block: where
the claim is not related, at most one coin has a response that passes with a given
commitment, since two would give the multiple. A drawing whose seed is the first coin of a
block, and which gives no later coin of the block, is within the ratio one: a drawing that
gives coins, where the test of interactions has one that gives none. With one block on every
path, the route to state restoration bounds the game: no player that asks a number of cells
wins with more than that number and one, over the size of the field. -/

namespace DemonstrandumTests.Theory.EqualRatio

open Demonstrandum Quod.Datum OracleSpec OracleComp

@[expose] public section

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-- A claim: two bases and two values. -/
structure Claim where
  g : F
  h : F
  u : F
  v : F
  deriving DecidableEq

/-- What the prover says. -/
inductive Said where
  | commitment (a b : F)
  | response (z : F)
  deriving DecidableEq

/-- A transcript. -/
structure Transcript where
  a : F
  b : F
  c : F
  z : F

/-- The verifier hears a commitment, says a coin and hears a response. -/
def hearing : Hearing (Said F) Unit (fun _ => F) (Transcript F) :=
  .hear fun
    | .commitment a b => .coin () fun c => .hear fun
      | .response z => .done ⟨a, b, c, z⟩
      | .commitment _ _ => .reject
    | .response _ => .reject

/-- One value is the same multiple of both bases. -/
def related (claim : Claim F) (_ : Unit) : Prop :=
  ∃ x, claim.u = x * claim.g ∧ claim.v = x * claim.h

/-- The check of a transcript: the response times each base is the commitment of that base
plus the coin times the value of that base. -/
def checks (claim : Claim F) (transcript : Transcript F) : Prop :=
  transcript.z * claim.g = transcript.a + transcript.c * claim.u ∧
    transcript.z * claim.h = transcript.b + transcript.c * claim.v

/-- The protocol as an interaction: the hearing process at every claim, and a decision that
accepts a transcript that passes the check. -/
def interaction : Interaction (Said F) Unit (fun _ => F) (Claim F) (Transcript F) Unit where
  hearing := fun _ => hearing F
  accepts := fun claim transcript _ => checks F claim transcript

/-- Backward maps that keep the candidate, a unit: the instance of soundness. -/
def keeps : Backward (Said F) Unit (fun _ => F) (Claim F) Unit Unit Unit Unit where
  step := fun _ _ _ candidate => some candidate
  first := fun _ candidate => some candidate
  last := fun _ _ _ witness => some witness

/-! ## The hearing process -/

-- A response heard first is a rejection, as is a second commitment where the response is due.
example (z : F) : (hearing F).advance [.heard (.response z)] = some .reject := rfl
example (a b c a' b' : F) :
    (hearing F).advance [.heard (.commitment a b), .coin () c, .heard (.commitment a' b')] =
      some .reject := rfl

-- After a commitment the process stands at a coin, and a coin where a value is heard is no
-- step of it.
example (a b : F) :
    ((hearing F).advance [.heard (.commitment a b)]).map (·.atCoin) = some true := rfl
example (c : F) : ((hearing F).advance [.coin () c]).isNone = true := rfl

-- A commitment, a coin and a response end with the transcript of the three.
example (a b c z : F) :
    (hearing F).advance [.heard (.commitment a b), .coin () c, .heard (.response z)] =
      some (.done ⟨a, b, c, z⟩) := rfl

-- A commitment is followed by a coin: the process has no bound of zero blocks.
example : ¬ (hearing F).blocksAtMost 0 := fun held => held (.commitment 0 0)

/-! ## The round-by-round record -/

variable {F}

/-- The predicate of the record: the claim is related, or the path is a commitment and a coin
at which some response passes the check, or it is a commitment, a coin and a response that
pass. -/
def relatedOrPasses (claim : Claim F) (path : Path (Said F) Unit (fun _ => F)) (_ : Unit) :
    Prop :=
  related F claim () ∨ ∃ a b c z, checks F claim ⟨a, b, c, z⟩ ∧
    (path = [.heard (.commitment a b), .coin () c] ∨
      path = [.heard (.commitment a b), .coin () c, .heard (.response z)])

omit [Fintype F] [DecidableEq F] [SampleableType F] in
/-- The one fact of the protocol: where a claim is not related, two coins with responses that
pass with one commitment are the same coin, since otherwise the difference of the responses
over the difference of the coins is the multiple. -/
theorem coin_eq_of_not_related {claim : Claim F} (unrelated : ¬ related F claim ())
    {a b c c' z z' : F} (first : checks F claim ⟨a, b, c, z⟩)
    (second : checks F claim ⟨a, b, c', z'⟩) : c = c' := by
  by_contra different
  apply unrelated
  have nonzero : c - c' ≠ 0 := sub_ne_zero.mpr different
  obtain ⟨firstOfG, firstOfH⟩ := first
  obtain ⟨secondOfG, secondOfH⟩ := second
  simp only at firstOfG firstOfH secondOfG secondOfH
  refine ⟨(z - z') / (c - c'), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff nonzero]
    linear_combination secondOfG - firstOfG
  · rw [div_mul_eq_mul_div, eq_div_iff nonzero]
    linear_combination secondOfH - firstOfH

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] in
/-- The only path that ends with a transcript is its commitment, its coin and its
response. -/
theorem path_of_advance_done {path : Path (Said F) Unit (fun _ => F)}
    {transcript : Transcript F} (found : (hearing F).advance path = some (.done transcript)) :
    path = [.heard (.commitment transcript.a transcript.b), .coin () transcript.c,
      .heard (.response transcript.z)] := by
  rcases path with _ | ⟨⟨⟨a, b⟩ | ⟨z⟩⟩ | ⟨⟨⟩, c⟩, _ | ⟨⟨⟨a', b'⟩ | ⟨z'⟩⟩ | ⟨⟨⟩, c'⟩,
    _ | ⟨⟨⟨a'', b''⟩ | ⟨z''⟩⟩ | ⟨⟨⟩, c''⟩, _ | ⟨step, rest⟩⟩⟩⟩
  all_goals simp [hearing, Hearing.advance] at found
  subst found
  rfl

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] in
/-- The only paths after which the process stands at a coin are a commitment. -/
theorem path_of_advance_coin {path : Path (Said F) Unit (fun _ => F)}
    {after : Hearing (Said F) Unit (fun _ => F) (Transcript F)}
    (found : (hearing F).advance path = some after) (coin : after.atCoin = true) :
    ∃ a b, path = [.heard (.commitment a b)] := by
  rcases path with _ | ⟨⟨⟨a, b⟩ | ⟨z⟩⟩ | ⟨⟨⟩, c⟩, _ | ⟨⟨⟨a', b'⟩ | ⟨z'⟩⟩ | ⟨⟨⟩, c'⟩,
    _ | ⟨⟨⟨a'', b''⟩ | ⟨z''⟩⟩ | ⟨⟨⟩, c''⟩, _ | ⟨step, rest⟩⟩⟩⟩
  all_goals simp [hearing, Hearing.advance] at found
  all_goals subst found; simp_all [Hearing.atCoin]

omit [Field F] [Fintype F] [DecidableEq F] [SampleableType F] in
/-- The maps that keep the candidate take it back along any segment. -/
theorem keeps_along (claim : Claim F) (segment before : Path (Said F) Unit (fun _ => F))
    (candidate : Unit) : (keeps F).along claim before segment candidate = some candidate := by
  induction segment generalizing before with
  | nil => rfl
  | cons step rest kept =>
    show ((keeps F).along claim (before ++ [step]) rest candidate).bind _ = _
    rw [kept]
    rfl

omit [DecidableEq F] in
/-- The bound of the block after a commitment: the predicate holds after the coin and not
before it only where the claim is not related and the coin has a response that passes, which
is at most one coin. -/
theorem bound_after_commitment (claim : Claim F) (a b : F) :
    Pr{let drawn ← Hearing.block (Coin := fun _ => F) (Hearing.coin () fun c => Hearing.hear fun
        | .response z => .done (⟨a, b, c, z⟩ : Transcript F)
        | .commitment _ _ => .reject)}[
      ∃ candidate, relatedOrPasses claim ([.heard (.commitment a b)] ++ drawn.1) candidate ∧
        ¬ ∃ before, (keeps F).along claim [.heard (.commitment a b)] drawn.1 candidate =
          some before ∧ relatedOrPasses claim [.heard (.commitment a b)] before] ≤
      1 / Fintype.card F := by
  refine le_of_eq_of_le (b := Pr{let c ← $ᵗ F}[
    (related F claim () ∨ ∃ z, checks F claim ⟨a, b, c, z⟩) ∧ ¬ related F claim ()])
    (by simp [Hearing.block, keeps_along, relatedOrPasses]) ?_
  by_cases one : ∃ c, ¬ related F claim () ∧ ∃ z, checks F claim ⟨a, b, c, z⟩
  · obtain ⟨c, unrelated, z, passes⟩ := one
    calc _ ≤ Pr{let x ← $ᵗ F}[x = c] := prEvent_mono _ _ _ fun x event => by
          obtain ⟨held | ⟨z', passes'⟩, -⟩ := event
          · exact absurd held unrelated
          · exact coin_eq_of_not_related unrelated passes' passes
      _ = _ := by rw [SampleableType.prEvent_uniformSample_eq_singleton, one_div]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun x event => one ?_) zero_le
    obtain ⟨held | ⟨z', passes'⟩, unrelated⟩ := event
    · exact absurd held unrelated
    · exact ⟨x, unrelated, z', passes'⟩

variable (F)

/-- The protocol is round by round sound with the error one over the size of the field at
every block. The predicate is `relatedOrPasses`: a heard value keeps it, at the empty path it
is the relation, an accepted transcript passes, and the one block goes from not related to a
passing response at one coin at most. -/
noncomputable def sound :
    RoundByRound (interaction F) (related F) (fun _ (_ : Unit) => True) (keeps F)
      (fun _ _ => (1 : ENNReal) / Fintype.card F) where
  holds := relatedOrPasses
  start := fun _ candidate held => ⟨candidate, rfl, by
    rcases held with held | ⟨a, b, c, z, -, empty | empty⟩
    · exact held
    all_goals simp at empty⟩
  heard := fun _ path _ candidate held => ⟨candidate, rfl, by
    rcases held with held | ⟨a, b, c, z, passes, extended | extended⟩
    · exact Or.inl held
    · have last := (List.append_inj' (s₂ := ([.heard (.commitment a b)] : Path (Said F) Unit
        (fun _ => F))) extended rfl).2
      simp at last
    · obtain ⟨rfl, -⟩ := List.append_inj' (s₂ := ([.heard (.commitment a b), .coin () c] :
        Path (Said F) Unit (fun _ => F))) extended rfl
      exact Or.inr ⟨a, b, c, z, passes, Or.inl rfl⟩⟩
  finish := fun _ _ transcript _ _ found accepted _ =>
    ⟨(), rfl, Or.inr ⟨transcript.a, transcript.b, transcript.c, transcript.z, accepted,
      Or.inr (path_of_advance_done found)⟩⟩
  bound := fun claim _ _ found coin => by
    obtain ⟨a, b, rfl⟩ := path_of_advance_coin found coin
    simp only [interaction, hearing, Hearing.advance] at found
    cases found
    exact bound_after_commitment claim a b

/-! ## A drawing with one coin a block -/

/-- The drawing of a model whose blocks have one coin: the seed of a cell is the first coin of
a block, and a later coin of the same block has no draw. Within the ratio one at every hearing
process that stands at a coin: a block of one coin is drawn as a uniform coin, and a block of
more coins is a rejection, which adds nothing. It is a drawing of any type of coin that can
be sampled. -/
noncomputable def oneCoin (F : Type) [SampleableType F] : Drawing Unit (fun _ => F) where
  Seed := F
  draw := fun index _ seed => if index = 0 then some seed else none
  ratio := 1
  within := fun hearing starts event => by
    cases hearing with
    | coin type next =>
      cases type
      rw [one_mul, ← bind_pure ($ᵗ F), Hearing.block]
      refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun value => ?_
      classical
      rw [prEvent_pure]
      split_ifs with drawn
      · obtain ⟨coins, after, found, held⟩ := drawn
        cases next_is : next value <;> simp_all [Hearing.blockFrom, Hearing.block]
      · exact zero_le
    | done _ | reject | hear _ => simp [Hearing.atCoin] at starts

omit [Fintype F] [DecidableEq F] [SampleableType F] in
/-- No path of the protocol has more than one block: the coin is the only one. -/
theorem oneBlock (claim : Claim F) : ((interaction F).hearing claim).blocksAtMost 1 := by
  rintro (⟨a, b⟩ | z) <;> simp [Hearing.blocksAtMost, Hearing.blocksInside]
  rintro _ (_ | _) <;> trivial

-- The first coin of a block is the seed, and a later coin of the same block has no draw.
example (seed : F) : (oneCoin F).draw 0 () seed = some seed := rfl
example (seed : F) : (oneCoin F).draw 1 () seed = none := rfl

-- So the block after a commitment is the seed, and a block of two coins is a rejection.
example (a b seed : F) :
    (((hearing F).advance [.heard (.commitment a b)]).bind fun after =>
      after.blockFrom (oneCoin F).draw 0 seed).map (·.1) = some [.coin () seed] := rfl
example (seed : F) :
    (Hearing.coin () fun _ => Hearing.coin () fun _ => .done () :
      Hearing Unit Unit (fun _ => F) Unit).blockFrom (oneCoin F).draw 0 seed = none := rfl

-- The replay of a commitment and a response from a table: the coin is the seed of the cell
-- at the commitment.
example (cell : List (Said F) → F) (a b z : F) :
    (replay (oneCoin F).draw (fun heard => (pure (cell heard) : Id F)) (hearing F) []
      [.commitment a b, .response z]).run =
      some ([.heard (.commitment a b), .coin () (cell [.commitment a b]), .heard (.response z)],
        ⟨a, b, cell [.commitment a b], z⟩) := by
  simp [replay, settle, hearing, Hearing.blockFrom, oneCoin]

/-! ## The bound of the game -/

-- The route from the three: no player that asks a number of cells wins the game of state
-- restoration with more than that number and the one block, times the ratio and the error.
noncomputable example :
    ((interaction F).stateRestoration (oneCoin F) (related F) (fun _ (_ : Unit) => True)
      (keeps F).extract).bounded
      fun budget => ((budget cells + 1 : Nat) : ENNReal) * (1 * ((1 : ENNReal) / Fintype.card F)) :=
  (sound F).stateRestoration (oneCoin F) 1 (oneBlock F) _ fun _ _ => le_rfl

-- The same bound in plain form: no player that asks a number of cells wins with more than
-- that number and one, over the size of the field.
example :
    ((interaction F).stateRestoration (oneCoin F) (related F) (fun _ (_ : Unit) => True)
      (keeps F).extract).bounded
      fun budget => ((budget cells + 1 : Nat) : ENNReal) / Fintype.card F :=
  fun budget player within =>
    ((sound F).stateRestoration (oneCoin F) 1 (oneBlock F) _ (fun _ _ => le_rfl) budget player
      within).trans (le_of_eq (by show _ * (1 * _) = _; rw [one_mul, mul_one_div]))

end

/-! ## At the field of five elements -/

/-- Five is prime, so its integers modulo it are a field. -/
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

-- The claim `(1, 2, 3, 1)` is related by three, and the honest transcript of the commitment
-- `(4, 3)`, that is four times the bases, passes at the coin two.
example : related (ZMod 5) ⟨1, 2, 3, 1⟩ () := ⟨3, by decide, by decide⟩
example : checks (ZMod 5) ⟨1, 2, 3, 1⟩ ⟨4, 3, 2, 0⟩ := ⟨by decide, by decide⟩

-- The claim `(1, 2, 3, 2)` is not related, and with the commitment `(4, 3)` a response passes
-- at the coin zero, and none at the coin one.
example : ¬ related (ZMod 5) ⟨1, 2, 3, 2⟩ () := by
  unfold related
  decide
example : checks (ZMod 5) ⟨1, 2, 3, 2⟩ ⟨4, 3, 0, 4⟩ := ⟨by decide, by decide⟩
example : ∀ z, ¬ checks (ZMod 5) ⟨1, 2, 3, 2⟩ ⟨4, 3, 1, z⟩ := by
  unfold checks
  decide

end DemonstrandumTests.Theory.EqualRatio
