module

public import QuodSchemes.EqualRatio.Protocol
public import QuodSchemes.EqualRatioLine.Hearing
public import QuodSchemes.EqualRatioLine.Installation
public import QuodLibrary.Transport.Line
import Demonstrandum.Bridge.World.Coins

/-!
# The soundness of equal ratio over the line

The verifier's two programs, read at the wire, are round by round sound for the claims that have a
witness (`record`). The predicate of the record is that the claim has a witness, or that the path
starts with a commitment and a coin at which some response is accepted (`relatedOrPasses`). The
hearing has one block, the coin after a commitment (`path_of_done`, `path_of_coin`). At a claim
with no witness and a commitment, at most one coin has a response that is accepted, since two
would give the multiple (`QuodSchemes.EqualRatio.Protocol.coin_eq_of_not_related`); a uniform field
element is that coin with the chance one over the number of elements (`bound_after_commitment`).

With the record, the line's theorem of soundness gives the goal at every width of the slot whose
bytes reduce to the number of elements of a presented field (`soundHolds`, `sound_holds`): the
error is the queries and one, times the ratio of the bias of a slot, over the number of elements.

SKELETON: real.
-/

namespace QuodSchemes.EqualRatioLine

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodLibrary.Arithmetic (Presented carrier)

@[expose] public section

variable {width : Nat} (checked : (vocabulary width).check = .ok ())
  (F : Type) [Field F] [DecidableEq F] (presented : Presented F)

/-! ## The paths of the hearing -/

/-- The hearing after a commitment and a coin: a response heard, and the three as the
transcript. -/
def afterCoin (a b coin : F) : Hearing (Val (carrier F)) (CoinTypeOf (vocabulary width))
    (CoinOf (interpretation width checked F presented)) (Val (carrier F)) :=
  .hear fun second => match readField second with
    | some response => .done (ofTranscript a b coin response)
    | none => .reject

/-- The hearing after a first message. -/
def afterFirst (first : Val (carrier F)) : Hearing (Val (carrier F)) (CoinTypeOf (vocabulary width))
    (CoinOf (interpretation width checked F presented)) (Val (carrier F)) :=
  match readCommit first with
  | some (a, b) => .coin fieldCoin fun coin : F => afterCoin checked F presented a b coin
  | none => .reject

/-- The hearing in the two steps above. -/
theorem hearing_steps (stated : El (carrier F) claimG) :
    (interaction checked F presented).hearing stated = .hear (afterFirst checked F presented) := by
  rw [hearing_eq]
  refine congrArg Hearing.hear (funext fun first => ?_)
  unfold afterFirst afterCoin
  rcases readCommit first with _ | ⟨a, b⟩ <;> rfl

/-- **The only path that ends with a transcript**: a commitment, a coin of the field and a
response, and the transcript is the three. -/
theorem path_of_done {stated : El (carrier F) claimG}
    {path : Path (Val (carrier F)) (CoinTypeOf (vocabulary width))
      (CoinOf (interpretation width checked F presented))}
    {transcript : Val (carrier F)}
    (found : ((interaction checked F presented).hearing stated).advance path =
      some (.done transcript)) :
    ∃ (first second : Val (carrier F)) (a b coin response : F),
      path = [.heard first, .coin fieldCoin coin, .heard second] ∧
        readCommit first = some (a, b) ∧ transcript = ofTranscript a b coin response := by
  rw [hearing_steps] at found
  rcases path with _ | ⟨step, rest⟩
  · cases found
  rcases step with first | ⟨type, value⟩
  swap
  · cases found
  change (afterFirst checked F presented first).advance rest = _ at found
  unfold afterFirst at found
  split at found
  swap
  · rcases rest with _ | ⟨step, rest⟩ <;> cases found
  rename_i a b reads
  rcases rest with _ | ⟨step, rest⟩
  · cases found
  rcases step with second | ⟨type, coin⟩
  · cases found
  change (if same : type = fieldCoin then
    (afterCoin checked F presented a b (show CoinOf (interpretation width checked F presented)
      fieldCoin from same ▸ coin)).advance rest else none) = _ at found
  split at found
  swap
  · cases found
  rename_i same
  subst same
  rcases rest with _ | ⟨step, rest⟩
  · cases found
  rcases step with second | ⟨type, value⟩
  swap
  · cases found
  change (match readField second with
    | some response => Hearing.done (ofTranscript a b coin response)
    | none => Hearing.reject).advance rest = _ at found
  split at found
  swap
  · rcases rest with _ | ⟨step, rest⟩ <;> cases found
  rename_i response _
  rcases rest with _ | ⟨step, rest⟩
  · cases found
    exact ⟨first, second, a, b, coin, response, rfl, reads, rfl⟩
  · cases found

/-- **The only path after which the hearing stands at a coin**: one commitment. -/
theorem path_of_coin {stated : El (carrier F) claimG}
    {path : Path (Val (carrier F)) (CoinTypeOf (vocabulary width))
      (CoinOf (interpretation width checked F presented))}
    {hearing : Hearing (Val (carrier F)) (CoinTypeOf (vocabulary width))
      (CoinOf (interpretation width checked F presented)) (Val (carrier F))}
    (found : ((interaction checked F presented).hearing stated).advance path = some hearing)
    (coin : hearing.atCoin = true) :
    ∃ (first : Val (carrier F)) (a b : F), path = [.heard first] ∧
      readCommit first = some (a, b) ∧
        hearing = .coin fieldCoin fun coin : F => afterCoin checked F presented a b coin := by
  rw [hearing_steps] at found
  rcases path with _ | ⟨step, rest⟩
  · cases found
    cases coin
  rcases step with first | ⟨type, value⟩
  swap
  · cases found
  change (afterFirst checked F presented first).advance rest = _ at found
  unfold afterFirst at found
  split at found
  swap
  · rcases rest with _ | ⟨step, rest⟩
    · cases found
      cases coin
    · cases found
  rename_i a b reads
  rcases rest with _ | ⟨step, rest⟩
  · cases found
    exact ⟨first, a, b, rfl, reads, rfl⟩
  rcases step with second | ⟨type, value⟩
  · cases found
  change (if same : type = fieldCoin then
    (afterCoin checked F presented a b (show CoinOf (interpretation width checked F presented)
      fieldCoin from same ▸ value)).advance rest else none) = _ at found
  split at found
  swap
  · cases found
  rename_i same
  subst same
  rcases rest with _ | ⟨step, rest⟩
  · cases found
    cases coin
  rcases step with second | ⟨type, value'⟩
  swap
  · cases found
  change (match readField second with
    | some response => Hearing.done (ofTranscript a b value response)
    | none => Hearing.reject).advance rest = _ at found
  split at found <;> rcases rest with _ | ⟨step, rest⟩ <;> cases found <;> cases coin

/-! ## The record -/

/-- The predicate of the record: the claim has a witness, or the path starts with a commitment and
a coin at which some response is accepted. -/
def relatedOrPasses (stated : El (carrier F) claimG)
    (path : Path (Val (carrier F)) (CoinTypeOf (vocabulary width))
      (CoinOf (interpretation width checked F presented))) (_ : Unit) : Prop :=
  (∃ x : F, relates (interpretation width checked F presented) SameRatio.linked []
      [encode (carrier F) claimG stated, ofField x]) ∨
    ∃ (first : Val (carrier F)) (a b coin response : F)
      (rest : Path (Val (carrier F)) (CoinTypeOf (vocabulary width))
        (CoinOf (interpretation width checked F presented))),
      readCommit first = some (a, b) ∧
        (interaction checked F presented).accepts stated (ofTranscript a b coin response) () ∧
          path = .heard first :: .coin fieldCoin coin :: rest

/-- **The bound of the block after a commitment**: the predicate holds after the coin and not
before it only where the claim has no witness and the coin has a response that is accepted, which
at most one coin has. -/
theorem bound_after_commitment
    [samplers : ∀ type, SampleableType (CoinOf (interpretation width checked F presented) type)]
    (stated : El (carrier F) claimG) (first : Val (carrier F)) (a b : F)
    (reads : readCommit first = some (a, b)) :
    Pr{let drawn ← Hearing.block (Hearing.coin fieldCoin fun coin : F =>
        afterCoin checked F presented a b coin)}[
      ∃ candidate, relatedOrPasses checked F presented stated ([.heard first] ++ drawn.1)
          candidate ∧
        ¬ ∃ before, (Backward.unit (Val (carrier F)) (CoinTypeOf (vocabulary width))
            (CoinOf (interpretation width checked F presented)) (El (carrier F) claimG)).along
              stated [.heard first] drawn.1 candidate = some before ∧
          relatedOrPasses checked F presented stated [.heard first] before] ≤
      1 / (presented.ranked.size : ENNReal) := by
  have block : Hearing.block (Hearing.coin fieldCoin fun coin : F =>
        afterCoin checked F presented a b coin) =
      (fun coin : CoinOf (interpretation width checked F presented) fieldCoin =>
        (([.coin fieldCoin coin] : Path (Val (carrier F))
          (CoinTypeOf (vocabulary width)) (CoinOf (interpretation width checked F presented))),
        afterCoin checked F presented a b coin)) <$>
          ($ᵗ (CoinOf (interpretation width checked F presented) fieldCoin)) := by
    simp only [Hearing.block, map_eq_bind_pure_comp]
    rfl
  rw [block, prEvent_map]
  obtain ⟨g, h, u, v, rfl⟩ := claimAt_surjective stated
  by_cases held : ∃ x : F, relates (interpretation width checked F presented) SameRatio.linked []
      [encode (carrier F) claimG (claimAt g h u v), ofField x]
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun coin event => ?_) zero_le
    obtain ⟨_, _, fresh⟩ := event
    exact fresh ⟨(), Backward.unit_along _ _ _ _, .inl held⟩
  have unrelated : ¬ QuodSchemes.EqualRatio.Protocol.related F ⟨g, h, u, v⟩ () :=
    fun ⟨x, related⟩ => held ⟨x, (relates_iff checked F presented g h u v x).mpr related⟩
  by_cases one : ∃ coin response : F, (interaction checked F presented).accepts
      (claimAt g h u v) (ofTranscript a b coin response) ()
  · obtain ⟨one, response, passes⟩ := one
    refine le_of_le_of_eq (b := Pr{let coin ← $ᵗ (CoinOf (interpretation width checked F
      presented) fieldCoin)}[coin = one]) (prEvent_mono _ _ _ fun coin event => ?_)
      (@Ranked.drawn_one F _ (samplers fieldCoin) presented.ranked one)
    obtain ⟨_, after, _⟩ := event
    rcases after with related | ⟨other, a', b', coin', response', rest, reads', passes', same⟩
    · exact absurd related held
    · obtain ⟨front, tail⟩ := List.cons.inj same
      obtain ⟨said, -⟩ := List.cons.inj tail
      obtain rfl : coin = coin' := eq_of_heq (Path.Step.coin.inj said).2
      obtain rfl : first = other := Path.Step.heard.inj front
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (reads.symm.trans reads'))
      exact QuodSchemes.EqualRatio.Protocol.coin_eq_of_not_related unrelated
        ((accepted_iff checked F presented g h u v a b coin response').mp passes')
        ((accepted_iff checked F presented g h u v a b one response).mp passes)
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun coin event => one ?_) zero_le
    obtain ⟨_, after, _⟩ := event
    rcases after with related | ⟨other, a', b', coin', response', rest, reads', passes', same⟩
    · exact absurd related held
    · obtain ⟨front, -⟩ := List.cons.inj same
      obtain rfl : first = other := Path.Step.heard.inj front
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (reads.symm.trans reads'))
      exact ⟨coin', response', passes'⟩

/-- **The record of soundness of equal ratio over the line**: the verifier's two programs, read at
the wire, are round by round sound for the claims that have a witness, with the error one over the
number of elements at every block. -/
noncomputable def record
    [samplers : ∀ type, SampleableType (CoinOf (interpretation width checked F presented) type)] :
    RoundByRound (interaction checked F presented)
      (fun stated (_ : Unit) => ∃ x : F, relates (interpretation width checked F presented)
        SameRatio.linked [] [encode (carrier F) claimG stated, ofField x])
      (fun _ (_ : Unit) => True) (Backward.unit _ _ _ _)
      (fun _ _ => 1 / (presented.ranked.size : ENNReal)) where
  holds := relatedOrPasses checked F presented
  start := fun _ _ held => ⟨(), rfl, held.resolve_right fun
    ⟨_, _, _, _, _, _, _, _, empty⟩ => by cases empty⟩
  heard := fun _ path _ _ held => ⟨(), rfl, held.imp_right fun
    ⟨first, a, b, coin, response, rest, reads, passes, same⟩ => by
      rcases path with _ | ⟨step, _ | ⟨second, path⟩⟩
      · simp at same
      · simp at same
      · simp only [List.cons_append, List.cons.injEq] at same
        exact ⟨first, a, b, coin, response, path, reads, passes, by rw [same.1, same.2.1]⟩⟩
  finish := fun stated path transcript _ _ found accepted _ => ⟨(), rfl, by
    obtain ⟨first, second, a, b, coin, response, rfl, reads, rfl⟩ :=
      path_of_done checked F presented found
    exact .inr ⟨first, a, b, coin, response, _, reads, accepted, rfl⟩⟩
  bound := fun stated path hearing found atCoin => by
    obtain ⟨first, a, b, rfl, reads, rfl⟩ := path_of_coin checked F presented found atCoin
    exact bound_after_commitment checked F presented stated first a b reads

/-! ## The goal -/

variable [SampleableType F]

/-- **The goal of soundness of equal ratio over the line**, at every width of the slot whose bytes
reduce to the number of elements of the presented field: a claim with no witness is accepted with
at most the chance of the queries and one, times the ratio of the bias of a slot, over the number
of elements. -/
theorem soundHolds (decided : Decided width) (fits : reduces width presented.ranked.size = true)
    [samplers : ∀ type,
      SampleableType (CoinOf (interpretation width decided.checked F presented) type)] :
    GoalStatement (assembly width decided.checked F presented).deployments
      (model width decided.checked F presented) (scheme width presented.ranked.size)
      ⟨0, Nat.zero_lt_two⟩ := by
  let : ∀ type, SampleableType
      (CoinOf (table decided F presented).model.interpretation type) := samplers
  refine goal_of_line (table decided F presented) (scheme width presented.ranked.size)
    ⟨0, Nat.zero_lt_two⟩ rfl rfl rfl
    (lineDeployed _ (table_installed decided F presented) (read decided F presented) _)
    (written decided.checked F presented) _ (record decided.checked F presented) 1
    (atMost decided.checked F presented)
    (1 / (presented.ranked.size : ENNReal)) (fun _ _ => le_rfl) (fun _ => Iff.rfl) fun budget =>
      ⟨_, errorAt_sound width (pos_of_reduces fits) budget, ?_⟩
  rw [pow_one, Nat.cast_add, Nat.cast_one]
  rfl

/-- **The statement of the goal of soundness of equal ratio over the line**, at the scheme's
assembly. -/
theorem sound_holds (decided : Decided width) (fits : reduces width presented.ranked.size = true) :
    statement width decided.checked F presented (request width) ⟨0, Nat.zero_lt_two⟩ := by
  refine (statement_iff decided F presented fits _ _).mpr ⟨rfl, ?_⟩
  let : ∀ type, SampleableType
      (CoinOf (interpretation width decided.checked F presented) type) :=
    (sampling width decided.checked F presented).uniform
  exact soundHolds F presented decided fits

end

end QuodSchemes.EqualRatioLine
