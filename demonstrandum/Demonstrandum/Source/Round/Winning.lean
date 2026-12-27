module

public import Demonstrandum.Theory.Compose.Iterate
public import Demonstrandum.Theory.Compose.Export
import Demonstrandum.Theory.StateRestoration.Replay
import Demonstrandum.Theory.Bounds

/-!
# The record of an interaction, read off its hearing

A round-by-round record needs a condition at every path. The least one is read off the
interaction and its errors, and no path is taken apart. A hearing is *winning*
(`Hearing.Winning`) where its errors do not account for what may come of it. At an end that is where
the end wins, at a message where some message makes it so, and at a coin where the block of coins,
drawn uniformly, leaves it winning with a chance above the block's error.

So an interaction has a record at an error of each block exactly for the claims at which its
hearing is not winning, and what an author owes is that a winning hearing has a valid claim
(`RoundByRound.ofWinning`). An error is given by the number of messages heard before its block.

A bound on the blocks of a hearing is at least the blocks along a path that the hearing follows
to a coin (`Hearing.blocks_along`), which is how a control of such a bound is read off one run.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} [∀ type, SampleableType (Coin type)]
  {View Later : Type}

/-- The error that stands at a hearing: at a coin that of its block, and none elsewhere. -/
def Hearing.charge (errors : Nat → ENNReal) : Hearing Message CoinType Coin View → ENNReal
  | .coin _ _ => errors 0
  | _ => 0

/-- **What the block of a hearing leaves**, drawn with its coins: whether the hearing after the
block is winning. `errors` is the error of a block by the number of messages heard before it. -/
noncomputable def Hearing.leaves (wins : View → Prop) :
    (errors : Nat → ENNReal) → Hearing Message CoinType Coin View → ProbComp Prop
  | _, .done view => pure (wins view)
  | _, .reject => pure False
  | errors, .hear next => pure (∃ message, (next message).charge (errors <| · + 1) <
      Pr{let won ← Hearing.leaves wins (errors <| · + 1) (next message)}[won])
  | errors, .coin type next => ($ᵗ (Coin type)) >>= fun value =>
      Hearing.leaves wins errors (next value)

/-- **A hearing is winning** where its block leaves it winning with a chance above the error that
stands there. -/
def Hearing.Winning (wins : View → Prop) (errors : Nat → ENNReal)
    (hearing : Hearing Message CoinType Coin View) : Prop :=
  hearing.charge errors < Pr{let won ← hearing.leaves wins errors}[won]

end

public section

variable {Message CoinType : Type} {Coin : CoinType → Type} [∀ type, SampleableType (Coin type)]
  {View Later : Type} {wins : View → Prop} {errors : Nat → ENNReal}

/-- A proposition drawn after a first draw is no likelier than another that is likelier after each
first result. -/
theorem prEvent_bind_mono {α : Type} (first : ProbComp α) {after other : α → ProbComp Prop}
    (each : ∀ value, Pr{let held ← after value}[held] ≤ Pr{let held ← other value}[held]) :
    Pr{let held ← first >>= after}[held] ≤ Pr{let held ← first >>= other}[held] := by
  simpa using prEvent_bind_mono_of_forall_le first after other (fun held => held)
    (fun held => held) (by simpa using each)

theorem prEvent_bind_congr {α : Type} (first : ProbComp α) {after other : α → ProbComp Prop}
    (each : ∀ value, Pr{let held ← after value}[held] = Pr{let held ← other value}[held]) :
    Pr{let held ← first >>= after}[held] = Pr{let held ← first >>= other}[held] :=
  le_antisymm (prEvent_bind_mono first fun value => (each value).le)
    (prEvent_bind_mono first fun value => (each value).ge)

theorem Hearing.winning_pure {holds : Prop} :
    0 < Pr{let won ← (pure holds : ProbComp Prop)}[won] ↔ holds := by
  classical
  rw [prEvent_pure_prop]
  by_cases held : holds <;> simp [held]

@[simp] theorem Hearing.winning_done {view : View} :
    (Hearing.done view : Hearing Message CoinType Coin View).Winning wins errors ↔ wins view :=
  Hearing.winning_pure

@[simp] theorem Hearing.winning_reject :
    ¬ (Hearing.reject : Hearing Message CoinType Coin View).Winning wins errors :=
  fun won => Hearing.winning_pure.mp won

@[simp] theorem Hearing.winning_hear {next : Message → Hearing Message CoinType Coin View} :
    (Hearing.hear next).Winning wins errors ↔
      ∃ message, (next message).Winning wins (errors <| · + 1) :=
  Hearing.winning_pure

theorem Hearing.winning_congr {hearing : Hearing Message CoinType Coin View}
    {other : Nat → ENNReal} (same : errors = other) (won : hearing.Winning wins errors) :
    hearing.Winning wins other :=
  same ▸ won

omit [∀ type, SampleableType (Coin type)] in
theorem Hearing.charge_map (change : View → Later) (hearing : Hearing Message CoinType Coin View) :
    (hearing.map change).charge errors = hearing.charge errors := by
  cases hearing <;> rfl

omit [∀ type, SampleableType (Coin type)] in
/-- The error at a block's start is that of the block. -/
theorem Hearing.charge_of_atCoin {hearing : Hearing Message CoinType Coin View}
    (atCoin : hearing.atCoin = true) : hearing.charge errors = errors 0 := by
  cases hearing with
  | coin => rfl
  | done | reject | hear => cases atCoin

/-- What a hearing leaves with its transcript through a function. -/
theorem Hearing.leaves_map {wins : Later → Prop} (change : View → Later) :
    (hearing : Hearing Message CoinType Coin View) → (errors : Nat → ENNReal) →
    (hearing.map change).leaves wins errors = hearing.leaves (wins ∘ change) errors
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, errors => by
    simp only [Hearing.map, Hearing.leaves, Hearing.charge_map,
      Hearing.leaves_map change (next _)]
  | .coin type next, errors => congrArg (_ >>= ·) (funext fun value =>
      Hearing.leaves_map change (next value) errors)

theorem Hearing.winning_map {wins : Later → Prop} (change : View → Later)
    (hearing : Hearing Message CoinType Coin View) :
    (hearing.map change).Winning wins errors ↔ hearing.Winning (wins ∘ change) errors := by
  unfold Hearing.Winning
  rw [Hearing.charge_map, Hearing.leaves_map]

/-- **What a hearing leaves is whether the hearing after its block is winning**, as likely. -/
theorem Hearing.leaves_block (hearing : Hearing Message CoinType Coin View) :
    Pr{let won ← hearing.leaves wins errors}[won] =
      Pr{let drawn ← hearing.block}[drawn.2.Winning wins errors] := by
  have still {hearing : Hearing Message CoinType Coin View} {holds : Prop}
      (left : hearing.leaves wins errors = pure holds) (block : hearing.block = pure ([], hearing))
      (same : hearing.Winning wins errors ↔ holds) :
      Pr{let won ← hearing.leaves wins errors}[won] =
        Pr{let drawn ← hearing.block}[drawn.2.Winning wins errors] := by
    rw [left, block, map_pure, propext same]
  induction hearing with
  | done view => exact still rfl rfl Hearing.winning_done
  | reject => exact still rfl rfl (iff_of_false Hearing.winning_reject id)
  | hear next _ => exact still rfl rfl Hearing.winning_hear
  | coin type next inner =>
    have drawn : (Hearing.coin type next).block = ($ᵗ (Coin type)) >>= fun value =>
        (fun drawn => (.coin type value :: drawn.1, drawn.2)) <$> (next value).block := by
      simp only [Hearing.block, map_eq_bind_pure_comp]
      rfl
    rw [drawn, map_bind]
    refine prEvent_bind_congr _ fun value => (inner value).trans ?_
    rw [Functor.map_map]

variable [DecidableEq CoinType] {Claim Transcript Output Given : Type}

/-- **The record read off an interaction and its errors**: an interaction has a round-by-round
record of soundness at an error of each block where a claim is valid at which its hearing is
winning. An end wins where some output is accepted that the output relation has. -/
@[expose]
def RoundByRound.ofWinning
    {interaction : Interaction Message CoinType Coin Claim Transcript Output}
    {errors : Claim → Nat → ENNReal} {relationIn : Claim → Unit → Prop}
    {relationOut : Output → Unit → Prop}
    (start : ∀ claim, (interaction.hearing claim).Winning
        (fun transcript => ∃ output, interaction.accepts claim transcript output ∧
          relationOut output ()) (errors claim) → relationIn claim ()) :
    RoundByRound interaction relationIn relationOut
      (Backward.unitTo Message CoinType Coin Claim Output)
      fun claim path => errors claim (Path.messages path).length where
  holds claim path _ := ∃ reached, (interaction.hearing claim).advance path = some reached ∧
    reached.Winning (fun transcript => ∃ output, interaction.accepts claim transcript output ∧
      relationOut output ()) fun more => errors claim ((Path.messages path).length + more)
  start claim _ held := by
    obtain ⟨_, reached, won⟩ := held
    rw [Hearing.advance.eq_1, Option.some.injEq] at reached
    subst reached
    exact ⟨(), rfl, start claim (by simpa [Path.messages] using won)⟩
  heard claim path message _ held := by
    obtain ⟨after, reached, won⟩ := held
    rw [Hearing.advance_append] at reached
    obtain ⟨before, found, step⟩ := Option.bind_eq_some_iff.mp reached
    refine ⟨(), rfl, before, found, ?_⟩
    cases before with
    | hear next =>
      simp only [Hearing.advance, Option.some.injEq] at step
      subst step
      refine Hearing.winning_hear.mpr ⟨message, ?_⟩
      simpa [Path.messages, Nat.add_assoc, Nat.add_comm 1] using won
    | done | reject | coin => simp [Hearing.advance] at step
  finish claim path transcript output _ reached accepted related :=
    ⟨(), rfl, _, reached, Hearing.winning_done.mpr ⟨output, accepted, related⟩⟩
  bound claim path hearing reached atCoin := by
    by_cases before : hearing.Winning (fun transcript => ∃ output,
        interaction.accepts claim transcript output ∧ relationOut output ())
      fun more => errors claim ((Path.messages path).length + more)
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun drawn event => ?_) zero_le
      obtain ⟨_, _, fresh⟩ := event
      exact fresh ⟨(), Backward.unitTo_along _ _ _ _, hearing, reached, before⟩
    · have bounded := not_lt.mp before
      rw [Hearing.leaves_block, Hearing.charge_of_atCoin atCoin, Nat.add_zero] at bounded
      refine (prEvent_mono_of_support _ _ _ fun drawn inside event => ?_).trans bounded
      obtain ⟨_, ⟨after, found, won⟩, _⟩ := event
      obtain ⟨along, silent, _⟩ := Hearing.advance_of_mem_support_block inside
      rw [Hearing.advance_append, reached, Option.bind_some, along] at found
      cases found
      simpa [silent] using won

end

/-! ## The blocks along a path

A bound on the blocks of a hearing is at least the number of blocks along a path that it follows
to a coin. So a control of such a bound reads one path off a run and counts. -/

section Along

variable {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
  {Transcript : Type}

/-- The blocks of a hearing that stands at a coin after a path: the runs of coins of the path,
and the coin after it where that starts a block. The Boolean says that a block is counted
already. -/
@[expose]
public def Path.blocksAlong : Bool → Path Message CoinType Coin → Nat
  | inside, [] => if inside then 0 else 1
  | _, .heard _ :: rest => Path.blocksAlong false rest
  | inside, .coin _ _ :: rest => (if inside then 0 else 1) + Path.blocksAlong true rest

/-- **A hearing that stands at a coin after a path has the blocks of the path and that coin's**:
a bound of its blocks is at least their number. -/
public theorem Hearing.blocks_along :
    (path : Path Message CoinType Coin) →
    (hearing later : Hearing Message CoinType Coin Transcript) →
    (bound : Nat) → hearing.advance path = some later → later.atCoin = true →
    (hearing.blocksAtMost bound → Path.blocksAlong false path ≤ bound) ∧
      (hearing.blocksInside bound → Path.blocksAlong true path ≤ bound)
  | [], hearing, later, bound, reached, atCoin => by
    obtain rfl : hearing = later := by simpa [Hearing.advance] using reached
    cases hearing with
    | coin type next =>
      refine ⟨fun bounded => ?_, fun _ => Nat.zero_le _⟩
      cases bound with
      | zero => exact bounded.elim
      | succ less => exact Nat.succ_le_succ (Nat.zero_le _)
    | done _ => cases atCoin
    | reject => cases atCoin
    | hear _ => cases atCoin
  | step :: rest, hearing, later, bound, reached, atCoin => by
    cases hearing with
    | done _ => simp [Hearing.advance] at reached
    | reject => simp [Hearing.advance] at reached
    | hear next =>
      cases step with
      | heard message =>
        have stepped : (next message).advance rest = some later := by
          simpa [Hearing.advance] using reached
        have after := Hearing.blocks_along rest (next message) later bound stepped atCoin
        exact ⟨fun bounded => after.1 (bounded message), fun bounded => after.1 (bounded message)⟩
      | coin _ _ => simp [Hearing.advance] at reached
    | coin type next =>
      cases step with
      | heard _ => simp [Hearing.advance] at reached
      | coin said value =>
        by_cases same : said = type
        · subst same
          have stepped : (next value).advance rest = some later := by
            simpa [Hearing.advance] using reached
          refine ⟨fun bounded => ?_, fun bounded => ?_⟩
          · cases bound with
            | zero => exact bounded.elim
            | succ less =>
              have inside := (Hearing.blocks_along rest (next value) later less stepped
                atCoin).2 (bounded value)
              show 1 + Path.blocksAlong true rest ≤ less + 1
              omega
          · have inside := (Hearing.blocks_along rest (next value) later bound stepped
              atCoin).2 (bounded value)
            show 0 + Path.blocksAlong true rest ≤ bound
            omega
        · simp [Hearing.advance, same] at reached

end Along

end Demonstrandum
