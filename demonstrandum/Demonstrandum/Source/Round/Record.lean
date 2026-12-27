module

public import Demonstrandum.Source.Round.Code
public import Demonstrandum.Source.Round.Winning
import Demonstrandum.Bridge.Program.Decoded

/-!
# The soundness of a round, from its author's part

The author of a description of one round speaks of values of the types of the description, and
of the payloads of the messages that are committed. The author gives two things: a condition before
each message, before each block of challenges and at the end (`Round.Points`), and an error for each
block (`Round.Errors`). A block is all the challenges up to the next message, those of a row too.
The author proves four things of them (`Round.Argument`):

- where the first condition holds, the claim is valid;
- where a condition holds after a message, the one before it held;
- where the condition before a block does not hold, the one after its challenges, drawn uniformly,
  holds with at most the block's error;
- an accepted run with a valid output claim ends where the last condition holds.

The bound of a block is a chance over uniform challenges. The rounds of a row draw apart. So where
each round of a row has a condition on its own challenges, all of them hold together with at most
the product of the bounds of each (`Round.prEvent_drawRow_le`).

The library gives the rest: the round-by-round record of the round, at every claim in the universal
form (`Round.Argument.record`). What is owed at such a claim is owed only where it reads at the type
(`Round.reads`), since the author says nothing of another claim.

No path of the round is taken apart. The record is read off the hearing and the errors
(`Demonstrandum.RoundByRound.ofWinning`), and one induction over the steps shows that where the
hearing is winning the author's condition holds. A computation between two challenges may end the
run inside a block, and then nothing is owed.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v) (At : OracleLabel → Type)

/-! ## The conditions and the errors -/

/-- **The conditions along a wire**, at the values so far: one before each message, one before each
block of challenges, and one at the end. The first argument says whether the wire starts inside a
block, where no condition stands. -/
def Points : Bool → List Entry → Type
  | _, [] => Prop
  | _, .said type :: rest => Prop × (El I.carrier type → Points false rest)
  | _, .committed label :: rest => Prop × (At label → Points false rest)
  | false, .drawn type :: rest => Prop × (El I.carrier type → Points true rest)
  | true, .drawn type :: rest => El I.carrier type → Points true rest
  | false, .row count types :: rest =>
    Prop × (((round : Fin count) → ElAll I.carrier (types round)) → Points true rest)
  | true, .row count types :: rest =>
    ((round : Fin count) → ElAll I.carrier (types round)) → Points true rest

/-- **The errors along a wire**: one for each block of challenges. -/
def Errors : Bool → List Entry → Type
  | _, [] => Unit
  | _, .said _ :: rest | _, .committed _ :: rest => Errors false rest
  | false, .drawn _ :: rest | false, .row _ _ :: rest => ENNReal × Errors true rest
  | true, .drawn _ :: rest | true, .row _ _ :: rest => Errors true rest

variable {I At}

/-- The condition where a wire starts. -/
def Points.here : {wire : List Entry} → Points I At false wire → Prop
  | [], points => points
  | .said _ :: _, points | .committed _ :: _, points | .drawn _ :: _, points
  | .row _ _ :: _, points => points.1

/-- The condition where a wire ends, at its values. -/
def Points.last : {inside : Bool} → {wire : List Entry} → Points I At inside wire →
    Values I At wire → Prop
  | _, [], points, _ => points
  | _, .said _ :: _, points, values | _, .committed _ :: _, points, values
  | false, .drawn _ :: _, points, values | false, .row _ _ :: _, points, values =>
    Points.last (points.2 values.1) values.2
  | true, .drawn _ :: _, points, values | true, .row _ _ :: _, points, values =>
    Points.last (points values.1) values.2

/-- **The error of the block that stands after a number of messages.** -/
def Errors.at : {inside : Bool} → {wire : List Entry} → Errors inside wire → Nat → ENNReal
  | _, [], _, _ | _, .said _ :: _, _, 0 | _, .committed _ :: _, _, 0 => 0
  | _, .said _ :: rest, errors, messages + 1 | _, .committed _ :: rest, errors, messages + 1 =>
    Errors.at (inside := false) (wire := rest) errors messages
  | false, .drawn _ :: _, errors, 0 | false, .row _ _ :: _, errors, 0 => errors.1
  | false, .drawn _ :: _, errors, messages + 1 | false, .row _ _ :: _, errors, messages + 1 =>
    Errors.at errors.2 (messages + 1)
  | true, .drawn _ :: rest, errors, messages | true, .row _ _ :: rest, errors, messages =>
    Errors.at (inside := true) (wire := rest) errors messages

/-- The error of each block is at most a bound. -/
def Errors.Within (largest : ENNReal) : {inside : Bool} → {wire : List Entry} →
    Errors inside wire → Prop
  | _, [], _ => True
  | _, .said _ :: rest, errors | _, .committed _ :: rest, errors =>
    Errors.Within largest (inside := false) (wire := rest) errors
  | false, .drawn _ :: _, errors | false, .row _ _ :: _, errors =>
    errors.1 ≤ largest ∧ Errors.Within largest errors.2
  | true, .drawn _ :: rest, errors | true, .row _ _ :: rest, errors =>
    Errors.Within largest (inside := true) (wire := rest) errors

/-- **The number of blocks of challenges of a wire**: all the challenges up to the next message, a
row among them, are one block. The first argument says whether the wire starts inside a block that
is counted already. -/
def blocks : Bool → List Entry → Nat
  | _, [] => 0
  | _, .said _ :: rest | _, .committed _ :: rest => blocks false rest
  | false, .drawn _ :: rest | false, .row _ _ :: rest => blocks true rest + 1
  | true, .drawn _ :: rest | true, .row _ _ :: rest => blocks true rest

/-! ## The challenges of a block -/

/-- The challenges at the start of a wire, up to its next message, are of coin types. -/
def Drawable (v : Vocabulary) : List Entry → Prop
  | [] | .said _ :: _ | .committed _ :: _ => True
  | .drawn type :: rest => GroundTy.isCoin v.coinType type = true ∧ Drawable v rest
  | .row count types :: rest => (∀ round : Fin count, ∀ type ∈ types round,
      GroundTy.isCoin v.coinType type = true) ∧ Drawable v rest

variable (I) [∀ type, SampleableType (CoinOf I type)]

/-- Challenges of types, each uniform. -/
noncomputable def drawAll : (types : List GroundTy) →
    (∀ type ∈ types, GroundTy.isCoin v.coinType type = true) → ProbComp (ElAll I.carrier types)
  | [], _ => pure ()
  | type :: rest, coins => ($ᵗ (CoinOf I ⟨type, coins type (.head _)⟩)) >>= fun value =>
    drawAll rest (fun type member => coins type (.tail _ member)) >>= fun others =>
      pure (value, others)

/-- **A row of challenges, each uniform**, drawn round by round. -/
noncomputable def drawRow : (count : Nat) → (types : Fin count → List GroundTy) →
    (∀ round, ∀ type ∈ types round, GroundTy.isCoin v.coinType type = true) →
    ProbComp ((round : Fin count) → ElAll I.carrier (types round))
  | 0, _, _ => pure fun round => round.elim0
  | count + 1, types, coins => drawAll I (types 0) (coins 0) >>= fun first =>
    drawRow count (fun round => types round.succ) (fun round => coins round.succ) >>= fun others =>
      pure (Fin.cons first others)

variable {I}

/-- **The condition after a block**, at uniform challenges: from a place inside the block, the
condition before the next message or at the end. -/
noncomputable def Points.after : {wire : List Entry} → Drawable v wire → Points I At true wire →
    ProbComp Prop
  | [], _, points => pure points
  | .said _ :: _, _, points | .committed _ :: _, _, points => pure points.1
  | .drawn type :: _, coins, points => ($ᵗ (CoinOf I ⟨type, coins.1⟩)) >>= fun value =>
    Points.after coins.2 (points value)
  | .row count types :: _, coins, points => drawRow I count types coins.1 >>= fun values =>
    Points.after coins.2 (points values)

/-- **What the author proves of the conditions along a wire.** Where a condition holds after a
message, the one before it held; and where the condition before a block does not hold, the one after
its challenges, drawn uniformly, holds with at most the block's error. A row that starts a block
draws a challenge, for a block with no challenge is none. -/
def Points.Sound : {inside : Bool} → {wire : List Entry} → Points I At inside wire →
    Errors inside wire → Prop
  | _, [], _, _ => True
  | _, .said _ :: _, points, errors =>
    ∀ value, ((points.2 value).here → points.1) ∧ Points.Sound (points.2 value) errors
  | _, .committed _ :: _, points, errors =>
    ∀ payload, ((points.2 payload).here → points.1) ∧ Points.Sound (points.2 payload) errors
  | false, .drawn type :: rest, points, errors =>
    (∀ coins : Drawable v (.drawn type :: rest), ¬ points.1 →
      Pr{let held ← Points.after coins points.2}[held] ≤ errors.1) ∧
        ∀ value, Points.Sound (points.2 value) errors.2
  | true, .drawn _ :: _, points, errors => ∀ value, Points.Sound (points value) errors
  | false, .row count types :: rest, points, errors =>
    (∃ round, types round ≠ []) ∧ (∀ coins : Drawable v (.row count types :: rest), ¬ points.1 →
      Pr{let held ← Points.after coins points.2}[held] ≤ errors.1) ∧
        ∀ values, Points.Sound (points.2 values) errors.2
  | true, .row _ _ :: _, points, errors => ∀ values, Points.Sound (points values) errors

variable (I) in
/-- **What is owed at a claim in the universal form**: that its value is valid, where it reads at
the type. -/
def reads (type : GroundTy) (valid : El I.carrier type → Prop) (claim : Val I.carrier)
    (_ : Unit) : Prop :=
  ∀ value, decode I.carrier type claim = some value → valid value

/-- **The author's part** in the soundness of a description of one round, at sizes: that of a
claim that is valid, from an output claim that holds. Every claim, value and output claim here is
of its type, and nothing speaks of code: `gives` is the decision read off the description. -/
structure Argument (behind : Behind I At) (root : ResolvedDescription) (sizes : List Nat)
    (valid : El I.carrier (claimType root sizes) → Prop)
    (holds : El I.carrier (outputType root sizes) → Prop) where
  /-- The conditions, at a claim. -/
  points : El I.carrier (claimType root sizes) → Points I At false (wire root sizes)
  /-- The error of each block of challenges. -/
  errors : Errors false (wire root sizes)
  /-- Where the first condition holds, the claim is valid. -/
  start : ∀ claim, (points claim).here → valid claim
  /-- The conditions along the wire. -/
  sound : ∀ claim, (points claim).Sound errors
  /-- An accepted run with an output claim that holds ends where the last condition holds. -/
  finish : ∀ claim values output, gives behind root sizes claim values = some output →
    holds output → (points claim).last values

end

public section

variable {v : Vocabulary} {I : Interpretation v} {At : OracleLabel → Type} {Message : Type}
  [∀ type, SampleableType (CoinOf I type)]

/-! ## What an author uses of a block -/

/-- What is likely with at most an error whatever is drawn first is so after the draw. -/
theorem prEvent_after_le {α : Type} (first : ProbComp α) {after : α → ProbComp Prop}
    {error : ENNReal} (each : ∀ value, prEvent (after value) ≤ error) :
    prEvent (first >>= after) ≤ error := by
  simpa using prEvent_bind_le_of_forall_le first after (fun held => held) (by simpa using each)

/-- **A block that goes on after a challenge**: where the condition after the rest holds with at
most an error whatever the challenge is, it does after the block. -/
theorem Points.after_le {type : GroundTy} {rest : List Entry}
    {points : Points I At true (.drawn type :: rest)} {error : ENNReal}
    (coins : Drawable v (.drawn type :: rest))
    (each : ∀ value, prEvent (Points.after coins.2 (points value)) ≤ error) :
    prEvent (points.after coins) ≤ error :=
  prEvent_after_le _ each

/-- **The last challenge of a block**: the condition after it, at a uniform challenge. -/
theorem prEvent_after_last {α : Type} (first : ProbComp α) (holds : α → Prop) :
    prEvent (first >>= fun value => pure (holds value)) = Pr{let value ← first}[holds value] := by
  rw [bind_pure_comp]

/-- Where a round of a row draws one challenge, the chance of a condition on what it draws is the
chance over one uniform challenge. -/
theorem prEvent_drawAll_one {type : GroundTy}
    (coins : ∀ other ∈ [type], GroundTy.isCoin v.coinType other = true)
    (holds : El I.carrier type → Prop) :
    Pr{let values ← drawAll I [type] coins}[holds values.1] =
      Pr{let value ← $ᵗ (CoinOf I ⟨type, coins type (.head _)⟩)}[holds value] := by
  have drawn : drawAll I [type] coins = ($ᵗ (CoinOf I ⟨type, coins type (.head _)⟩)) >>=
      fun value => pure ((value, ()) : ElAll I.carrier [type]) :=
    bind_congr fun _ => pure_bind _ _
  rw [drawn, bind_pure_comp]
  exact prEvent_map _ _ _

/-- **A condition on each round of a row**, each on the challenges of its own round. The rounds draw
apart from one another, so all the conditions hold together with at most the product of the bounds
of each. A condition of a round that speaks of the challenges of another is not of this form. -/
theorem prEvent_drawRow_le : (count : Nat) → (types : Fin count → List GroundTy) →
    (coins : ∀ round, ∀ type ∈ types round, GroundTy.isCoin v.coinType type = true) →
    (holds : (round : Fin count) → ElAll I.carrier (types round) → Prop) →
    (bounds : Fin count → ENNReal) →
    (∀ round, Pr{let values ← drawAll I (types round) (coins round)}[holds round values] ≤
      bounds round) →
    Pr{let row ← drawRow I count types coins}[∀ round, holds round (row round)] ≤
      ∏ round, bounds round
  | 0, _, _, _, _, _ => by simp
  | count + 1, types, coins, holds, bounds, each => by
    have later := prEvent_drawRow_le count (fun round => types round.succ)
      (fun round => coins round.succ) (fun round => holds round.succ)
      (fun round => bounds round.succ) fun round => each round.succ
    rw [Fin.prod_univ_succ]
    refine (prEvent_bind_le_prEvent_mul_of_forall_le (drawAll I (types 0) (coins 0)) _ (holds 0)
      (fun row : (round : Fin (count + 1)) → ElAll I.carrier (types round) =>
        ∀ round, holds round (row round)) (fun first held => ?_)
      fun first missed => ?_).trans (mul_le_mul' (each 0) le_rfl)
    · rw [bind_pure_comp, prEvent_map]
      exact (prEvent_mono _ _ _ fun others all (round : Fin count) => all round.succ).trans later
    · rw [bind_pure_comp, prEvent_map]
      exact le_antisymm ((prEvent_mono _ _ _ fun others all => missed (all 0)).trans_eq
        (prEvent_false _)) zero_le

/-! ## A block of the round -/

section Draws

variable {Later : Type} {wins : Later → Prop} {errors : Nat → ENNReal}

/-- A challenge and what follows leave what follows leaves at a uniform value. -/
theorem leaves_challenge {type : GroundTy} (coin : GroundTy.isCoin v.coinType type = true)
    (next : El I.carrier type → Hearing Message (CoinTypeOf v) (CoinOf I) Later) :
    ((challenge I type).bind next).leaves wins errors =
      ($ᵗ (CoinOf I ⟨type, coin⟩)) >>= fun value => (next value).leaves wins errors := by
  rw [challenge_bind coin]
  rfl

theorem leaves_challenges : (types : List GroundTy) →
    (coins : ∀ type ∈ types, GroundTy.isCoin v.coinType type = true) →
    (next : ElAll I.carrier types → Hearing Message (CoinTypeOf v) (CoinOf I) Later) →
    ((challenges I types).bind next).leaves wins errors =
      drawAll I types coins >>= fun values => (next values).leaves wins errors
  | [], _, next => (pure_bind () fun values => (next values).leaves wins errors).symm
  | type :: rest, coins, next => by
    simp only [challenges, drawAll]
    rw [Hearing.bind_assoc, leaves_challenge (coins type (.head _)), bind_assoc]
    refine congrArg (_ >>= ·) (funext fun value => ?_)
    refine (congrArg (Hearing.leaves wins errors) (Hearing.bind_map _ next _)).trans ?_
    rw [leaves_challenges rest fun type member => coins type (.tail _ member), bind_assoc]
    exact congrArg (_ >>= ·) (funext fun others => (pure_bind _ _).symm)

theorem leaves_challengeRow : (count : Nat) → (types : Fin count → List GroundTy) →
    (coins : ∀ round, ∀ type ∈ types round, GroundTy.isCoin v.coinType type = true) →
    (next : ((round : Fin count) → ElAll I.carrier (types round)) →
      Hearing Message (CoinTypeOf v) (CoinOf I) Later) →
    ((challengeRow I count types).bind next).leaves wins errors =
      drawRow I count types coins >>= fun values => (next values).leaves wins errors
  | 0, types, _, next =>
    (pure_bind (fun round : Fin 0 => (round.elim0 : ElAll I.carrier (types round)))
      fun values => (next values).leaves wins errors).symm
  | count + 1, types, coins, next => by
    simp only [challengeRow, drawRow]
    rw [Hearing.bind_assoc, leaves_challenges (types 0) (coins 0), bind_assoc]
    refine congrArg (_ >>= ·) (funext fun first => ?_)
    refine (congrArg (Hearing.leaves wins errors) (Hearing.bind_map _ next _)).trans ?_
    rw [leaves_challengeRow count _ fun round => coins round.succ, bind_assoc]
    exact congrArg (_ >>= ·) (funext fun others => (pure_bind _ _).symm)

/-- A hearing that rejects leaves nothing. -/
theorem leaves_reject : prEvent (Hearing.leaves wins errors
    (.reject : Hearing Message (CoinTypeOf v) (CoinOf I) Later)) = 0 := by
  simp [Hearing.leaves]

/-- What leaves nothing after each first result leaves nothing. -/
theorem prEvent_bind_zero {α : Type} (first : ProbComp α) {after : α → ProbComp Prop}
    (each : ∀ value, Pr{let held ← after value}[held] = 0) :
    Pr{let held ← first >>= after}[held] = 0 :=
  le_antisymm ((prEvent_bind_mono first (other := fun _ => pure False) fun value => by
    rw [each value]; exact zero_le).trans (by simp)) zero_le

end Draws

/-- **A block with a type that is no coin's leaves nothing**: its run ends there. -/
theorem leaves_undrawable {reading : Reading I Message At} {name : Naming At} {bench : Bench I}
    {scale : Scale} {errors : Nat → ENNReal} : (steps : List Local) →
    ¬ Drawable v (wireOf scale steps) → (before : Handles OracleLabel At) →
    (held : List (Val I.carrier)) → {wins : Values I At (wireOf scale steps) → Prop} →
    Pr{let won ← (hears reading name bench scale steps before held).leaves wins errors}[won] = 0
  | [], refused, _, _, _ | .hear _ :: _, refused, _, _, _
  | .hearHandle _ _ :: _, refused, _, _, _ => absurd trivial refused
  | .given type :: rest, refused, before, held, wins =>
    challenge_induction (holds := fun hearing => prEvent (hearing.leaves wins errors) = 0)
      leaves_reject (fun _ _ => prEvent_bind_zero _) fun coin value =>
        (congrArg prEvent (Hearing.leaves_map _ _ errors)).trans
          (leaves_undrawable rest (fun drawable => refused ⟨coin, drawable⟩) before _)
  | .loop count _ _ (.mk body _) :: rest, refused, before, held, wins =>
    challengeRow_induction (holds := fun hearing => prEvent (hearing.leaves wins errors) = 0)
      leaves_reject (fun _ _ => prEvent_bind_zero _) _ _ fun coins values =>
        (congrArg prEvent (Hearing.leaves_map _ _ errors)).trans
          (leaves_undrawable rest (fun drawable => refused ⟨coins, drawable⟩) before _)
  | .shared action :: rest, refused, before, held, wins => by
    rw [hears_shared]
    cases valueOf I (nothingKnown I) (actionMeaning bench [] held action) with
    | none => exact leaves_reject
    | some value => exact leaves_undrawable rest refused _ _
  | .check _ _ _ :: rest, refused, before, held, wins => leaves_undrawable rest refused before held
  | .draw _ :: _, _, _, _, _ | .say _ _ :: _, _, _, _, _ | .sayHandle _ _ _ :: _, _, _, _, _
  | .sendTo _ _ _ _ :: _, _, _, _, _ | .receiveFrom _ _ _ :: _, _, _, _, _
  | .pass _ :: _, _, _, _, _ | .own _ :: _, _, _, _, _ | .perform _ _ _ _ :: _, _, _, _, _
  | .branch _ _ _ _ _ :: _, _, _, _, _ | .invoke _ _ _ _ _ _ _ _ _ :: _, _, _, _, _ =>
    leaves_reject

/-! ## Where the round is winning the author's condition holds -/

section Holds

variable {reading : Reading I Message At} {name : Naming At} {bench : Bench I} {scale : Scale}

omit [∀ type, SampleableType (CoinOf I type)] in
theorem prEvent_pure_mono {first second : Prop} (implies : first → second) :
    prEvent (pure first : ProbComp Prop) ≤ prEvent (pure second : ProbComp Prop) := by
  classical
  rw [prEvent_pure_prop, prEvent_pure_prop]
  by_cases holds : first
  · rw [ite_eq_left holds, ite_eq_left (implies holds)]
  · rw [ite_eq_right holds]
    exact zero_le

/-- Where a message leaves a hearing winning, it is read and the hearing after its value is. -/
theorem winning_read {Value Later : Type} {read : Message → Option Value} {errors : Nat → ENNReal}
    {next : Value → Hearing Message (CoinTypeOf v) (CoinOf I) Later} {wins : Later → Prop}
    {holds : Prop} (each : ∀ value, (next value).Winning wins errors → holds) :
    (∃ message, ((read message).elim Hearing.reject next).Winning wins errors) → holds := by
  rintro ⟨message, won⟩
  cases found : read message with
  | none =>
    rw [found] at won
    exact absurd won Hearing.winning_reject
  | some value =>
    rw [found] at won
    exact each value won

mutual

/-- **Where the hearing of a round is winning, the author's condition holds**, at a place where one
stands. -/
theorem here_of_winning : (steps : List Local) → (before : Handles OracleLabel At) →
    (held : List (Val I.carrier)) → (points : Points I At false (wireOf scale steps)) →
    (errors : Errors false (wireOf scale steps)) → points.Sound errors →
    {wins : Values I At (wireOf scale steps) → Prop} →
    (∀ values, wins values → points.last values) →
    (hears reading name bench scale steps before held).Winning wins errors.at → points.here
  | [], _, _, _, _, _, _, finish, won => finish () (Hearing.winning_done.mp won)
  | .hear type :: rest, before, held, points, errors, sound, wins, finish, won =>
    winning_read (fun value won => (sound value).1 (here_of_winning rest before _ (points.2 value)
      errors (sound value).2 (fun values wins => finish (value, values) wins)
        ((Hearing.winning_map _ _).mp won))) (Hearing.winning_hear.mp won)
  | .hearHandle kind statics :: rest, before, held, points, errors, sound, wins, finish, won =>
    winning_read (fun value won => (sound value).1 (here_of_winning rest _ _ (points.2 value)
      errors (sound value).2 (fun values wins => finish (value, values) wins)
        ((Hearing.winning_map _ _).mp won))) (Hearing.winning_hear.mp won)
  | .given type :: rest, before, held, points, errors, sound, wins, finish, won => by
    by_contra fails
    refine absurd won (not_lt.mpr ?_)
    by_cases coins : Drawable v (wireOf scale (.given type :: rest))
    · refine (leaves_le_after (.given type :: rest) before held points.2 errors.2 sound.2 finish
        (charged := errors.at) (fun _ => rfl) coins).trans
          ((sound.1 coins fails).trans (le_of_eq ?_))
      exact (congrArg (Hearing.charge errors.at) (challenge_bind coins.1 _)).symm
    · rw [leaves_undrawable _ coins]
      exact zero_le
  | .loop count _ _ (.mk body _) :: rest, before, held, points, errors, sound, wins, finish,
      won => by
    by_contra fails
    refine absurd won (not_lt.mpr ?_)
    by_cases coins : Drawable v (wireOf scale (.loop count [] [] (.mk body []) :: rest))
    · refine (leaves_le_after (.loop count [] [] (.mk body []) :: rest) before held points.2
        errors.2 sound.2.2 finish (charged := errors.at) (fun _ => rfl) coins).trans
          ((sound.2.1 coins fails).trans (le_of_eq ?_))
      exact (Hearing.charge_of_atCoin (errors := errors.at)
        (atCoin_challengeRow _ _ coins.1 sound.1 _)).symm
    · exact (leaves_undrawable (.loop count [] [] (.mk body []) :: rest) coins before held).trans_le
        zero_le
  | .shared action :: rest, before, held, points, errors, sound, wins, finish, won => by
    rw [hears_shared] at won
    cases given : valueOf I (nothingKnown I) (actionMeaning bench [] held action) with
    | none =>
      rw [given] at won
      exact absurd won Hearing.winning_reject
    | some value =>
      rw [given] at won
      exact here_of_winning rest before _ points errors sound finish won
  | .check _ _ _ :: rest, before, held, points, errors, sound, wins, finish, won =>
    here_of_winning rest before held points errors sound finish won
  | .draw _ :: _, _, _, _, _, _, _, _, won | .say _ _ :: _, _, _, _, _, _, _, _, won
  | .sayHandle _ _ _ :: _, _, _, _, _, _, _, _, won | .sendTo _ _ _ _ :: _, _, _, _, _, _, _, _, won
  | .receiveFrom _ _ _ :: _, _, _, _, _, _, _, _, won | .pass _ :: _, _, _, _, _, _, _, _, won
  | .own _ :: _, _, _, _, _, _, _, _, won | .perform _ _ _ _ :: _, _, _, _, _, _, _, _, won
  | .branch _ _ _ _ _ :: _, _, _, _, _, _, _, _, won
  | .invoke _ _ _ _ _ _ _ _ _ :: _, _, _, _, _, _, _, _, won =>
    absurd won Hearing.winning_reject
termination_by steps => (steps.length, 1)

/-- **What a block of the round leaves is no likelier than the author's condition after it**, from
a place inside the block. The errors are asked only after the block. -/
theorem leaves_le_after : (steps : List Local) → (before : Handles OracleLabel At) →
    (held : List (Val I.carrier)) → (points : Points I At true (wireOf scale steps)) →
    (errors : Errors true (wireOf scale steps)) → points.Sound errors →
    {wins : Values I At (wireOf scale steps) → Prop} →
    (∀ values, wins values → points.last values) →
    {charged : Nat → ENNReal} → (∀ messages, charged (messages + 1) = errors.at (messages + 1)) →
    (coins : Drawable v (wireOf scale steps)) →
    prEvent ((hears reading name bench scale steps before held).leaves wins charged) ≤
      prEvent (points.after coins)
  | [], _, _, _, _, _, _, finish, _, _, _ => prEvent_pure_mono (finish ())
  | .hear type :: rest, before, held, points, errors, sound, wins, finish, charged, same, _ =>
    prEvent_pure_mono (winning_read fun value won => (sound value).1
      (here_of_winning rest before _ (points.2 value) errors (sound value).2
        (fun values wins => finish (value, values) wins)
          ((Hearing.winning_map _ _).mp (Hearing.winning_congr (funext same) won))))
  | .hearHandle kind statics :: rest, before, held, points, errors, sound, wins, finish, charged,
      same, _ =>
    prEvent_pure_mono (winning_read fun value won => (sound value).1
      (here_of_winning rest _ _ (points.2 value) errors (sound value).2
        (fun values wins => finish (value, values) wins)
          ((Hearing.winning_map _ _).mp (Hearing.winning_congr (funext same) won))))
  | .given type :: rest, before, held, points, errors, sound, wins, finish, charged, same, coins =>
    (congrArg prEvent (leaves_challenge coins.1 _)).trans_le (prEvent_bind_mono _ fun value =>
      (congrArg prEvent (Hearing.leaves_map _ _ charged)).trans_le
        (leaves_le_after rest before _ (points value) errors (sound value)
          (fun values wins => finish (value, values) wins) same coins.2))
  | .loop count _ _ (.mk body _) :: rest, before, held, points, errors, sound, wins, finish,
      charged, same, coins =>
    (congrArg prEvent (leaves_challengeRow _ _ coins.1 _)).trans_le
      (prEvent_bind_mono _ fun value =>
        (congrArg prEvent (Hearing.leaves_map _ _ charged)).trans_le
          (leaves_le_after rest before _ (points value) errors (sound value)
            (fun values wins => finish (value, values) wins) same coins.2))
  | .shared action :: rest, before, held, points, errors, sound, wins, finish, charged, same,
      coins => by
    rw [hears_shared]
    cases valueOf I (nothingKnown I) (actionMeaning bench [] held action) with
    | none => exact leaves_reject.trans_le zero_le
    | some value => exact leaves_le_after rest before _ points errors sound finish same coins
  | .check _ _ _ :: rest, before, held, points, errors, sound, wins, finish, charged, same, coins =>
    leaves_le_after rest before held points errors sound finish same coins
  | .draw _ :: _, _, _, _, _, _, _, _, _, _, _ | .say _ _ :: _, _, _, _, _, _, _, _, _, _, _
  | .sayHandle _ _ _ :: _, _, _, _, _, _, _, _, _, _, _
  | .sendTo _ _ _ _ :: _, _, _, _, _, _, _, _, _, _, _
  | .receiveFrom _ _ _ :: _, _, _, _, _, _, _, _, _, _, _
  | .pass _ :: _, _, _, _, _, _, _, _, _, _, _
  | .own _ :: _, _, _, _, _, _, _, _, _, _, _ | .perform _ _ _ _ :: _, _, _, _, _, _, _, _, _, _, _
  | .branch _ _ _ _ _ :: _, _, _, _, _, _, _, _, _, _, _
  | .invoke _ _ _ _ _ _ _ _ _ :: _, _, _, _, _, _, _, _, _, _, _ =>
    leaves_reject.trans_le zero_le
termination_by steps => (steps.length, 0)

end

end Holds

/-! ## The errors and the blocks -/

omit [∀ type, SampleableType (CoinOf I type)] in
/-- Every error is at most a bound of them all. -/
theorem Errors.at_le {largest : ENNReal} : {inside : Bool} → {wire : List Entry} →
    (errors : Errors inside wire) → errors.Within largest → (messages : Nat) →
    errors.at messages ≤ largest
  | _, [], _, _, _ => by simp [Errors.at]
  | true, .said _ :: _, _, _, 0 | false, .said _ :: _, _, _, 0
  | true, .committed _ :: _, _, _, 0 | false, .committed _ :: _, _, _, 0 => by simp [Errors.at]
  | true, .said _ :: rest, errors, within, messages + 1
  | false, .said _ :: rest, errors, within, messages + 1
  | true, .committed _ :: rest, errors, within, messages + 1
  | false, .committed _ :: rest, errors, within, messages + 1 =>
    Errors.at_le (inside := false) (wire := rest) errors within messages
  | false, .drawn _ :: _, errors, within, 0 | false, .row _ _ :: _, errors, within, 0 => within.1
  | false, .drawn _ :: _, errors, within, messages + 1
  | false, .row _ _ :: _, errors, within, messages + 1 =>
    Errors.at_le errors.2 within.2 (messages + 1)
  | true, .drawn _ :: rest, errors, within, messages
  | true, .row _ _ :: rest, errors, within, messages =>
    Errors.at_le (inside := true) (wire := rest) errors within messages

omit [∀ type, SampleableType (CoinOf I type)] in
/-- A process inside a block is one of a block more, where it is none's. -/
theorem _root_.Demonstrandum.Hearing.blocksAtMost_of_inside {Transcript : Type} {count : Nat} :
    (hearing : Hearing Message (CoinTypeOf v) (CoinOf I) Transcript) →
    hearing.blocksInside count → hearing.blocksAtMost (count + 1)
  | .done _, _ | .reject, _ => trivial
  | .hear next, within => fun message =>
    (next message).blocksAtMost_mono (within message) (Nat.le_succ _)
  | .coin _ _, within => within

omit [∀ type, SampleableType (CoinOf I type)] in
/-- A message that does not read ends the run. -/
theorem read_blocks {Value Later : Type} {count : Nat}
    {next : Value → Hearing Message (CoinTypeOf v) (CoinOf I) Later}
    (each : ∀ value, (next value).blocksAtMost count) :
    {found : Option Value} → (found.elim .reject next).blocksAtMost count
  | none => trivial
  | some value => each value

omit [∀ type, SampleableType (CoinOf I type)] in
mutual

/-- **A round has at most the blocks of its wire**, however its messages are read. -/
theorem hears_blocks {reading : Reading I Message At} {name : Naming At} {bench : Bench I}
    {scale : Scale} : (steps : List Local) → (before : Handles OracleLabel At) →
    (held : List (Val I.carrier)) →
    (hears reading name bench scale steps before held).blocksAtMost
      (blocks false (wireOf scale steps))
  | [], _, _ => trivial
  | .hear _ :: rest, before, held => fun _ => read_blocks fun _ =>
    Hearing.blocksAtMost_map _ _ (hears_blocks rest before _)
  | .hearHandle _ _ :: rest, _, _ => fun _ => read_blocks fun _ =>
    Hearing.blocksAtMost_map _ _ (hears_blocks rest _ _)
  | .given type :: rest, before, held => Hearing.blocksAtMost_of_inside _
    (hears_blocksInside (.given type :: rest) before held)
  | .loop count carried over (.mk body results) :: rest, before, held =>
    Hearing.blocksAtMost_of_inside _
      (hears_blocksInside (.loop count carried over (.mk body results) :: rest) before held)
  | .shared action :: rest, before, held => by
    rw [hears_shared]
    cases valueOf I (nothingKnown I) (actionMeaning bench [] held action) with
    | none => trivial
    | some value => exact hears_blocks rest _ _
  | .check _ _ _ :: rest, before, held => hears_blocks rest before held
  | .draw _ :: _, _, _ | .say _ _ :: _, _, _ | .sayHandle _ _ _ :: _, _, _
  | .sendTo _ _ _ _ :: _, _, _ | .receiveFrom _ _ _ :: _, _, _ | .pass _ :: _, _, _
  | .own _ :: _, _, _ | .perform _ _ _ _ :: _, _, _ | .branch _ _ _ _ _ :: _, _, _
  | .invoke _ _ _ _ _ _ _ _ _ :: _, _, _ => trivial
termination_by steps => (steps.length, 1)

/-- The same inside a block that is counted already. -/
theorem hears_blocksInside {reading : Reading I Message At} {name : Naming At} {bench : Bench I}
    {scale : Scale} : (steps : List Local) → (before : Handles OracleLabel At) →
    (held : List (Val I.carrier)) →
    (hears reading name bench scale steps before held).blocksInside
      (blocks true (wireOf scale steps))
  | [], _, _ => trivial
  | .hear _ :: rest, before, held => fun _ => read_blocks fun _ =>
    Hearing.blocksAtMost_map _ _ (hears_blocks rest before _)
  | .hearHandle _ _ :: rest, _, _ => fun _ => read_blocks fun _ =>
    Hearing.blocksAtMost_map _ _ (hears_blocks rest _ _)
  | .given type :: rest, before, held =>
    challenge_induction (holds := fun hearing => hearing.blocksInside _) trivial
      (fun _ _ each => each) fun _ _ =>
        Hearing.blocksInside_map _ _ (hears_blocksInside rest before _)
  | .loop count _ _ (.mk body _) :: rest, before, held =>
    challengeRow_induction (holds := fun hearing => hearing.blocksInside _) trivial
      (fun _ _ each => each) _ _ fun _ _ =>
        Hearing.blocksInside_map _ _ (hears_blocksInside rest before _)
  | .shared action :: rest, before, held => by
    rw [hears_shared]
    cases valueOf I (nothingKnown I) (actionMeaning bench [] held action) with
    | none => trivial
    | some value => exact hears_blocksInside rest _ _
  | .check _ _ _ :: rest, before, held => hears_blocksInside rest before held
  | .draw _ :: _, _, _ | .say _ _ :: _, _, _ | .sayHandle _ _ _ :: _, _, _
  | .sendTo _ _ _ _ :: _, _, _ | .receiveFrom _ _ _ :: _, _, _ | .pass _ :: _, _, _
  | .own _ :: _, _, _ | .perform _ _ _ _ :: _, _, _ | .branch _ _ _ _ _ :: _, _, _
  | .invoke _ _ _ _ _ _ _ _ _ :: _, _, _ => trivial
termination_by steps => (steps.length, 0)

end

/-! ## The record -/

variable {exported : Exported v} {sizes : List Nat} {behind : Behind I At}
  {valid : El I.carrier (claimType exported.description sizes) → Prop}
  {holds : El I.carrier (outputType exported.description sizes) → Prop}

/-- **The round-by-round record of a round, from its author's part**, at every claim in the
universal form, where the code of the description is its round. The error of a block is the
author's. -/
@[expose]
noncomputable def Argument.record
    (argument : Argument behind exported.description sizes valid holds)
    (code : Code I exported sizes) (reading : Reading I Message At) :
    RoundByRound (interaction reading behind [] exported.description sizes) (reads I _ valid)
      (reads I _ holds)
      (Backward.unitTo Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier))
      (fun _ path => argument.errors.at (Path.messages path).length) :=
  RoundByRound.ofWinning (errors := fun _ => argument.errors.at) fun claim won value found => by
    obtain rfl := encode_of_read found
    refine argument.start value (here_of_winning _ _ _ (argument.points value) argument.errors
      (argument.sound value) ?_ won)
    rintro values ⟨output, accepted, related⟩
    obtain ⟨result, gave, rfl⟩ :=
      (code.accepts_iff_gives reading behind value values output).mp accepted
    exact argument.finish value values result gave
      (related result (decode_encode I.carrier _ result))

/-- **The same as an export** of the round, whose errors are the author's. A statement about a
caller names this export and does not open it: the definition is irreducible, and a proof reads
its errors by their equation (`Argument.export_error`). -/
@[expose, irreducible]
noncomputable def Argument.export
    (argument : Argument behind exported.description sizes valid holds)
    (code : Code I exported sizes) (reading : Reading I Message At) :
    Export (interaction reading behind [] exported.description sizes) (reads I _ valid)
      (reads I _ holds) where
  Candidate := Unit
  back := Backward.unitTo Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Val I.carrier)
  error _ path := argument.errors.at (Path.messages path).length
  record := argument.record code reading

/-- The errors of the export are the author's, at the number of messages of a path. -/
theorem Argument.export_error
    (argument : Argument behind exported.description sizes valid holds)
    (code : Code I exported sizes) (reading : Reading I Message At) (claim : Val I.carrier)
    (path : Path Message (CoinTypeOf v) (CoinOf I)) :
    (argument.export code reading).error claim path =
      argument.errors.at (Path.messages path).length := by
  unfold Argument.export
  rfl

/-- The errors of the export are at most a bound of the author's. -/
theorem Argument.export_error_le
    (argument : Argument behind exported.description sizes valid holds)
    (code : Code I exported sizes) (reading : Reading I Message At) {largest : ENNReal}
    (within : argument.errors.Within largest) (claim : Val I.carrier)
    (path : Path Message (CoinTypeOf v) (CoinOf I)) :
    (argument.export code reading).error claim path ≤ largest :=
  (argument.export_error code reading claim path).trans_le (argument.errors.at_le within _)

end

end Demonstrandum.Source.Round
