module

import QuodLibraryTests.Transport.Table
import QuodLibrary.Transport.Sender
import DemonstrandumTests.Support.Fixed
import DemonstrandumTests.Support.Sources
import Demonstrandum.Bridge.Coins
import Demonstrandum.Bridge.Assembly
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Checked.EffectBound
import Quod.Datum.Check.Code
import Quod.Datum.Equality
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! The goals of soundness of schemes whose programs are generated, deployed over the line, at
the registry of the table of the line, whose units supply the reader of the line, from
`goal_of_line` with every hypothesis discharged.

The first is the silent protocol: its hearer hears nothing and draws nothing, so the record
has no error. The second guesses a coin: the prover says a bit, the verifier draws a Boolean
coin, and the decision is told that the claim holds or the bit is the coin. Its hearer receives
a value and draws a coin, so the hypotheses of `goal_of_line` about the hearing hold of a run
that hears and draws; its decision calls the told check, linked as a child. The record is the
guess of a coin at one half; the error stated is one half at each line asked and at the proof.
Its statement at the assembly of the table is that of an admitted scheme: the widest block of
its hearer, one coin, fits the seed of one slot, and a Boolean coin fits a slot of one byte.

The controls: the guess over a seed of no slot, or over slots of no byte, is refused, and so
is the guess at the statement layer's readers alone, which read no line; at the false claim the
decision rejects where the bit is not the coin and accepts where it is; and the stated error at
no query is one half. -/

namespace QuodLibraryTests.Transport.Generated

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodLibraryTests.Transport.Table
open DemonstrandumTests (silentStage)

/-! ## The silent protocol

The silent protocol at a Boolean claim, deployed over the line: its hearer and its decision are
the programs that projection gives of its stage, and its verifier is the line's wrapper over
them by construction. Every claim is related, so the record of soundness has no error, and the
goal follows from `goal_of_line` with every hypothesis discharged. -/

/-- A relation that holds of every claim. -/
def everything : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .tuple []], .bool, ⟨[], []⟩⟩
  body := .mk [.compute .bool (.boolean true)] 0

def everythingR : Resolved := .mk everything 0 [] [] [] []

/-- Soundness at no error. -/
def silentGoal : Goal Resolved := ⟨Property.soundness, none, [], .ratio (.literal 0) (.literal 1)⟩

/-- The silent protocol at a Boolean claim. -/
def silentClaim : ResolvedDescription := silentStage (vocabulary 1 1) 0 .bool

/-- The silent protocol deployed over the line. -/
def lined : CheckedScheme :=
  ⟨[silentClaim], everythingR, lineDeployment purpose 0 1 1, [], [silentGoal]⟩

/-- The hearer that projection gives: it hears nothing. -/
def silentHearer : Def where
  vocabulary := vocabulary 1 1
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool], .tuple [], ⟨[], []⟩⟩
  body := .mk [.compute (.tuple []) (.tuple [])] 0

/-- The decision that projection gives: it accepts. -/
def silentDecision : Def where
  vocabulary := vocabulary 1 1
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .tuple []], .tuple [], ⟨[], []⟩⟩
  body := .mk [.compute (.tuple []) (.tuple [])] 0

def silentHearerR : Resolved := .mk silentHearer 0 [] [] [] []
def silentDecisionR : Resolved := .mk silentDecision 0 [] [] [] []

theorem lined_admitted : lined.admitted (vocabulary 1 1) (lineDeployments 1 1) = true := by
  decide +kernel
theorem lined_heard : lined.hearer (vocabulary 1 1) = some silentHearerR := by decide +kernel
theorem lined_decided : lined.decision (vocabulary 1 1) = some silentDecisionR := by decide +kernel
theorem lined_inputs :
    lined.inputs (vocabulary 1 1) (lineDeployments 1 1) = some ⟨.bool, .bytes, .tuple []⟩ := by
  decide +kernel

theorem silent_hears (stated : El L.carrier .bool) :
    meaning L silentHearerR [] [encode L.carrier .bool stated] = pure (.tuple []) := rfl

/-- The record of soundness of the silent protocol: every claim is valid, so nothing is
extracted and no block can lose the witness. -/
noncomputable def silentRecord :
    RoundByRound (valueInteraction L silentHearerR silentDecisionR [] .bool)
      (fun _ (_ : Unit) => True) (fun _ (_ : Unit) => True)
      (Backward.unit (Val L.carrier) Coins (CoinOf L) (El L.carrier .bool)) (fun _ _ => 0) where
  holds _ _ _ := True
  start _ _ _ := ⟨(), rfl, trivial⟩
  heard _ _ _ _ _ := ⟨(), rfl, trivial⟩
  finish _ _ _ _ _ _ _ _ := ⟨(), rfl, trivial⟩
  bound claim path hearing _ _ := by
    refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun drawn _ lost => ?_)
    obtain ⟨_, _, kept⟩ := lost
    exact kept ⟨(), Backward.unit_along _ _ _ _, trivial⟩

theorem silent_only (stated : El L.carrier .bool) :
    Effects.Only [Core.coin.key, Core.receive.key]
      (meaning L silentHearerR [] [encode L.carrier .bool stated]) := by
  rw [silent_hears]
  exact Effects.Only.done

theorem silent_total (stated : El L.carrier .bool) :
    EndsByVerdict (meaning L silentHearerR [] [encode L.carrier .bool stated]) := by
  rw [silent_hears]
  trivial

theorem silent_atMost (stated : El L.carrier .bool) :
    ((valueInteraction L silentHearerR silentDecisionR [] .bool).hearing stated).blocksAtMost
      0 := by
  show (hearingOf L (meaning L silentHearerR [] [encode L.carrier .bool stated])).blocksAtMost 0
  rw [silent_hears]
  trivial

theorem silent_related (stated : El L.carrier .bool) :
    True ↔ ∃ witnessed : El L.carrier (.tuple []),
      relates L everythingR [] [encode L.carrier .bool stated,
        encode L.carrier (.tuple []) witnessed] :=
  ⟨fun _ => ⟨(), rfl⟩, fun _ => trivial⟩

theorem lined_holds : GoalStatement (lineDeployments 1 1) table.model lined ⟨0, Nat.zero_lt_one⟩ := by
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := coins
  exact goal_of_line table QuodLibraryTests.Transport.Spec.found rfl installed
    (List.mem_singleton_self _) 1 le_rfl each lined ⟨0, Nat.zero_lt_one⟩ rfl rfl rfl
    purpose 0 rfl rfl rfl rfl rfl lined_heard lined_decided lined_inputs rfl written
    silent_only silent_total rfl (fun _ => True) silentRecord 0 silent_atMost
    0 (fun _ _ => le_rfl) silent_related
    (fun _ => ⟨0, by simp [lined, silentGoal, errorAt, ratioTerms, NatExpr.eval?], by simp⟩)

-- The verifier is the line's wrapper over the generated programs, by construction.
example : lined.verifier (vocabulary 1 1) (lineDeployments 1 1) = some (lineEntry purpose 0 1 1
    silentHearerR silentDecisionR 0 [.bool, .tuple [], .tuple []] []) := by
  unfold CheckedScheme.verifier
  rw [lined_heard, lined_decided]
  rfl

-- The control: with a setup stage before the claim's, the line gives no verifier, since the
-- wrapper has no frame for the setup's output.
example :
    { lined with stages := [silentStage (vocabulary 1 1) 0 (.tuple []), silentClaim] }.verifier
      (vocabulary 1 1) (lineDeployments 1 1) = none := by decide +kernel

-- The registry of the table's assembly is the statement layer's readers and the line's.
example : table.assembly.deployments = (lineDeployments 1 1) := rfl

-- The control: the statement layer's readers alone do not read the line, so the scheme has no
-- verifier there and is not admitted.
example : lined.verifier (vocabulary 1 1) .transcriptAndChannel = none := by decide +kernel
example : lined.admitted (vocabulary 1 1) .transcriptAndChannel = false := by decide +kernel

/-! ## A guess of a coin

The prover says a bit, the verifier draws a Boolean coin, and the decision is told that the
claim holds or the bit is the coin (`passes`, linked as the description's one check). -/

open DemonstrandumTests.Sources (proverBit verifier unit passes)

/-- A guess of a coin, at a Boolean claim: the transcript is the bit said and the coin. -/
def guessing : Description where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := [passes.signature]
  packages := []
  protocols := []
  signature := { naturals := 0, roles := [proverBit, verifier], claim := .bool, output := unit,
                 transcript := .tuple [.bool, .bool], decisionInterface := ⟨[], []⟩ }
  body := .mk [.send 0 .bool 1, .coin 1 .bool, .tell 0 [] [4, 1, 0],
    .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- The guess, linked with its check. -/
def guessingLinked : ResolvedDescription :=
  .mk guessing 0 [] [] [(.mk passes 0 [] [] [] [], [])] [] []

/-- Soundness, with the error of a guess of the coin at each line asked and at the proof. -/
def guessGoal : Goal Resolved where
  property := Property.soundness
  construction := none
  reductions := []
  error := .mul (.add (.count queries) (.ratio (.literal 1) (.literal 1)))
    (.ratio (.literal 1) (.literal 2))

/-- The guess deployed over the line, at a width of slot and a capacity of the seed. -/
def guessedAt (width capacity : Nat) : CheckedScheme :=
  ⟨[guessingLinked], relationR, lineDeployment purpose 0 width capacity, [], [guessGoal]⟩

/-- The guess deployed over the line of the table: one slot of one byte. -/
abbrev guessed : CheckedScheme := guessedAt 1 1

/-- The hearer that projection gives: it receives the bit, draws the coin and gives both. -/
def guessHearer : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool], .tuple [.bool, .bool], [Core.receive.key, Core.coin.key]⟩
  body := .mk [.op .bool Core.receive.key ⟨[], [.bool]⟩ [],
    .op .bool Core.coin.key ⟨[], [.bool]⟩ [],
    .compute (.tuple [.bool, .bool]) (.tuple [1, 0])] 0

/-- The decision that projection gives: it reads the bit and the coin, calls the check at the
claim, the bit and the coin, and rejects where it is false. -/
def guessDecision : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := [passes.signature]
  packages := []
  signature := ⟨0, [.bool, .tuple [.bool, .bool]], .tuple [], ⟨[], []⟩⟩
  body := .mk [.compute .bool (.project 0 0), .compute .bool (.project 1 1),
    .call .bool 0 [] [3, 1, 0],
    .branch (.tuple []) .boolean 0 [
      .mk [.exit .reject, .branch (.tuple []) .variant 0 []] 0,
      .mk [.compute (.tuple []) (.tuple [])] 0],
    .compute (.tuple []) (.tuple [])] 0

def guessHearerR : Resolved := .mk guessHearer 0 [] [] [] []
def guessDecisionR : Resolved := .mk guessDecision 0 [] [] [(.mk passes 0 [] [] [] [], [])] []

theorem guessed_admitted : guessed.admitted (vocabulary 1 1) (lineDeployments 1 1) = true := by
  decide +kernel
theorem guessed_heard : guessed.hearer (vocabulary 1 1) = some guessHearerR := by decide +kernel
theorem guessed_decided : guessed.decision (vocabulary 1 1) = some guessDecisionR := by
  decide +kernel
theorem guessed_inputs :
    guessed.inputs (vocabulary 1 1) (lineDeployments 1 1) = some ⟨.bool, .bytes, .tuple []⟩ := by
  decide +kernel

-- The controls of admission: a seed of no slot has no room for the one coin of the block, and
-- a slot of no byte none for a Boolean coin.
example : (guessedAt 1 0).admitted (vocabulary 1 1) (lineDeployments 1 1) = false := by decide +kernel
example : (guessedAt 1 0).coinsPermitted (lineDeployments 1 1) = false := by decide +kernel
example : (guessedAt 0 1).admitted (vocabulary 1 1) (lineDeployments 1 1) = false := by decide +kernel
example : (guessedAt 0 1).coinsPermitted (lineDeployments 1 1) = false := by decide +kernel

/-! ### The hearer at any reader, in closed form -/

/-- The end of the hearing of the guess at the coin: the bit and the coin. -/
def guessAfter {Message : Type} (guess : El L.carrier .bool) :
    CoinOf L boolCoin → Hearing Message Coins (CoinOf L) (Val L.carrier) :=
  fun coin => .done (.tuple [.bool guess, .bool coin])

/-- The hearing of the guess at a reader: a bit is heard, a Boolean coin is drawn, and the two
are the transcript; a message that does not read is a rejection. -/
def guessBy {Message : Type} (read : Reader L Message) :
    Hearing Message Coins (CoinOf L) (Val L.carrier) :=
  .hear fun first =>
    match read .bool first with
    | none => .reject
    | some guess => .coin boolCoin (guessAfter guess)

/-- The generated hearer heard at any reader is the closed form at that reader. -/
theorem guess_closed {Message : Type} (read : Reader L Message) (stated : Bool) :
    hearingOfBy L read (meaning L guessHearerR [] [.bool stated]) = guessBy read := by
  refine congrArg Hearing.hear (funext fun first => ?_)
  split
  · rename_i guess found
    rw [show read .bool first = some guess from found]
    rfl
  · rename_i found
    rw [show read .bool first = none from found]

theorem guess_hearing (chosen : Resolved) (stated : El L.carrier .bool) :
    (valueInteraction L guessHearerR chosen [] .bool).hearing stated =
      guessBy (decode L.carrier) :=
  guess_closed (decode L.carrier) stated

-- A run: the hearing receives the bit `false`, draws the coin `true` and gives the two.
example : ((valueInteraction L guessHearerR guessDecisionR [] .bool).hearing false).advance
      [.heard (.bool false), .coin boolCoin true] =
    some (.done (.tuple [.bool false, .bool true])) :=
  (congrArg (Hearing.advance · _) (guess_hearing guessDecisionR false)).trans rfl

/-! ### The paths of the closed form -/

/-- A path that the closed form ends with a transcript along: a bit that reads, a coin, and
the transcript of the two. -/
theorem guessBy_done {Message : Type} {read : Reader L Message}
    {path : Path Message Coins (CoinOf L)} {transcript : Val L.carrier}
    (found : (guessBy read).advance path = some (.done transcript)) :
    ∃ (first : Message) (guess : El L.carrier .bool) (coin : CoinOf L boolCoin),
      path = [.heard first, .coin boolCoin coin] ∧ read .bool first = some guess ∧
        transcript = .tuple [.bool guess, .bool coin] := by
  rcases path with _ | ⟨step, rest⟩
  · cases found
  rcases step with first | ⟨type, value⟩
  swap
  · cases found
  change (match read .bool first with
    | none => Hearing.reject
    | some guess => Hearing.coin boolCoin (guessAfter guess)).advance rest = _ at found
  split at found
  · rcases rest with _ | ⟨step, rest⟩ <;> cases found
  rename_i guess reads
  rcases rest with _ | ⟨step, rest⟩
  · cases found
  rcases step with second | ⟨type, coin⟩
  · cases found
  change (if same : type = boolCoin then (guessAfter guess (same ▸ coin)).advance rest
    else none) = _ at found
  split at found
  · rename_i same
    subst same
    rcases rest with _ | ⟨step, rest⟩
    · cases found
      exact ⟨first, guess, coin, rfl, reads, rfl⟩
    · cases found
  · cases found

/-- A path along which the closed form stands at a coin: one bit that reads. -/
theorem guessBy_atCoin {Message : Type} {read : Reader L Message}
    {path : Path Message Coins (CoinOf L)}
    {hearing : Hearing Message Coins (CoinOf L) (Val L.carrier)}
    (found : (guessBy read).advance path = some hearing) (coin : hearing.atCoin = true) :
    ∃ (first : Message) (guess : El L.carrier .bool), path = [.heard first] ∧
      read .bool first = some guess ∧
        hearing = .coin boolCoin (guessAfter guess) := by
  rcases path with _ | ⟨step, rest⟩
  · cases found
    cases coin
  rcases step with first | ⟨type, value⟩
  swap
  · cases found
  change (match read .bool first with
    | none => Hearing.reject
    | some guess => Hearing.coin boolCoin (guessAfter guess)).advance rest = _ at found
  split at found
  · rcases rest with _ | ⟨step, rest⟩
    · cases found
      cases coin
    · cases found
  rename_i guess reads
  rcases rest with _ | ⟨step, rest⟩
  · cases found
    exact ⟨first, guess, rfl, reads, rfl⟩
  rcases step with second | ⟨type, value⟩
  · cases found
  change (if same : type = boolCoin then (guessAfter guess (same ▸ value)).advance rest
    else none) = _ at found
  split at found
  · rcases rest with _ | ⟨step, rest⟩
    · cases found
      cases coin
    · cases found
  · cases found

/-- No branch of the closed form has more than one block. -/
theorem guessBy_blocks {Message : Type} (read : Reader L Message) :
    (guessBy read).blocksAtMost 1 := by
  intro first
  change (match read .bool first with
    | none => .reject
    | some guess => .coin boolCoin (guessAfter guess) :
      Hearing Message Coins (CoinOf L) (Val L.carrier)).blocksAtMost 1
  split
  · trivial
  · intro coin
    trivial

/-- The block at the coin: one uniform Boolean coin. -/
theorem guess_block {Message : Type} (guess : El L.carrier .bool) :
    Hearing.block (.coin boolCoin (guessAfter guess) :
        Hearing Message Coins (CoinOf L) (Val L.carrier)) =
      (fun coin => ([.coin boolCoin coin], guessAfter guess coin)) <$>
        ($ᵗ (CoinOf L boolCoin)) := by
  simp only [Hearing.block, map_eq_bind_pure_comp]
  refine bind_congr fun coin => ?_
  rfl

/-! ### The decision at the false claim -/

/-- At the false claim the decision rejects where the bit is not the coin. -/
theorem guess_rejects {guess coin : Bool} (differs : guess ≠ coin) :
    meaning L guessDecisionR [] [.bool false, .tuple [.bool guess, .bool coin]] =
      exit .reject := by
  refine eq_exit_of_exitAt ?_
  cases guess <;> cases coin
  all_goals first | exact absurd rfl differs | rfl

-- And at the false claim it accepts where the bit is the coin.
example : meaning L guessDecisionR [] [.bool false, .tuple [.bool true, .bool true]] =
    pure (.tuple []) := rfl

/-! ### The record of soundness over universal values -/

/-- The predicate of the record: the claim holds, or the path starts with a guess of the
coin. -/
def guessedCoin (stated : El L.carrier .bool) (path : Path (Val L.carrier) Coins (CoinOf L))
    (_ : Unit) : Prop :=
  stated = true ∨ ∃ (guess : Bool) (rest : Path (Val L.carrier) Coins (CoinOf L)),
    path = .heard (.bool guess) :: .coin boolCoin guess :: rest

/-- The record of soundness of the generated programs over universal values: a false claim is
accepted only where the bit is the coin, which a uniform coin is with one half. -/
noncomputable def guessRecord :
    RoundByRound (valueInteraction L guessHearerR guessDecisionR [] .bool)
      (fun stated (_ : Unit) => stated = true) (fun _ (_ : Unit) => True)
      (Backward.unit (Val L.carrier) Coins (CoinOf L) (El L.carrier .bool))
      (fun _ _ => (1 : ENNReal) / 2) where
  holds := guessedCoin
  start := fun _ _ held => ⟨(), rfl, held.resolve_right fun ⟨_, _, empty⟩ => by cases empty⟩
  heard := fun _ path _ _ held => ⟨(), rfl, held.imp_right fun ⟨guess, rest, same⟩ => by
    rcases path with _ | ⟨first, _ | ⟨second, path⟩⟩
    · simp at same
    · simp at same
    · simp only [List.cons_append, List.cons.injEq] at same
      exact ⟨guess, path, by rw [same.1, same.2.1]⟩⟩
  finish := fun stated path transcript _ _ found accepted _ => ⟨(), rfl, by
    rcases Bool.eq_false_or_eq_true stated with held | refused
    · exact .inl held
    · right
      rw [guess_hearing] at found
      obtain ⟨first, guess, coin, rfl, reads, rfl⟩ := guessBy_done found
      rw [decode_bool reads]
      refine ⟨guess, [], ?_⟩
      by_cases same : guess = coin
      · rw [same]
      · subst refused
        exact absurd (guess_rejects same) accepted⟩
  bound := fun stated path hearing found atCoin => by
    rw [guess_hearing] at found
    obtain ⟨first, guess, rfl, reads, rfl⟩ := guessBy_atCoin found atCoin
    rw [decode_bool reads, guess_block, prEvent_map]
    rcases Bool.eq_false_or_eq_true stated with held | refused
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun coin event => ?_) zero_le
      obtain ⟨_, _, fresh⟩ := event
      exact fresh ⟨(), Backward.unit_along _ _ _ _, .inl held⟩
    · subst refused
      calc _ ≤ Pr{let coin ← $ᵗ (CoinOf L boolCoin)}[coin = guess] :=
            prEvent_mono _ _ _ fun coin event => by
              obtain ⟨_, after, _⟩ := event
              rcases after with held | ⟨other, rest, same⟩
              · cases held
              · obtain ⟨front, tail⟩ := List.cons.inj same
                obtain ⟨said, -⟩ := List.cons.inj tail
                exact (eq_of_heq (Path.Step.coin.inj said).2).trans
                  (Val.bool.inj (Path.Step.heard.inj front)).symm
        _ = 1 / 2 :=
          (SampleableType.prEvent_uniformSample_eq_singleton_natCard (α := CoinOf L boolCoin)
            guess).trans (by show ((Nat.card Bool : Nat) : ENNReal)⁻¹ = 1 / 2; simp)

/-! ### The goal -/

/-- The generated hearer asks only `receive` and `coin`, as its checked interface says. -/
theorem guess_only (stated : El L.carrier .bool) :
    Effects.Only [Core.coin.key, Core.receive.key]
      (meaning L guessHearerR [] [encode L.carrier .bool stated]) :=
  (Effects.of_checked L false guessHearerR (by decide +kernel) [] _).mono fun key inside => by
    change key ∈ [Core.receive.key, Core.coin.key] at inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside ⊢
    exact inside.symm

/-- The generated hearer ends with a verdict on every path: it hears, draws and gives the two,
and computes nothing that can stop. -/
theorem guess_total (stated : El L.carrier .bool) :
    EndsByVerdict (meaning L guessHearerR [] [encode L.carrier .bool stated]) := by
  intro first coin
  trivial

/-- The hearing over values has one block. -/
theorem guess_atMost (stated : El L.carrier .bool) :
    ((valueInteraction L guessHearerR guessDecisionR [] .bool).hearing stated).blocksAtMost 1 := by
  rw [guess_hearing]
  exact guessBy_blocks _

/-- The error of the goal at every budget is at least what the record gives: the queries of
the hash and the one proof, each at one half. -/
theorem guess_stated (budget : Budget) :
    ∃ bound, errorAt guessed.naturals budget [] guessGoal.error = some bound ∧
      ((budget table.charge + 1 : Nat) : ENNReal) * (1 ^ 1 * (1 / 2)) ≤ bound :=
  ⟨((budget queries : ENNReal) + (1 : ENNReal) / 1) * ((1 : ENNReal) / 2),
    by simp [guessed, guessedAt, guessGoal, errorAt, ratioTerms, NatExpr.eval?, queries], by
      show ((budget queries + 1 : Nat) : ENNReal) * _ ≤ _
      simp⟩

/-- **The goal of soundness of the guess deployed over the line**, at the registry of the table
of the line, from the record of its generated programs. -/
theorem guessed_holds :
    GoalStatement (lineDeployments 1 1) table.model guessed ⟨0, Nat.zero_lt_one⟩ := by
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := coins
  exact goal_of_line table QuodLibraryTests.Transport.Spec.found rfl installed
    (List.mem_singleton_self _) 1 le_rfl each guessed ⟨0, Nat.zero_lt_one⟩ rfl rfl rfl
    purpose 0 rfl rfl rfl rfl rfl guessed_heard guessed_decided guessed_inputs rfl written
    guess_only guess_total rfl (fun stated => stated = true) guessRecord 1
    guess_atMost (1 / 2) (fun _ _ => le_rfl) related guess_stated

/-- The goal stated at the assembly of the table: the statement with admission, at the registry
of its one model, whose registry of deployments reads the line. -/
theorem guessed_stated :
    table.assembly.statement table.assembly.names guessed ⟨0, Nat.zero_lt_one⟩ :=
  (Assembly.statement_iff (show table.assembly.names.units.Nodup from List.nodup_singleton _)).mpr
    ⟨rfl, installed, guessed_admitted, by decide +kernel, guessed_holds⟩

-- The controls of the statement: the statement layer's readers alone read no line, so the guess
-- has no verifier there and is not admitted.
example : guessed.verifier (vocabulary 1 1) .transcriptAndChannel = none := by decide +kernel
example : guessed.admitted (vocabulary 1 1) .transcriptAndChannel = false := by decide +kernel

-- The stated error at no query is one half, the chance of a guess of the coin.
example : errorAt guessed.naturals (fun _ => 0) [] guessGoal.error = some (1 / 2) := by
  simp [guessed, guessedAt, guessGoal, errorAt, ratioTerms, NatExpr.eval?]

/-! ## The sender

The line's reader gives the guess a prover: the sender at the root of the guess's verifier,
around the speaking group's program, which takes the claim and the prover's witness, a bit. It
is checked code, and it takes a tag, the claim and the witness and gives the bytes of a proof.
The scheme's relation takes a witness of the empty tuple, not the speaking group's bit, so the
calling convention of the prover does not hold, and the guess has no game of completeness. Its
law (`senderInstance_process`) is stated at the installation of the table's unit, at the
root of the guess's verifier, at every speaker and every tag, claim and witness. The controls:
the reader gives no sender of a speaking group of no witness, nor over a context. -/

example : (guessed.prover (vocabulary 1 1) (lineDeployments 1 1)).any
    (·.checked (vocabulary 1 1) false) = true := by decide +kernel
example : guessed.proverInputs (vocabulary 1 1) (lineDeployments 1 1) = none := by decide +kernel
example : (guessed.prover (vocabulary 1 1) (lineDeployments 1 1)).map
    (parametersAt · guessed.naturals) = some [.bytes, .bool, .bool] := by decide +kernel

/-- The root of the guess's verifier, at which its sender starts the line. -/
def guessRoot : ByteArray :=
  lineRoot purpose 0 1 1 guessHearerR guessDecisionR 0
    [.bool, .tuple [.bool, .bool], .tuple []] []

-- The law of the sender at the installation of the table's unit and the root of the guess.
example (speaker : Resolved) (spokenType : Ty)
    (values : ElAll table.model.interpretation.carrier [.bytes, .bool, .bool]) :
    meaning table.model.interpretation (senderInstance guessRoot 0 1 1 speaker 0 2
        [.bool, .bool, spokenType] []) [] (encodeAll table.model.interpretation.carrier _ values) =
      senderProcess table.model.interpretation 0 lineInstalled.installation.admitted
        guessRoot.data.toList (lineInput table.model.interpretation 0 [] .bool values.1 values.2.1)
        (meaning table.model.interpretation speaker ([] ++ List.range 2)
          [encode table.model.interpretation.carrier .bool values.2.1,
            encode table.model.interpretation.carrier .bool values.2.2.1]) :=
  senderInstance_process lineInstalled.installation guessRoot 0 speaker [] 2 .bool .bool
    spokenType [] .bool .bool rfl values

-- The controls: a speaking group that takes no witness, or two, has no sender, and a stage over
-- a context has none.
example (purpose : List UInt8) (signature : DescriptionSignature) (hearing decision : Resolved) :
    lineProver purpose 0 1 1 signature hearing decision guessHearerR = none := rfl
example : (lineReader 1 1).prover (lineDeployment purpose 0 1 1) [.bool]
    guessingLinked.source.signature guessHearerR guessDecisionR guessHearerR = none := rfl

end QuodLibraryTests.Transport.Generated
