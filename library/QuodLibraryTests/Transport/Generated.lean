module

import Demonstrandum.Semantics.Checked.HandleValues
import QuodLibraryTests.Transport.Table
import QuodLibraryTests.Transport.Programs
import QuodLibrary.Transport.Sender
import QuodLibrary.Transport.Complete
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Fixed
import DemonstrandumTests.Support.Sources
import Demonstrandum.Bridge.World.Coins
import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Checked.EffectBound
import Quod.Datum.Check.Code
import Quod.Datum.Equality
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! The goals of schemes whose programs are generated, deployed over the line, at the registry
of the table of the line, whose units supply the reader of the line, from `goal_of_line` and
`complete_of_line` with every hypothesis discharged.

The first is the silent protocol: its hearer hears nothing and draws nothing, so the record
has no error. The second guesses a coin: the prover says a bit, the verifier draws a Boolean
coin, and the decision is told that the claim holds or the bit is the coin. Its hearer receives
a value and draws a coin, so the hypotheses of `goal_of_line` about the hearing hold of a run
that hears and draws; its decision calls the told check, linked as a child. The record is the
guess of a coin at one half; the error stated is one half, times the ratio of the bias of a slot
of one byte, at each line asked and at the proof.
Its statement at the assembly of the table is that of an admitted scheme: the widest block of
its hearer, one coin, fits the seed of one slot, and a Boolean coin fits a slot of one byte.
Its goal of completeness, with no error, follows from `complete_of_line`: the program that
projection gives of its speaking group, which the kernel reads at the wire as the bit said and
a coin awaited, fails the hearer and the decision with no chance at a true claim, by the rules
of a value said, a coin awaited and a return; and the one value that the hearer hears on the
way to an end is a bit, which reads back from its chunk.

The controls: the guess over a seed of no slot, or over slots of no byte, is refused, and so
is the guess at the statement layer's readers alone, which read no line; at the false claim the
decision rejects where the bit is not the coin and accepts where it is; the stated error at no
query is one half; and at the false claim the speaking group's program does not pass with no
chance, since the decision rejects where the coin is not its bit.

Last, the fields of the two records that say types: at types at which one of them fails, a scheme
over the line has its verifier and lacks a calling convention. -/

namespace QuodLibraryTests.Transport.Generated

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodLibraryTests.Transport.Table
open QuodLibraryTests.Transport.Programs (lineDeployments)
open DemonstrandumTests (silent silentStage)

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

/-- The live program of the verifier that projection gives: of the claim and no witness, at the
address of its one role, it hears nothing, and gives the empty transcript, the output and the
result of its role. -/
def silentListener : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.bool, .tuple []], .tuple [.tuple [], .tuple [], .tuple [.tuple []]], ⟨[], []⟩⟩
  body := .mk [.compute (.tuple []) (.tuple []), .compute (.tuple []) (.tuple []),
    .compute (.tuple [.tuple []]) (.tuple [1]),
    .compute (.tuple [.tuple [], .tuple [], .tuple [.tuple []]]) (.tuple [1, 2, 0])] 0

/-- The hearer that projection gives: it calls the verifier's live program at the claim, no
witness and the address of the one role, and gives its transcript. It hears nothing. -/
def silentHearer : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := [silentListener.signature]
  packages := []
  signature := ⟨0, [.bool], .tuple [], ⟨[], []⟩⟩
  body := .mk [.compute (.tuple []) (.tuple []),
    .call (.tuple [.tuple [], .tuple [], .tuple [.tuple []]]) 0 [.literal 0] [1, 0],
    .compute (.tuple []) (.project 0 0)] 0

/-- The decision that projection gives: it accepts. -/
def silentDecision : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .tuple []], .tuple [], ⟨[], []⟩⟩
  body := .mk [.compute (.tuple []) (.tuple [])] 0

def silentListenerR : Resolved := .mk silentListener 0 [] [] [] []
def silentHearerR : Resolved := .mk silentHearer 0 [] [] [(silentListenerR, [])] []
def silentDecisionR : Resolved := .mk silentDecision 0 [] [] [] []

theorem lined_admitted : lined.admitted (vocabulary 1 1) (lineDeployments 1 1) = true := by
  decide +kernel
theorem lined_listens :
    silentClaim.roleProgram? (vocabulary 1 1) (.live [0]) = some silentListenerR := by
  decide +kernel
theorem lined_heard : lined.hearer (vocabulary 1 1) = some silentHearerR := by decide +kernel
theorem lined_decided : lined.decision (vocabulary 1 1) = some silentDecisionR := by decide +kernel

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

/-- **The silent protocol deployed over the line at the table**: the record of data that the
proof of its goal starts from. The keys of the two interfaces are decided by the kernel. -/
theorem lined_deployed :
    LineDeployed table.assembly.deployments table lined purpose 0 silentClaim silentHearerR
      silentDecisionR .bool (.tuple []) :=
  ⟨lineInstalled, rfl, rfl, rfl,
    generated_lineVerifier lined rfl rfl rfl rfl lined_decided lined_heard, lined_heard,
    lined_decided, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, rfl⟩

-- The hearer only hears and draws and the decision is how it ends, from the record, at every
-- naturals and arguments.
example (stated : El L.carrier .bool) : Effects.Only [Core.coin.key, Core.receive.key]
    (meaning L silentHearerR [] [encode L.carrier .bool stated]) := lined_deployed.only L _ _
example (stated : El L.carrier .bool) (transcript : Val L.carrier) :
    ∃ outcome : Except Ending (Val L.carrier),
      meaning L silentDecisionR [] [encode L.carrier .bool stated, transcript] = orEnd outcome :=
  lined_deployed.decides L _ _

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

theorem lined_holds :
    GoalStatement (lineDeployments 1 1) table.model lined ⟨0, Nat.zero_lt_one⟩ := by
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := coins
  exact goal_of_line table lined ⟨0, Nat.zero_lt_one⟩ rfl rfl rfl lined_deployed written
    (fun _ => True) silentRecord 0 silent_atMost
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

/-- The relation of the guess: the claim, of the prover's witness. The witness of a relation is
what the honest prover is given, and the prover's role takes the bit that it says; the claim
holds or not whatever that bit is, so the relation does not read it. -/
def guessRelation : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .bool], .bool, ⟨[], []⟩⟩
  body := .mk [] 1

def guessRelationR : Resolved := .mk guessRelation 0 [] [] [] []

example : guessRelation.check = .ok () := by decide +kernel

/-- The claim holds exactly where the relation holds of it and some bit. -/
theorem guess_related (stated : El L.carrier .bool) :
    stated = true ↔ ∃ witnessed : El L.carrier .bool,
      relates L guessRelationR [] [encode L.carrier .bool stated,
        encode L.carrier .bool witnessed] := by
  have gives : ∀ witnessed : El L.carrier .bool, meaning L guessRelationR []
      [encode L.carrier .bool stated, encode L.carrier .bool witnessed] =
        pure (.bool stated) := fun _ => rfl
  refine ⟨fun held => ⟨(false : El L.carrier .bool), ?_⟩, fun ⟨witnessed, held⟩ => ?_⟩
  · subst held
    exact gives _
  · have same : meaning L guessRelationR [] _ = pure (.bool true) := held
    rw [gives, OracleComp.pure_inj] at same
    exact Val.bool.inj same

/-- Soundness, with the error of a guess of the coin at each line asked and at the proof, times
the ratio of the bias of a slot of one byte. -/
def guessGoal : Goal Resolved where
  property := Property.soundness
  construction := none
  reductions := []
  error := .mul (.add (.count queries) (.ratio (.literal 1) (.literal 1)))
    (.mul (.ratio (.literal 17) (.literal 16)) (.ratio (.literal 1) (.literal 2)))

/-- Completeness, with no error: the honest run over the line accepts a true claim. -/
def guessComplete : Goal Resolved :=
  ⟨Property.completeness, none, [], .ratio (.literal 0) (.literal 1)⟩

/-- The guess deployed over the line, at a width of slot and a capacity of the seed. -/
def guessedAt (width capacity : Nat) : CheckedScheme :=
  ⟨[guessingLinked], guessRelationR, lineDeployment purpose 0 width capacity, [],
    [guessGoal, guessComplete]⟩

/-- The guess deployed over the line of the table: one slot of one byte. -/
abbrev guessed : CheckedScheme := guessedAt 1 1

/-- The live program of the verifier that projection gives: of the claim and no witness, at the
addresses of the two roles, it receives the bit, draws the coin, and gives the transcript of
both, the output and the result of its role. -/
def guessListener : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [.bool, .tuple []],
    .tuple [.tuple [.bool, .bool], .tuple [], .tuple [.tuple []]],
    [Core.coin.key, Core.receive.key]⟩
  body := .mk [.op .bool Core.receive.key ⟨[], [.bool]⟩ [],
    .op .bool Core.coin.key ⟨[], [.bool]⟩ [],
    .compute (.tuple []) (.tuple []),
    .compute (.tuple [.bool, .bool]) (.tuple [2, 1]),
    .compute (.tuple [.tuple []]) (.tuple [1]),
    .compute (.tuple [.tuple [.bool, .bool], .tuple [], .tuple [.tuple []]]) (.tuple [1, 2, 0])] 0

/-- The hearer that projection gives: it calls the verifier's live program at the claim, no
witness and the addresses of the two roles, and gives its transcript, the bit and the coin. -/
def guessHearer : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := [guessListener.signature]
  packages := []
  signature := ⟨0, [.bool], .tuple [.bool, .bool], [Core.coin.key, Core.receive.key]⟩
  body := .mk [.compute (.tuple []) (.tuple []),
    .call (.tuple [.tuple [.bool, .bool], .tuple [], .tuple [.tuple []]]) 0
      [.literal 0, .literal 1] [1, 0],
    .compute (.tuple [.bool, .bool]) (.project 0 0)] 0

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

def guessListenerR : Resolved := .mk guessListener 0 [] [] [] []
def guessHearerR : Resolved := .mk guessHearer 0 [] [] [(guessListenerR, [])] []
def guessDecisionR : Resolved := .mk guessDecision 0 [] [] [(.mk passes 0 [] [] [] [], [])] []

theorem guessed_admitted : guessed.admitted (vocabulary 1 1) (lineDeployments 1 1) = true := by
  decide +kernel
theorem guessed_listens :
    guessingLinked.roleProgram? (vocabulary 1 1) (.live [1]) = some guessListenerR := by
  decide +kernel
theorem guessed_heard : guessed.hearer (vocabulary 1 1) = some guessHearerR := by decide +kernel
theorem guessed_decided : guessed.decision (vocabulary 1 1) = some guessDecisionR := by
  decide +kernel
theorem guessed_inputs :
    guessed.inputs (vocabulary 1 1) (lineDeployments 1 1) = some ⟨.bool, .bytes, .bool⟩ := by
  decide +kernel

-- The controls of admission: a seed of no slot has no room for the one coin of the block, and
-- a slot of no byte none for a Boolean coin.
example : (guessedAt 1 0).admitted (vocabulary 1 1) (lineDeployments 1 1) = false := by
  decide +kernel
example : (guessedAt 1 0).coinsPermitted (lineDeployments 1 1) = false := by decide +kernel
example : (guessedAt 0 1).admitted (vocabulary 1 1) (lineDeployments 1 1) = false := by
  decide +kernel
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
        obtain ⟨output, returned⟩ := accepted
        exact (exit_ne_pure _ output ((guess_rejects same).symm.trans returned)).elim⟩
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

/-- **The guess deployed over the line at the table**: the record of data that the proofs of
its two goals start from. -/
theorem guessed_deployed :
    LineDeployed table.assembly.deployments table guessed purpose 0 guessingLinked guessHearerR
      guessDecisionR .bool .bool :=
  ⟨lineInstalled, rfl, rfl, rfl,
    generated_lineVerifier guessed rfl rfl rfl rfl guessed_decided guessed_heard, guessed_heard,
    guessed_decided, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, rfl⟩

-- The controls of the record. The guess at a slot of two bytes is not deployed over the line
-- of the table, whose slots have one: the registry of the table reads no such deployment, and
-- generates no verifier of it.
example : ¬ LineDeployed table.assembly.deployments table (guessedAt 2 1) purpose 0 guessingLinked
    guessHearerR guessDecisionR .bool .bool :=
  fun line => absurd line.generated (by decide +kernel)
-- The convention of the games is the scheme's: a record at another witness is refused.
example : ¬ LineDeployed table.assembly.deployments table guessed purpose 0 guessingLinked
    guessHearerR guessDecisionR .bool .nat :=
  fun line => absurd (line.inputs.symm.trans guessed_inputs) (by decide)

/-- The hearing over values has one block. -/
theorem guess_atMost (stated : El L.carrier .bool) :
    ((valueInteraction L guessHearerR guessDecisionR [] .bool).hearing stated).blocksAtMost 1 := by
  rw [guess_hearing]
  exact guessBy_blocks _

/-- The error of the goal at every budget is at least what the record gives: the queries of
the hash and the one proof, each at one half times the ratio of a slot. -/
theorem guess_stated (budget : Budget) :
    ∃ bound, errorAt guessed.naturals budget [] guessGoal.error = some bound ∧
      ((budget table.charge + 1 : Nat) : ENNReal) * (slotRatio 1 ^ 1 * (1 / 2)) ≤ bound :=
  ⟨((budget queries : ENNReal) + (1 : ENNReal) / 1) * ((17 : ENNReal) / 16 * ((1 : ENNReal) / 2)),
    by simp [guessed, guessedAt, guessGoal, errorAt, ratioTerms, NatExpr.eval?, queries], by
      show ((budget queries + 1 : Nat) : ENNReal) * _ ≤ _
      simp [slotRatio_one]⟩

/-- **The goal of soundness of the guess deployed over the line**, at the registry of the table
of the line, from the record of its generated programs. -/
theorem guessed_holds :
    GoalStatement (lineDeployments 1 1) table.model guessed ⟨0, Nat.zero_lt_two⟩ := by
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := coins
  exact goal_of_line table guessed ⟨0, Nat.zero_lt_two⟩ rfl rfl rfl guessed_deployed written
    (fun stated => stated = true) guessRecord 1
    guess_atMost (1 / 2) (fun _ _ => le_rfl) guess_related guess_stated

/-- The goal stated at the assembly of the table: the statement with admission, at the registry
of its one model, whose registry of deployments reads the line. -/
theorem guessed_stated :
    table.assembly.statement table.assembly.names guessed ⟨0, Nat.zero_lt_two⟩ :=
  (Assembly.statement_iff (show table.assembly.names.units.Nodup from List.nodup_singleton _)).mpr
    ⟨rfl, installed, guessed_admitted, by decide +kernel, guessed_holds⟩

-- The controls of the statement: the statement layer's readers alone read no line, so the guess
-- has no verifier there and is not admitted.
example : guessed.verifier (vocabulary 1 1) .transcriptAndChannel = none := by decide +kernel
example : guessed.admitted (vocabulary 1 1) .transcriptAndChannel = false := by decide +kernel

-- The stated error at no query is one half, the chance of a guess of the coin, times the ratio
-- of a slot of one byte.
example : errorAt guessed.naturals (fun _ => 0) [] guessGoal.error =
    some (17 / 16 * (1 / 2)) := by
  simp [guessed, guessedAt, guessGoal, errorAt, ratioTerms, NatExpr.eval?]

/-! ## The sender

The line's reader gives the guess a prover: the sender at the root of the guess's verifier,
around the speaking group's program, which takes the claim and the prover's witness, a bit. It
is checked code, and it takes a tag, the claim and the witness and gives the bytes of a proof.
The relation's witness is that bit, so the calling convention of the prover holds. Its law
(`senderInstance_process`) holds at the installation of the table's unit, at the root of the
guess's verifier, at every speaker and every tag, claim and witness. The controls: the reader
gives no sender of a speaking group of no witness, nor over a context. -/

example : (guessed.prover (vocabulary 1 1) (lineDeployments 1 1)).any
    (·.checked (vocabulary 1 1) false) = true := by decide +kernel
example : guessed.proverInputs (vocabulary 1 1) (lineDeployments 1 1) =
    some ⟨.bool, .bytes, .bool⟩ := by decide +kernel
example : (guessed.prover (vocabulary 1 1) (lineDeployments 1 1)).map
    (parametersAt · guessed.naturals) = some [.bytes, .bool, .bool] := by decide +kernel

/-- The root of the guess's verifier, at which its sender starts the line. -/
def guessRoot : ByteArray := lineRoot purpose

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
example (purpose : List UInt8) (signature : DescriptionSignature) :
    lineProver purpose 0 1 1 signature guessHearerR = none := rfl
example : (lineReader 1 1).prover (vocabulary 1 1) (lineDeployment purpose 0 1 1) [.bool]
    guessingLinked.source.signature guessDecisionR guessHearerR = none := rfl

/-! ## The goal of completeness

The goal of completeness of the guess, with no error, follows from `complete_of_line` with
every hypothesis discharged. The speaking group's program that projection gives says the bit
and awaits the coin, which the kernel reads at the wire; at a true claim it fails the hearer
and the decision with no chance, since the decision accepts a true claim at every coin. The
hearer hears one value on the way to an end, a bit, which reads back from its chunk. The
one coin follows the bit heard, at the
first slot, and a Boolean coin is read from every byte, so the line adds no error. The control:
at the false claim the program does not pass with no chance. -/

/-- The program of the speaking group that projection gives: it says the witness, hears the
coin, and gives the transcript of the two, the output and its own output. -/
def guessSpeaker : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨2, [.bool, .bool], .tuple [.tuple [.bool, .bool], .tuple [], .tuple [.tuple []]],
    ⟨[Core.send.key, Core.getCoin.key], []⟩⟩
  body := .mk [
    .op (.tuple []) Core.send.key ⟨[], [.bool]⟩ [0],
    .op .bool Core.getCoin.key ⟨[], [.bool]⟩ [],
    .compute (.tuple []) (.tuple []),
    .compute (.tuple [.bool, .bool]) (.tuple [3, 1]),
    .compute (.tuple [.tuple []]) (.tuple [1]),
    .compute (.tuple [.tuple [.bool, .bool], .tuple [], .tuple [.tuple []]]) (.tuple [1, 2, 0])] 0

def guessSpeakerR : Resolved := .mk guessSpeaker 0 [] [] [] []

theorem guessed_spoke : guessed.speaker (vocabulary 1 1) = some guessSpeakerR := by
  decide +kernel

/-- At the true claim the decision accepts every bit and coin. -/
theorem guess_accepts (guess coin : Bool) :
    meaning L guessDecisionR [] [.bool true, .tuple [.bool guess, .bool coin]] =
      pure (.tuple []) := by
  cases guess <;> cases coin <;> rfl

/-- The speaking group's program, read at the wire: the bit said, a coin awaited, and the
transcript of the two with the outputs. -/
theorem guess_wire (stated known : Bool) :
    simulateQ (classify L)
        (meaning L guessSpeakerR ([] ++ List.range 2) [.bool stated, .bool known]) =
      ((liftM ((wireSpec (Val L.carrier) (CoinOf L) + signature L).query
        (.inl (.say (.bool known)))) : LineSpeaking L Unit) >>= fun _ =>
      (liftM ((wireSpec (Val L.carrier) (CoinOf L) + signature L).query
        (.inl (.coin boolCoin))) : LineSpeaking L (CoinOf L boolCoin)) >>= fun coin =>
      pure (.tuple [.tuple [.bool known, .bool coin], .tuple [], .tuple [.tuple []]])) := by
  cases stated <;> cases known <;> kernel_rfl

/-- **The speaking group's program passes the hearer and the decision of the guess**, with no
chance of failure, at a related claim: the claim is true, the hearer hears the bit said and
draws the coin awaited, and the decision accepts a true claim at every coin. -/
theorem guess_passes (stated : El L.carrier .bool) (known : Bool)
    (related : relates L guessRelationR []
      [encode L.carrier .bool stated, encode L.carrier .bool known]) :
    FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
      ((valueInteraction L guessHearerR guessDecisionR [] .bool).hearing stated)
      (simulateQ (classify L) (meaning L guessSpeakerR ([] ++ List.range 2)
        [encode L.carrier .bool stated, encode L.carrier .bool known]))
      (fun transcript _ =>
        (valueInteraction L guessHearerR guessDecisionR [] .bool).accepts stated transcript ())
      0 := by
  have held : stated = true := (guess_related stated).mpr ⟨known, related⟩
  have read : decode L.carrier .bool (.bool known) = some known := rfl
  rw [guess_hearing]
  subst held
  change FailsAtMost _ _ _ (simulateQ (classify L)
    (meaning L guessSpeakerR ([] ++ List.range 2) [.bool true, .bool known])) _ _
  rw [guess_wire]
  unfold guessBy
  refine FailsAtMost.say ?_
  simp only [read]
  refine FailsAtMost.coin fun coin => ?_
  refine FailsAtMost.pure ?_
  exact ⟨.tuple [], guess_accepts known coin⟩

/-- **The one value that the hearer of the guess hears on the way to an end reads back from its
chunk**: it is a bit. -/
theorem guess_readable (stated : El L.carrier .bool) :
    ((valueInteraction L guessHearerR guessDecisionR [] .bool).hearing stated).HearsOnly
      (ReadsBack (I := L) 0) := by
  intro path transcript reached message inside
  rw [guess_hearing] at reached
  obtain ⟨first, guess, coin, rfl, reads, -⟩ := guessBy_done reached
  simp only [Path.messages, List.mem_singleton] at inside
  subst inside
  rw [← Provenance.reencode _ _ _ reads]
  intro type _ _ decoded
  cases type with
  | bool =>
    cases decoded
    cases guess <;> rfl
  | _ => cases decoded

/-- The speaking group's program, against a chooser of coins, says the prover's bit and hears the
coin that the chooser gives after it. -/
theorem guess_said (stated known : Bool)
    (choose : ValuePath L → (type : Coins) → CoinOf L type) :
    (simulateQ (chooserSpeaker L choose)
        (meaning L guessSpeakerR ([] ++ List.range 2) [.bool stated, .bool known])).run [] =
      pure (.tuple [.tuple [.bool known, .bool (choose [.heard (.bool known)] boolCoin)],
          .tuple [], .tuple [.tuple []]],
        [.heard (.bool known), .coin boolCoin (choose [.heard (.bool known)] boolCoin)]) := by
  cases stated <;> cases known <;> kernel_rfl

/-- A chooser of coins that gives the other bit at the Boolean coin. -/
noncomputable def otherBit (known : Bool) : ValuePath L → (type : Coins) → CoinOf L type :=
  fun _ type =>
    if same : type = boolCoin then same ▸ (!known : CoinOf L boolCoin) else Classical.ofNonempty

-- The control: at the false claim the program does not pass with no chance. Against the chooser
-- of the other bit it says its bit and hears the other, and the decision rejects the two.
example (known : Bool) :
    ¬ FailsAtMost (fixedly ⟨fun _ => none⟩) uniformly
      ((valueInteraction L guessHearerR guessDecisionR [] .bool).hearing false)
      (simulateQ (classify L) (meaning L guessSpeakerR ([] ++ List.range 2)
        [.bool false, .bool known]))
      (fun transcript _ =>
        (valueInteraction L guessHearerR guessDecisionR [] .bool).accepts false transcript ())
      0 := by
  intro passes
  obtain ⟨result, path, transcript, said, reached, kept, -⟩ :=
    chooser_returns passes (otherBit known)
  have other : otherBit known [.heard (.bool known)] boolCoin = !known :=
    dite_eq_left_of_eq_true (eq_true rfl)
  rw [guess_said, other, OracleComp.pure_inj] at said
  obtain ⟨-, rfl⟩ := Prod.mk.inj said
  have ended : ((valueInteraction L guessHearerR guessDecisionR [] .bool).hearing false).advance
      [.heard (.bool known), .coin boolCoin !known] =
        some (.done (.tuple [.bool known, .bool !known])) :=
    (congrArg (Hearing.advance · _) (guess_hearing guessDecisionR false)).trans rfl
  obtain rfl : Val.tuple [.bool known, .bool !known] = transcript :=
    Hearing.done.inj (Option.some.inj (ended.symm.trans reached))
  obtain ⟨output, returned⟩ := kept
  exact exit_ne_pure _ output ((guess_rejects (by cases known <;> decide)).symm.trans returned)

/-- The line's slots permit the hearing of the guess: its one block holds one coin, a Boolean,
which a slot of one byte reduces to. -/
theorem guess_permitted (stated : El L.carrier .bool) :
    ((valueInteraction L guessHearerR guessDecisionR [] .bool).hearing stated).permits
      (fun type => slotSupports L 1 type = true) 1 := by
  rw [guess_hearing]
  intro first
  change (match decode L.carrier .bool first with
    | none => .reject
    | some guess => .coin boolCoin (guessAfter guess) :
      Hearing (Val L.carrier) Coins (CoinOf L) (Val L.carrier)).permitsWithin _ 1 1
  split
  · trivial
  · exact ⟨by decide +kernel, fun _ => trivial⟩

/-- **The guess deployed over the line with its prover**: the speaking group's program, of the
claim and the prover's bit, says and hears coins, and the convention of the prover is the
games'. -/
theorem guessed_proved :
    LineProved table.assembly.deployments table guessed purpose 0 guessingLinked guessHearerR
      guessDecisionR guessSpeakerR .bool .bool .bool .bool :=
  ⟨guessed_deployed, guessed_spoke,
    generated_lineProver guessed rfl rfl rfl rfl guessed_decided guessed_spoke, nofun, rfl, rfl,
    rfl, by decide +kernel⟩

-- The control of the keys: the speaking group's program says, so its interface is not within
-- the keys of a hearer, and the record with it in the hearer's place is refused.
example : ¬ LineDeployed table.assembly.deployments table guessed purpose 0 guessingLinked
    guessSpeakerR guessDecisionR .bool .bool :=
  fun line => absurd line.hears (by decide +kernel)

/-- The error of the goal of completeness is zero at every budget. -/
theorem guess_complete_stated (budget : Budget) :
    ∃ bound, errorAt guessed.naturals budget [] guessComplete.error = some bound :=
  ⟨0, by simp [guessed, guessedAt, guessComplete, errorAt, ratioTerms, NatExpr.eval?]⟩

/-- **The goal of completeness of the guess deployed over the line**, with no error, at the
registry of the table of the line, from the bound of its speaking group's program against its
hearer and decision. -/
theorem guessed_complete :
    GoalStatement (lineDeployments 1 1) table.model guessed ⟨1, Nat.one_lt_two⟩ := by
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := coins
  exact complete_of_line table guessed ⟨1, Nat.one_lt_two⟩ rfl rfl rfl guessed_proved
    (fun stated known related tape => by
      rw [guessed_proved.unsampled (by decide +kernel)]
      exact guess_passes stated known related)
    guess_readable guess_permitted guess_complete_stated

/-- The goal of completeness stated at the assembly of the table. -/
theorem guessed_complete_stated :
    table.assembly.statement table.assembly.names guessed ⟨1, Nat.one_lt_two⟩ :=
  (Assembly.statement_iff (show table.assembly.names.units.Nodup from List.nodup_singleton _)).mpr
    ⟨rfl, installed, guessed_admitted, by decide +kernel, guessed_complete⟩

/-! ## The fields that give the calling conventions

Of the types of the stage, of the relation and of the speaking group's program the two records say
what the calling conventions of the games follow from (`LineDeployed.inputs`,
`LineProved.convention`). Each of these fields has its control: a protocol of provers and the
verifier that says nothing, at types at which this field fails and the others hold. Its scheme has a
verifier, and a convention does not follow: that of the games where a field of `LineDeployed` fails,
that of the prover where one of `LineProved` does. -/

/-- The types of a protocol that says nothing: of its claim, its prover's witness, the witnesses of
further provers and its output, and those that its relation takes and gives. -/
structure Types where
  claim : Ty := .bool
  witness : Ty := .bool
  others : List Ty := []
  output : Ty := .tuple []
  takes : List Ty := [.bool, .bool]
  gives : Ty := .bool

namespace Types

/-- A value of the type of the Booleans or of the empty tuple. -/
def value (type : Ty) : Expression := if type = .bool then .boolean true else .tuple []

variable (types : Types)

/-- The protocol. Its roles end with the empty tuple. -/
def stage : ResolvedDescription :=
  .mk { silent (vocabulary 1 1) 0 types.claim with
    signature := ⟨0,
      (types.witness :: types.others).map (⟨false, ·, .tuple [], ⟨[], []⟩, [], []⟩) ++
        [⟨true, .tuple [], .tuple [], ⟨[], []⟩, [], []⟩],
      types.claim, types.output, .tuple [], ⟨[], []⟩⟩
    body := .mk [.shared (.compute types.output (value types.output)),
      .shared (.compute (.tuple []) (.tuple []))] (1 :: 0 :: 0 :: types.others.map fun _ => 0) }
    0 [] [] [] [] []

/-- The protocol deployed over the line, with a relation that does not read what it takes. -/
def scheme : CheckedScheme where
  stages := [types.stage]
  relation := .mk { everything with
    signature := ⟨0, types.takes, types.gives, ⟨[], []⟩⟩
    body := .mk [.compute types.gives (value types.gives)] 0 } 0 [] [] [] []
  deployment := lineDeployment purpose 0 1 1
  naturals := []
  goals := []

/-- What `LineDeployed` asks of the types at a claim and a witness: its fields `typed` and `gives`,
and the four of the relation. -/
def deployed (claim witness : GroundTy) : List Bool :=
  let relation := types.scheme.relation
  [decide (claim = types.claim.eval [] [] []), decide (types.output.eval [] [] [] = .tuple []),
    decide (parametersAt relation [] = [claim, witness]),
    decide (relation.signature.result.eval [] [] [] = .bool),
    GroundTy.isDataAll [claim, witness], claim.hasValue]

/-- What `LineProved` asks of them besides, at the slots of the claim and of the first witness: its
fields `shaped`, `known` and `valued`. -/
def proved (witness : GroundTy) : List Bool :=
  [(types.scheme.speaker (vocabulary 1 1)).any
      (·.signature.parameters == [types.claim, types.witness]),
    decide (witness = types.witness.eval [] [] []), witness.hasValue]

/-- Whether the scheme has its verifier, the convention of the games and that of the prover. -/
def has : List Bool :=
  [(types.scheme.verifier (vocabulary 1 1) (lineDeployments 1 1)).isSome,
    (types.scheme.inputs (vocabulary 1 1) (lineDeployments 1 1)).isSome,
    (types.scheme.proverInputs (vocabulary 1 1) (lineDeployments 1 1)).isSome]

end Types

/-- A type with no value. -/
def empty : Ty := .bounded (.literal 0)

/-- The types at which one field of `LineDeployed` fails, for each in order, with the claim and the
witness: a relation of another claim than the stage's, an output, a relation of the claim alone, one
that gives no Boolean, one of a handle, and a claim with no value. -/
def undeployed : List (Types × GroundTy × GroundTy) := [
  ({ takes := [.nat, .bool] }, .nat, .bool),
  ({ output := .bool }, .bool, .bool),
  ({ takes := [.bool] }, .bool, .bool),
  ({ gives := .tuple [] }, .bool, .bool),
  ({ takes := [.bool, .handle key% "message" [] []] }, .bool, .handle key% "message" [] []),
  ({ claim := empty, takes := [empty, .bool] }, .bounded 0, .bool)]

/-- The types at which one of `LineProved` fails: two provers, a prover of another witness than the
relation's, and a witness with no value. -/
def unproved : List (Types × GroundTy × GroundTy) := [
  ({ others := [.bool] }, .bool, .bool),
  ({ takes := [.bool, .nat] }, .bool, .nat),
  ({ takes := [.bool, empty], witness := empty }, .bool, .bounded 0)]

-- Where every field holds there are both conventions.
example : let types : Types := {}
    (types.deployed .bool .bool, types.proved .bool, types.has) =
      (List.replicate 6 true, List.replicate 3 true, List.replicate 3 true) := by decide +kernel
-- Of the first types each lacks its own field, and the convention of the games.
example : undeployed.map (fun (types, claim, witness) => types.deployed claim witness) =
      (List.range 6).map (fun lacked => (List.range 6).map (· != lacked)) ∧
    undeployed.map (·.1.has) = List.replicate 6 [true, false, false] := by decide +kernel
-- Of the others each has all those, lacks one of the prover's, and the convention of the prover.
example : unproved.map (fun (types, claim, witness) => types.deployed claim witness) =
      List.replicate 3 (List.replicate 6 true) ∧
    unproved.map (fun (types, _, witness) => types.proved witness) =
      (List.range 3).map (fun lacked => (List.range 3).map (· != lacked)) ∧
    unproved.map (·.1.has) = List.replicate 3 [true, true, false] := by decide +kernel

-- So none of them is deployed over the line as the records say, at any types and programs.
example {types : Types} {asked : GroundTy × GroundTy} (member : (types, asked) ∈ undeployed)
    {stage : ResolvedDescription} {hearer decision : Resolved} {claim witness : GroundTy} :
    ¬ LineDeployed table.assembly.deployments table types.scheme purpose 0 stage hearer decision
      claim witness := fun line =>
  have none : ∀ entry ∈ undeployed,
      (entry.1.scheme.inputs (vocabulary 1 1) (lineDeployments 1 1)).isSome = false := by
    decide +kernel
  Bool.false_ne_true ((none _ member).symm.trans (congrArg Option.isSome line.inputs))
example {types : Types} {asked : GroundTy × GroundTy} (member : (types, asked) ∈ unproved)
    {stage : ResolvedDescription} {hearer decision speaker : Resolved} {claimSlot witnessSlot : Ty}
    {claim witness : GroundTy} :
    ¬ LineProved table.assembly.deployments table types.scheme purpose 0 stage hearer decision
      speaker claimSlot witnessSlot claim witness := fun line =>
  have none : ∀ entry ∈ unproved,
      (entry.1.scheme.proverInputs (vocabulary 1 1) (lineDeployments 1 1)).isSome = false := by
    decide +kernel
  Bool.false_ne_true ((none _ member).symm.trans (congrArg Option.isSome line.convention))

end QuodLibraryTests.Transport.Generated
