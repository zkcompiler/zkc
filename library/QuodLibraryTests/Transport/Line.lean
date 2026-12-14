module

import QuodLibrary.Transport.Line
import QuodLibraryTests.Transport.Spec
import QuodLibraryTests.Transport.Programs
import Demonstrandum.Bridge.Coins
import Demonstrandum.Bridge.Assembly
import DemonstrandumTests.Support.Fixed
import Quod.Datum.Equality
import Demonstrandum.Semantics.Steps
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Signature
import Quod.Datum.Check.Code
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! The goal of soundness of a scheme whose verifier is the wrapper of the line, concluded from
the reads of the wrapper with every hypothesis discharged, and the statement of the goal at the
assembly of the table. The programs are written by hand, so the scheme's deployment gives the
wrapper over them whatever its stage, and the proof takes the steps of `goal_of_line` after the
generation: the record of the programs carried to the chunks, and the reads of the wrapper. Then
a scheme whose programs are generated, the silent protocol deployed over the line, whose goal
follows from `goal_of_line`.

The library is the transport unit alone, one slot of one byte (`wide`, of the test of the
meanings). A claim is a Boolean, and the claim `true` holds. The hearing program hears a guess, draws a Boolean
coin and hears a second Boolean only where the coin is true; the decision accepts where the
claim is `true` or the guess is the coin, and rejects otherwise. So a false claim is accepted
only by a guess of the coin: the error is one half at the one block.

The record of soundness is written over universal values, with the program's hearing in
closed form at any reader; the decision asks nothing at any transcript, ill-typed ones too;
the coins are drawn by the uniform sampler of every coin type from the library's sampling;
and the bias of a slot is the open statement of slots at the ratio one. The root of the line
is computed from what the wrapper links, with the canonical bytes of code in hand. The
conclusion rests on three open statements: the step of `coin` in the law of the line
package, the bias of a slot, and the draw of slots within a ratio.

The controls: the stated error at no query is one half, the chance with which a player with
no query wins against the interaction at the false claim; and the decision of the run, which
reads nothing of the claim, accepts the false claim at the guess `true` whatever the coin, so
no record of it with an error of one half leaves the false claim out, and then the claims of
the record are not the claims of the relation. -/

namespace QuodLibraryTests.Transport.Line

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodLibraryTests.Transport.Programs (heardType hearing decision claimDecision accept)
open DemonstrandumTests (fixedScheme fixedScheme_verifier silentStage)

/-! ## The library and the table of the line -/

abbrev L := QuodLibraryTests.Transport.Spec.wide.interpretation

/-- The coin types of the vocabulary. -/
abbrev Coins := CoinTypeOf (vocabulary 1 1)

/-- The vocabulary declares no primitive type, so no primitive coin type. -/
theorem plain (key : Key) : (vocabulary 1 1).coinType key = false := by
  simp [Vocabulary.coinType, Vocabulary.type?, vocabulary]

def sampling : Sampling L := ⟨fun key declared => absurd declared (by simp [plain])⟩

/-- The coins are drawn by the uniform sampler of every coin type. -/
instance coins (type : Coins) : SampleableType (CoinOf L type) := sampling.uniform type

/-- The class of the queries of the hash. -/
def queries : Key := key% "line.queries"

/-- The table of the line: the hash, one slot of one byte, is the one random function. -/
def table : OracleTable (vocabulary 1 1) ByteArray (Seed 1 1) :=
  lineTable QuodLibraryTests.Transport.Spec.wide sampling (key% "line") queries
    QuodLibraryTests.Transport.Spec.found

theorem installed : table.assembly.valid = true := by decide +kernel

/-- What the installation of the unit in the table gives. -/
theorem lineInstalled : LineTable table :=
  lineTable_installs table QuodLibraryTests.Transport.Spec.found rfl installed
    (List.mem_singleton_self _)

/-- The control of the installation: the table with its port named for an owner that is not the
unit is not valid, so it gives nothing. -/
def elsewhere : OracleTable (vocabulary 1 1) ByteArray (Seed 1 1) :=
  ⟨QuodLibraryTests.Transport.Spec.wide, sampling, key% "line", queries,
    [{ port 1 1 with owner := ⟨key% "elsewhere", 1⟩ }],
    linePort QuodLibraryTests.Transport.Spec.wide.interpretation
      QuodLibraryTests.Transport.Spec.found⟩

example : elsewhere.assembly.valid = false := by decide +kernel

/-! ## The scheme -/

/-- The relation: the claim, of a witness of the unit type. -/
def relation : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .tuple []], .bool, ⟨[], []⟩⟩
  body := .mk [] 1

/-- A prover of no bytes: soundness reads no prover. -/
def prove : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bytes, .bool, .tuple []], .bytes, ⟨[], []⟩⟩
  body := .mk [.compute .bytes (.bytes ByteArray.empty)] 0

def hearingR : Resolved := .mk hearing 0 [] [] [] []
def decisionR : Resolved := .mk claimDecision 0 [] [] [] []
def relationR : Resolved := .mk relation 0 [] [] [] []
def proveR : Resolved := .mk prove 0 [] [] [] []

/-- The purpose of the scheme, in the root of its line. -/
def purpose : List UInt8 := [1]

/-- The verifier: the wrapper of the line at one slot of one byte, profile zero. -/
def verify : Resolved :=
  lineEntry purpose 0 1 1 hearingR decisionR 0 [.bool, heardType, Core.unit] []

/-- Soundness, with the error of a guess of the coin at each line asked and at the proof. -/
def goal : Goal Resolved where
  property := Property.soundness
  construction := none
  reductions := []
  error := .mul (.add (.count queries) (.ratio (.literal 1) (.literal 1)))
    (.ratio (.literal 1) (.literal 2))

/-- The scheme: its deployment gives the wrapper over the programs written by hand. -/
def scheme : CheckedScheme := fixedScheme (vocabulary 1 1) .bool verify proveR relationR [] [goal]

example : relation.check = .ok () := by decide +kernel
example : prove.check = .ok () := by decide +kernel

theorem checked : verify.checked (vocabulary 1 1) = true := by decide +kernel

theorem admitted : scheme.admitted (vocabulary 1 1) = true := by decide +kernel

theorem generated : scheme.verifier (vocabulary 1 1) = some verify :=
  fixedScheme_verifier _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem inputs : scheme.inputs (vocabulary 1 1) = some ⟨.bool, .bytes, .tuple []⟩ := by
  decide +kernel

/-! ## The hearing program at any reader, in closed form -/

/-- The coin type of a Boolean. -/
def boolCoin : Coins := ⟨.bool, rfl⟩

/-- The hearing of the program after a guess, at the coin: where the coin is true a second
Boolean is heard, and a message that does not read is a rejection. -/
def afterCoin {Message : Type} (read : Reader L Message) (guess : El L.carrier .bool) :
    CoinOf L boolCoin → Hearing Message Coins (CoinOf L) (Val L.carrier)
  | true => .hear fun second =>
    match read .bool second with
    | none => .reject
    | some answer => .done (.tuple [.bool guess, .bool true, .inject 1 (.bool answer)])
  | false => .done (.tuple [.bool guess, .bool false, .inject 0 (.tuple [])])

/-- The hearing of the program at a reader: a guess is heard, a Boolean coin is drawn, and a
second Boolean is heard only where the coin is true; a message that does not read is a
rejection. -/
def heardBy {Message : Type} (read : Reader L Message) :
    Hearing Message Coins (CoinOf L) (Val L.carrier) :=
  .hear fun first =>
    match read .bool first with
    | none => .reject
    | some guess => .coin boolCoin (afterCoin read guess)

/-- The program heard at any reader is the closed form at that reader, whatever the claim. -/
theorem heard_closed {Message : Type} (read : Reader L Message) (stated : Bool) :
    hearingOfBy L read (meaning L hearingR [] [.bool stated]) = heardBy read := by
  refine congrArg Hearing.hear (funext fun first => ?_)
  split
  · rename_i guess found
    rw [show read .bool first = some guess from found]
    refine congrArg (Hearing.coin boolCoin) (funext fun coin => ?_)
    cases coin
    · rfl
    · refine congrArg Hearing.hear (funext fun second => ?_)
      split
      · rename_i answer found'
        rw [show read .bool second = some answer from found']
        rfl
      · rename_i found'
        rw [show read .bool second = none from found']
  · rename_i found
    rw [show read .bool first = none from found]

/-- The interaction over values, with any decision, hears the closed form at the universal
reader. -/
theorem value_hearing (chosen : Resolved) (stated : El L.carrier .bool) :
    (valueInteraction L hearingR chosen [] .bool).hearing stated = heardBy (decode L.carrier) :=
  heard_closed (decode L.carrier) stated

/-- The interaction over chunks hears the closed form at the reader of chunks. -/
theorem chunk_hearing (stated : El L.carrier .bool) :
    (chunkInteraction L 0 hearingR decisionR [] .bool).hearing stated =
      heardBy (chunkReader L 0) :=
  heard_closed (chunkReader L 0) stated

-- At the universal reader the program hears a guess, draws the coin true and hears the second
-- Boolean; a message that is no Boolean is a rejection.
example : (heardBy (decode L.carrier)).advance
      [.heard (.bool false), .coin boolCoin true, .heard (.bool true)] =
    some (.done (.tuple [.bool false, .bool true, .inject 1 (.bool true)])) := rfl
example : (heardBy (decode L.carrier)).advance [.heard (.nat 3)] = some .reject := rfl

/-! ## The decision asks nothing -/

/-- A process that performs no operation: it ends with a value or at an exit. -/
def Ends (process : Process L (Val L.carrier)) : Prop := ∃ outcome, process = orEnd outcome

theorem ends_orEnd (outcome : Except Ending (Val L.carrier)) : Ends (orEnd outcome) :=
  ⟨outcome, rfl⟩

theorem ends_exit (which : Ending) : Ends (exit which) := ⟨.error which, rfl⟩

theorem Ends.bind {process : Process L (Val L.carrier)}
    {rest : Val L.carrier → Process L (Val L.carrier)} (first : Ends process)
    (after : ∀ value, Ends (rest value)) : Ends (process >>= rest) := by
  obtain ⟨outcome, rfl⟩ := first
  cases outcome with
  | ok value => exact after value
  | error which => exact ⟨.error which, exit_bind which rest⟩

theorem ends_branch (form : BranchForm) (subject : Option (Val L.carrier)) (count : Nat)
    (values : List (Val L.carrier))
    {arm : Nat → List (Val L.carrier) → Process L (Val L.carrier)}
    (each : ∀ position values, Ends (arm position values)) :
    Ends (branchMeaning form subject count values arm) := by
  unfold branchMeaning
  split <;> first | exact each _ _ | exact ends_exit _

/-- Where each arm ends at every value, the arm at every position does. -/
theorem ends_arms (environment : Environment L) (indices : List Nat) :
    (arms : List Body) →
      (∀ arm ∈ arms, ∀ values, Ends (evalBody L environment [] arm indices values)) →
      ∀ position values, Ends (evalArm L environment [] arms position indices values)
  | [], _, position, values => by rw [evalArm_nil]; exact ends_exit _
  | arm :: _, each, 0, values => by rw [evalArm_zero]; exact each arm (.head _) values
  | _ :: rest, each, position + 1, values => by
    rw [evalArm_succ]
    exact ends_arms environment indices rest (fun arm inside => each arm (.tail _ inside))
      position values

theorem ends_nil (environment : Environment L) (result : Nat) (indices : List Nat)
    (values : List (Val L.carrier)) :
    Ends (evalStatements L environment [] [] result indices values) := by
  rw [evalStatements_nil]
  exact ends_orEnd _

theorem ends_accept (environment : Environment L) (indices : List Nat)
    (values : List (Val L.carrier)) : Ends (evalBody L environment [] accept indices values) := by
  rw [accept, evalBody_mk, evalStatements_cons, evalStatement_compute]
  exact Ends.bind (ends_orEnd _) fun _ => ends_nil _ _ _ _

theorem ends_reject (environment : Environment L) (indices : List Nat)
    (values : List (Val L.carrier)) :
    Ends (evalBody L environment [] (ending .reject Core.unit) indices values) := by
  rw [ending, evalBody_mk, evalStatements_cons, evalStatement_exit, exit_bind]
  exact ends_exit _

/-- The decision ends with a value or at an exit at every claim and every transcript, one
that the program does not give too: it performs no operation. -/
theorem decides (stated : Bool) (transcript : Val L.carrier) :
    Ends (meaning L decisionR [] [.bool stated, transcript]) := by
  change Ends (evalStatements L _ [] _ 0 [] [transcript, .bool stated])
  rw [evalStatements_cons]
  refine Ends.bind ?_ fun _ => ends_nil _ _ _ _
  rw [evalStatement_branch_boolean L _ _ _ _ _ _ _ stated rfl]
  cases stated
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalArm_zero, evalBody_mk, evalStatements_cons, evalStatement_compute]
    refine Ends.bind (ends_orEnd _) fun _ => ?_
    rw [evalStatements_cons, evalStatement_compute]
    refine Ends.bind (ends_orEnd _) fun _ => ?_
    rw [evalStatements_cons]
    refine Ends.bind ?_ fun _ => ends_nil _ _ _ _
    rw [evalStatement_branch]
    refine ends_branch _ _ _ _ (ends_arms _ _ _ fun arm inside values => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    all_goals
      rw [evalBody_mk, evalStatements_cons]
      refine Ends.bind ?_ fun _ => ends_nil _ _ _ _
      rw [evalStatement_branch]
      refine ends_branch _ _ _ _ (ends_arms _ _ _ fun arm inside values => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      all_goals first | exact ends_accept _ _ _ | exact ends_reject _ _ _
  · simp only [↓reduceIte]
    rw [evalArm_succ, evalArm_zero]
    exact ends_accept _ _ _

/-- At the false claim the decision rejects where the guess is not the coin. -/
theorem decision_rejects {guess coin : Bool} (last : Val L.carrier) (differs : guess ≠ coin) :
    meaning L decisionR [] [.bool false, .tuple [.bool guess, .bool coin, last]] =
      exit .reject := by
  refine eq_exit_of_exitAt ?_
  cases guess <;> cases coin
  all_goals first | exact absurd rfl differs | rfl

/-! ## The paths of the closed form -/

/-- A path that the closed form ends with a transcript along: a guess that reads, a coin, and
the transcript of the guess and the coin. -/
theorem heardBy_done {Message : Type} {read : Reader L Message}
    {path : Path Message Coins (CoinOf L)} {transcript : Val L.carrier}
    (found : (heardBy read).advance path = some (.done transcript)) :
    ∃ (first : Message) (guess : El L.carrier .bool) (coin : CoinOf L boolCoin)
      (rest : Path Message Coins (CoinOf L)) (last : Val L.carrier),
      path = .heard first :: .coin boolCoin coin :: rest ∧ read .bool first = some guess ∧
        transcript = .tuple [.bool guess, .bool coin, last] := by
  rcases path with _ | ⟨step, rest⟩
  · cases found
  rcases step with first | ⟨type, value⟩
  swap
  · cases found
  change (match read .bool first with
    | none => Hearing.reject
    | some guess => Hearing.coin boolCoin (afterCoin read guess)).advance rest = _ at found
  split at found
  · rcases rest with _ | ⟨step, rest⟩ <;> cases found
  rename_i guess reads
  rcases rest with _ | ⟨step, rest⟩
  · cases found
  rcases step with second | ⟨type, coin⟩
  · cases found
  change (if same : type = boolCoin then (afterCoin read guess (same ▸ coin)).advance rest
    else none) = _ at found
  split at found
  · rename_i same
    subst same
    cases coin
    · rcases rest with _ | ⟨step, rest⟩
      · cases found
        exact ⟨first, guess, false, [], _, rfl, reads, rfl⟩
      · cases found
    · rcases rest with _ | ⟨step, rest⟩
      · cases found
      rcases step with third | ⟨type, value⟩
      swap
      · cases found
      change (match read .bool third with
        | none => Hearing.reject
        | some answer => Hearing.done (Val.tuple [Val.bool guess, Val.bool true,
            Val.inject 1 (Val.bool answer)])).advance rest = _ at found
      split at found
      · rcases rest with _ | ⟨step, rest⟩ <;> cases found
      · rcases rest with _ | ⟨step, rest⟩
        · cases found
          exact ⟨first, guess, true, [.heard third], _, rfl, reads, rfl⟩
        · cases found
  · cases found

/-- A path along which the closed form stands at a coin: one guess that reads. -/
theorem heardBy_atCoin {Message : Type} {read : Reader L Message}
    {path : Path Message Coins (CoinOf L)}
    {hearing : Hearing Message Coins (CoinOf L) (Val L.carrier)}
    (found : (heardBy read).advance path = some hearing) (coin : hearing.atCoin = true) :
    ∃ (first : Message) (guess : El L.carrier .bool), path = [.heard first] ∧
      read .bool first = some guess ∧ hearing = .coin boolCoin (afterCoin read guess) := by
  rcases path with _ | ⟨step, rest⟩
  · cases found
    cases coin
  rcases step with first | ⟨type, value⟩
  swap
  · cases found
  change (match read .bool first with
    | none => Hearing.reject
    | some guess => Hearing.coin boolCoin (afterCoin read guess)).advance rest = _ at found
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
  change (if same : type = boolCoin then (afterCoin read guess (same ▸ value)).advance rest
    else none) = _ at found
  split at found
  · rename_i same
    subst same
    cases value
    · rcases rest with _ | ⟨step, rest⟩
      · cases found
        cases coin
      · cases found
    · rcases rest with _ | ⟨step, rest⟩
      · cases found
        cases coin
      rcases step with third | ⟨type, value⟩
      swap
      · cases found
      change (match read .bool third with
        | none => Hearing.reject
        | some answer => Hearing.done (Val.tuple [Val.bool guess, Val.bool true,
            Val.inject 1 (Val.bool answer)])).advance rest = _ at found
      split at found
      · rcases rest with _ | ⟨step, rest⟩
        · cases found
          cases coin
        · cases found
      · rcases rest with _ | ⟨step, rest⟩
        · cases found
          cases coin
        · cases found
  · cases found

/-- No branch of the closed form has more than one block. -/
theorem heardBy_blocks {Message : Type} (read : Reader L Message) :
    (heardBy read).blocksAtMost 1 := by
  intro first
  change (match read .bool first with
    | none => .reject
    | some guess => .coin boolCoin (afterCoin read guess) :
      Hearing Message Coins (CoinOf L) (Val L.carrier)).blocksAtMost 1
  split
  · trivial
  · intro coin
    cases coin
    · trivial
    · intro second
      change (match read .bool second with
        | none => .reject
        | some answer => .done _ :
          Hearing Message Coins (CoinOf L) (Val L.carrier)).blocksAtMost 0
      split <;> trivial

/-- The block at the coin: one uniform Boolean coin. -/
theorem block_afterCoin {Message : Type} (read : Reader L Message) (guess : El L.carrier .bool) :
    Hearing.block (.coin boolCoin (afterCoin read guess)) =
      (fun coin => ([.coin boolCoin coin], afterCoin read guess coin)) <$>
        ($ᵗ (CoinOf L boolCoin)) := by
  simp only [Hearing.block, map_eq_bind_pure_comp]
  refine bind_congr fun coin => ?_
  cases coin <;> rfl

/-! ## The record of soundness over universal values -/

/-- A universal value that reads as a Boolean is that Boolean. -/
theorem decode_bool {value : Val L.carrier} {bit : Bool}
    (read : decode L.carrier .bool value = some bit) : value = .bool bit := by
  cases value
  all_goals first | exact congrArg Val.bool (Option.some.inj read) | cases read

/-- The predicate of the record: the claim holds, or the path starts with a guess of the
coin. -/
def guessed (stated : El L.carrier .bool) (path : Path (Val L.carrier) Coins (CoinOf L))
    (_ : Unit) : Prop :=
  stated = true ∨ ∃ (guess : Bool) (rest : Path (Val L.carrier) Coins (CoinOf L)),
    path = .heard (.bool guess) :: .coin boolCoin guess :: rest

/-- The record of soundness of the program over universal values with a decision that rejects
the false claim where the guess is not the coin: a false claim is accepted only where the guess
is the coin, which a uniform coin is with one half. -/
noncomputable def soundFor (chosen : Resolved)
    (rejects : ∀ {guess coin : Bool} (last : Val L.carrier), guess ≠ coin →
      meaning L chosen [] [.bool false, .tuple [.bool guess, .bool coin, last]] = exit .reject) :
    RoundByRound (valueInteraction L hearingR chosen [] .bool)
      (fun stated (_ : Unit) => stated = true) (fun _ (_ : Unit) => True)
      (Backward.unit (Val L.carrier) Coins (CoinOf L) (El L.carrier .bool))
      (fun _ _ => (1 : ENNReal) / 2) where
  holds := guessed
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
      rw [value_hearing] at found
      obtain ⟨first, guess, coin, rest, last, rfl, reads, rfl⟩ := heardBy_done found
      rw [decode_bool reads]
      refine ⟨guess, rest, ?_⟩
      by_cases same : guess = coin
      · rw [same]
      · subst refused
        exact absurd (rejects last same) accepted⟩
  bound := fun stated path hearing found atCoin => by
    rw [value_hearing] at found
    obtain ⟨first, guess, rfl, reads, rfl⟩ := heardBy_atCoin found atCoin
    rw [decode_bool reads, block_afterCoin, prEvent_map]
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

/-- The record of soundness of the scheme's two programs. -/
noncomputable def sound :
    RoundByRound (valueInteraction L hearingR decisionR [] .bool)
      (fun stated (_ : Unit) => stated = true) (fun _ (_ : Unit) => True)
      (Backward.unit (Val L.carrier) Coins (CoinOf L) (El L.carrier .bool))
      (fun _ _ => (1 : ENNReal) / 2) :=
  soundFor decisionR decision_rejects

/-! ## The goal -/

/-- The relation's meaning is the claim. -/
theorem relation_meaning (stated : El L.carrier .bool) (witness : Val L.carrier) :
    meaning L relationR [] [.bool stated, witness] = pure (.bool stated) := rfl

/-- The claim holds exactly where the relation holds of it and the unit. -/
theorem related (stated : El L.carrier .bool) :
    stated = true ↔ ∃ witnessed : El L.carrier (.tuple []),
      relates L relationR [] [encode L.carrier .bool stated,
        encode L.carrier (.tuple []) witnessed] := by
  refine ⟨fun held => ⟨(), ?_⟩, fun ⟨_, held⟩ => ?_⟩
  · show meaning L relationR [] [.bool stated, _] = pure (.bool true)
    rw [relation_meaning, held]
  · have same : meaning L relationR [] [.bool stated, _] = pure (.bool true) := held
    rw [relation_meaning, OracleComp.pure_inj] at same
    exact Val.bool.inj same

/-- The error of the goal at every budget is at least what the record gives: the queries of
the hash and the one proof, each at one half. -/
theorem stated (budget : Budget) :
    ∃ bound, errorAt scheme.naturals budget [] goal.error = some bound ∧
      ((budget table.charge + 1 : Nat) : ENNReal) * (1 ^ 1 * (1 / 2)) ≤ bound :=
  ⟨((budget queries : ENNReal) + (1 : ENNReal) / 1) * ((1 : ENNReal) / 2),
    by simp [scheme, fixedScheme, goal, errorAt, ratioTerms, NatExpr.eval?, queries], by
      show ((budget queries + 1 : Nat) : ENNReal) * _ ≤ _
      simp⟩

/-- The bias of a slot of one byte is within the ratio one: the open statement of the bias of
a slot, at a vocabulary with no primitive coin type. -/
theorem each : SlotWithin (Fin 1 → Fin 256) (slotCoin L 1) 1 := slotCoin_within L 1 plain

/-- The hearing program ends with a verdict on every path: it hears, draws and hears, and
computes nothing that can stop. -/
theorem total (stated : El L.carrier .bool) :
    EndsByVerdict (meaning L hearingR [] [encode L.carrier .bool stated]) := by
  intro first
  refine Bool.forall_bool.mpr ⟨trivial, ?_⟩
  intro second
  trivial

/-- The hearing program asks only `receive` and `coin`, as its checked interface says. -/
theorem only (stated : El L.carrier .bool) :
    Effects.Only [Core.coin.key, Core.receive.key]
      (meaning L hearingR [] [encode L.carrier .bool stated]) :=
  Effects.of_checked L false hearingR (by decide +kernel) [] _

/-- The hearing over values has one block. -/
theorem atMost (stated : El L.carrier .bool) :
    ((valueInteraction L hearingR decisionR [] .bool).hearing stated).blocksAtMost 1 := by
  rw [value_hearing]
  exact heardBy_blocks _

/-- A Boolean claim is written injectively: one byte, zero or one. -/
theorem written : Function.Injective (writeValue L.formats 0 .bool) := by
  intro first second same
  cases first <;> cases second <;> first | rfl | simp [writeValue] at same

/-- The goal of soundness of the scheme whose verifier is the wrapper of the line. -/
theorem goalHolds : GoalStatement table.model scheme ⟨0, Nat.zero_lt_one⟩ := by
  classical
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := coins
  have reads := fun stated => hearingOfBy_reads L (chunkReader L 0)
    (meaning L hearingR [] [encode L.carrier .bool stated])
  have record := RoundByRound.ofReads (first := valueInteraction L hearingR decisionR [] .bool)
    (second := chunkInteraction L 0 hearingR decisionR [] .bool) reads
    (fun _ _ _ accepted => accepted) sound
  refine table.goal_of_reads (Drawing.slots (Fin 1 → Fin 256) 1 (slotCoin L 1) 1 le_rfl each)
    installed scheme ⟨0, Nat.zero_lt_one⟩ rfl rfl rfl generated rfl inputs
    ((chunkInteraction L 0 hearingR decisionR [] .bool).comap Prod.snd)
    (fun tagged => tagged.2 = true) (record.comap Prod.snd)
    1 (fun tagged => (reads tagged.2).blocksAtMost (atMost tagged.2))
    (1 / 2) (fun tagged path => readingError_le reads (fun _ _ => le_rfl) tagged.2 path)
    (taggedLine L (lineRoot purpose 0 1 1 hearingR decisionR 0
      [.bool, heardType, Core.unit] []) 0 [] .bool)
    (taggedLine_injective L _ 0 [] .bool written)
    (taggedRead L .bool) (fun given => related given.2.1) ?_ stated
  intro given cache
  exact lineEntry_reads table lineInstalled (1 ^ 1)
    (Drawing.slots (Fin 1 → Fin 256) 1 (slotCoin L 1) 1 le_rfl each).within
    purpose 0 hearingR decisionR [] .bool heardType Core.unit .bool rfl only total decides
    given cache

/-- The goal of soundness at the assembly of the table: the statement over the registry of its
one model, which covers the goal, of a scheme with one relation. -/
theorem goalStated : table.assembly.statement table.assembly.names scheme ⟨0, Nat.zero_lt_one⟩ :=
  (Assembly.statement_iff (show table.assembly.names.units.Nodup from List.nodup_singleton _)).mpr
    ⟨rfl, installed, admitted, by decide +kernel, goalHolds⟩

/-! ## A scheme generated over the line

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

theorem lined_admitted : lined.admitted (vocabulary 1 1) = true := by decide +kernel
theorem lined_heard : lined.hearer (vocabulary 1 1) = some silentHearerR := by decide +kernel
theorem lined_decided : lined.decision (vocabulary 1 1) = some silentDecisionR := by decide +kernel
theorem lined_inputs : lined.inputs (vocabulary 1 1) = some ⟨.bool, .bytes, .tuple []⟩ := by
  decide +kernel

theorem silent_hears (stated : El L.carrier .bool) :
    meaning L silentHearerR [] [encode L.carrier .bool stated] = pure (.tuple []) := rfl

theorem silent_decides (stated : El L.carrier .bool) (transcript : Val L.carrier) :
    meaning L silentDecisionR [] [encode L.carrier .bool stated, transcript] =
      pure (.tuple []) := by
  rfl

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

theorem lined_holds : GoalStatement table.model lined ⟨0, Nat.zero_lt_one⟩ := by
  let : ∀ type, SampleableType (CoinOf table.model.interpretation type) := coins
  exact goal_of_line table QuodLibraryTests.Transport.Spec.found rfl installed
    (List.mem_singleton_self _) 1 le_rfl each lined ⟨0, Nat.zero_lt_one⟩ rfl rfl rfl
    purpose 0 rfl rfl rfl rfl lined_heard lined_decided lined_inputs rfl written
    silent_only silent_total
    (fun stated transcript => ⟨.ok (.tuple []), (silent_decides stated transcript).trans rfl⟩)
    (fun _ => True) silentRecord 0 silent_atMost 0 (fun _ _ => le_rfl) silent_related
    (fun _ => ⟨0, by simp [lined, silentGoal, errorAt, ratioTerms, NatExpr.eval?], by simp⟩)

-- The verifier is the line's wrapper over the generated programs, by construction.
example : lined.verifier (vocabulary 1 1) = some (lineEntry purpose 0 1 1 silentHearerR
    silentDecisionR 0 [.bool, .tuple [], .tuple []] []) := by
  unfold CheckedScheme.verifier
  rw [lined_heard, lined_decided]
  rfl

-- The control: with a setup stage before the claim's, the line gives no verifier, since the
-- wrapper has no frame for the setup's output.
example :
    { lined with stages := [silentStage (vocabulary 1 1) 0 (.tuple []), silentClaim] }.verifier
      (vocabulary 1 1) = none := by decide +kernel

/-! ## Controls

The bound is not slack: the stated error at no query is one half, and a player with no query
wins with one half against the interaction at the false claim. -/

example : errorAt scheme.naturals (fun _ => 0) [] goal.error = some (1 / 2) := by
  simp [scheme, fixedScheme, goal, errorAt, ratioTerms, NatExpr.eval?]

/-- What a player with no query sends at each coin, and the transcript: the guess `true`, and a
second `true` where the coin asks for one. -/
def played : CoinOf L boolCoin → Path (Val L.carrier) Coins (CoinOf L) × Val L.carrier
  | true => ([.heard (.bool true), .coin boolCoin true, .heard (.bool true)],
      .tuple [.bool true, .bool true, .inject 1 (.bool true)])
  | false => ([.heard (.bool true), .coin boolCoin false],
      .tuple [.bool true, .bool false, .inject 0 (.tuple [])])

/-- The interaction at the false claim ends with that transcript along the player's path. -/
theorem played_heard (coin : CoinOf L boolCoin) :
    ((valueInteraction L hearingR decisionR [] .bool).hearing false).advance (played coin).1 =
      some (.done (played coin).2) :=
  (congrArg (Hearing.advance · _) (value_hearing decisionR false)).trans (by cases coin <;> rfl)

/-- The player wins exactly at the coin true, so with one half. -/
theorem attained :
    Pr{let coin ← $ᵗ (CoinOf L boolCoin)}[
      (valueInteraction L hearingR decisionR [] .bool).accepts false (played coin).2 ()] =
      1 / 2 := by
  rw [prEvent_congr_of_support _ _ (fun coin : CoinOf L boolCoin => coin = true)
    fun coin _ => ?_]
  · exact (SampleableType.prEvent_uniformSample_eq_singleton_natCard (α := CoinOf L boolCoin)
      true).trans (by show ((Nat.card Bool : Nat) : ENNReal)⁻¹ = 1 / 2; simp)
  · cases coin
    · refine ⟨fun accepted => ?_, fun same => by cases same⟩
      exact absurd (decision_rejects (guess := true) (coin := false) _ Bool.true_eq_false.mp)
        accepted
    · refine ⟨fun _ => rfl, fun _ => ?_⟩
      exact fun equal => by cases equal

/-! A decision that does not read the claim. The decision of the run accepts where the guess
is true, whatever the claim and the coin: the false claim is accepted with certainty, so a
record whose valid claims leave out the false claim has an error of one at the block, and a
record with an error of one half makes the false claim valid, which the relation does not.
The decision that accepts where the guess is the coin, and reads nothing of the claim either,
is no such control: it rejects the false claim where the scheme's decision does, so it has
the record of the scheme, and its goal holds. -/

def blindR : Resolved := .mk decision 0 [] [] [] []

/-- The decision of the run accepts the false claim at the guess true, whatever follows. -/
theorem blind_accepts (coin : Bool) (last : Val L.carrier) :
    meaning L blindR [] [.bool false, .tuple [.bool true, .bool coin, last]] = pure (.tuple []) :=
  rfl

/-- With the decision of the run, a record whose valid claims leave out the false claim has an
error of at least one at the block after the guess true. -/
theorem blind_error (valid : El L.carrier .bool → Prop)
    {error : El L.carrier .bool → Path (Val L.carrier) Coins (CoinOf L) → ENNReal}
    (record : RoundByRound (valueInteraction L hearingR blindR [] .bool)
      (fun stated (_ : Unit) => valid stated) (fun _ (_ : Unit) => True)
      (Backward.unit (Val L.carrier) Coins (CoinOf L) (El L.carrier .bool)) error)
    (refused : ¬ valid false) : 1 ≤ error false [.heard (.bool true)] := by
  have found : ((valueInteraction L hearingR blindR [] .bool).hearing false).advance
      [.heard (.bool true)] = some (.coin boolCoin (afterCoin (decode L.carrier) true)) :=
    (congrArg (Hearing.advance · [.heard (.bool true)]) (value_hearing blindR false)).trans rfl
  have bound := record.bound false [.heard (.bool true)] _ found rfl
  erw [block_afterCoin] at bound
  rw [prEvent_map] at bound
  refine le_of_eq_of_le ?_ bound
  refine ((SampleableType.prEvent_uniformSample_eq_one_iff _).mpr fun coin => ?_).symm
  -- After the guess true, the record does not hold: it would go back to the empty path.
  have before : ¬ record.holds false [.heard (.bool true)] () := fun held => by
    obtain ⟨_, _, empty⟩ := record.heard false [] (.bool true) () held
    obtain ⟨_, _, valid⟩ := record.start false () empty
    exact refused valid
  -- After the coin, it holds: the transcript of either coin is accepted.
  have after : record.holds false [.heard (.bool true), .coin boolCoin coin] () := by
    cases coin
    · obtain ⟨_, _, held⟩ := record.finish false
        [.heard (.bool true), .coin boolCoin false]
        (.tuple [.bool true, .bool false, .inject 0 (.tuple [])]) () ()
        ((congrArg (Hearing.advance · _) (value_hearing blindR false)).trans rfl)
        (show meaning L blindR [] [.bool false, .tuple [.bool true, .bool false, _]] ≠ _ by
          rw [blind_accepts]
          exact fun equal => by cases equal) trivial
      exact held
    · obtain ⟨_, _, held⟩ := record.finish false
        [.heard (.bool true), .coin boolCoin true, .heard (.bool true)]
        (.tuple [.bool true, .bool true, .inject 1 (.bool true)]) () ()
        ((congrArg (Hearing.advance · _) (value_hearing blindR false)).trans rfl)
        (show meaning L blindR [] [.bool false, .tuple [.bool true, .bool true, _]] ≠ _ by
          rw [blind_accepts]
          exact fun equal => by cases equal) trivial
      obtain ⟨_, _, held⟩ := record.heard false [.heard (.bool true), .coin boolCoin true]
        (.bool true) () held
      exact held
  exact ⟨(), after, fun ⟨_, _, held⟩ => before held⟩

-- So the decision of the run has no record of soundness with the claim `true` valid and an
-- error of one half: the hypothesis `sound` fails for it.
example : RoundByRound (valueInteraction L hearingR blindR [] .bool)
      (fun stated (_ : Unit) => stated = true) (fun _ (_ : Unit) => True)
      (Backward.unit (Val L.carrier) Coins (CoinOf L) (El L.carrier .bool))
      (fun _ _ => (1 : ENNReal) / 2) → False := fun record => by
  have := blind_error _ record Bool.false_ne_true
  norm_num at this

/-- And a record of it with an error of one half makes the false claim valid, so the claims of
the record are not those of the relation: the hypothesis `related` fails. -/
theorem blind_not_related (valid : El L.carrier .bool → Prop)
    (record : RoundByRound (valueInteraction L hearingR blindR [] .bool)
      (fun stated (_ : Unit) => valid stated) (fun _ (_ : Unit) => True)
      (Backward.unit (Val L.carrier) Coins (CoinOf L) (El L.carrier .bool))
      (fun _ _ => (1 : ENNReal) / 2)) :
    ¬ ∀ stated, valid stated ↔ ∃ witnessed : El L.carrier (.tuple []),
      relates L relationR [] [encode L.carrier .bool stated,
        encode L.carrier (.tuple []) witnessed] := fun same => by
  have refused : ¬ valid false := fun held =>
    Bool.false_ne_true ((related false).mpr ((same false).mp held))
  have := blind_error valid record refused
  norm_num at this

/-- Accepts where the guess is the coin, and reads nothing of the claim. -/
def coinDecision : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, heardType], Core.unit, ⟨[], []⟩⟩
  body := .mk [
    .compute .bool (.project 0 0),
    .compute .bool (.project 1 1),
    .branch Core.unit .boolean 1 [
      .mk [.branch Core.unit .boolean 0 [accept, ending .reject Core.unit]] 0,
      .mk [.branch Core.unit .boolean 0 [ending .reject Core.unit, accept]] 0]] 0

def coinDecisionR : Resolved := .mk coinDecision 0 [] [] [] []

example : coinDecision.check = .ok () := by decide +kernel

theorem coin_rejects {guess coin : Bool} (last : Val L.carrier) (differs : guess ≠ coin) :
    meaning L coinDecisionR [] [.bool false, .tuple [.bool guess, .bool coin, last]] =
      exit .reject := by
  refine eq_exit_of_exitAt ?_
  cases guess <;> cases coin
  all_goals first | exact absurd rfl differs | rfl

-- It rejects the true claim too where the guess is not the coin, so it reads nothing of the
-- claim; and it has the record of soundness of the scheme, with the claim `true` valid.
example : meaning L coinDecisionR [] [.bool true, .tuple [.bool true, .bool false, .nat 0]] =
    exit .reject :=
  eq_exit_of_exitAt rfl
noncomputable example : RoundByRound (valueInteraction L hearingR coinDecisionR [] .bool)
      (fun stated (_ : Unit) => stated = true) (fun _ (_ : Unit) => True)
      (Backward.unit (Val L.carrier) Coins (CoinOf L) (El L.carrier .bool))
      (fun _ _ => (1 : ENNReal) / 2) :=
  soundFor coinDecisionR coin_rejects

/-! ## The world's answer to a cell

The world's answer to a cell (`lineTable_answers`) at the table of the tests, and its control
with no use of it: the cell of a root and an input with no chunk heard, asked of the world
whose cache holds a seed there, is answered with that seed, a literal; asked again from the
state that the first ask left, it is answered alike, with no draw. A cache that holds another
seed at the cell gives the other seed. -/

/-- The cell of the root `[7]`, the input `[1]` and no chunk heard. -/
def askedCell : List UInt8 := addressCell [7] [1] []

/-- A seed of one slot of one byte. -/
def seedOf (byte : Fin 256) : Seed 1 1 := fun _ _ => byte

/-- A cache that holds the seed of one byte at the cell. -/
def held (byte : Fin 256) : (ByteArray →ₒ Seed 1 1).QueryCache :=
  (∅ : (ByteArray →ₒ Seed 1 1).QueryCache).cacheQuery ⟨askedCell.toArray⟩ (seedOf byte)

/-- The cell asked of the world of the table. -/
def askCell : StateT table.model.world.State ProbComp (Except Ending (Seed 1 1)) :=
  Execution.run table.model.services (lineCell table.model.interpretation
    (hash_admitted QuodLibraryTests.Transport.Spec.found) [7] [1] [])

/-- The byte of the one slot of a seed that a world answers. -/
def byteOf : Except Ending (Seed 1 1) → Option Nat
  | .ok seed => some (seed 0 0).val
  | .error _ => none

/-- Two asks of the cell from the state of a cache, the second from the state that the first
left: the bytes of the two answers. -/
def askedTwice (cache : (ByteArray →ₒ Seed 1 1).QueryCache) : ProbComp (Option Nat × Option Nat) :=
  do
    let (first, left) ← askCell.run (table.state cache)
    let (second, _) ← askCell.run left
    return (byteOf first, byteOf second)

/-- The value of a computation that draws nothing; none where it draws. -/
def settled {α : Type} : ProbComp α → Option α
  | .pure value => some value
  | .liftBind _ _ => none

example : askedCell = [1, 7, 1, 1] := by decide
example : settled (askedTwice (held 5)) = some (some 5, some 5) := by decide +kernel
example : settled (askedTwice (held 9)) = some (some 9, some 9) := by decide +kernel

/-- The theorem at the table of the tests, the cell and the cache of the control: the world
answers as the random function at the cell's bytes from the cache. -/
example : askCell.run (table.state (held 5)) =
    (fun answer => (Except.ok answer.1, table.state answer.2)) <$>
      ((ByteArray →ₒ Seed 1 1).randomOracle ⟨askedCell.toArray⟩).run (held 5) :=
  lineTable_answers table QuodLibraryTests.Transport.Spec.found rfl installed
    (hash_admitted QuodLibraryTests.Transport.Spec.found) [7] [1] [] (held 5)

end QuodLibraryTests.Transport.Line
