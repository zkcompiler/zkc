module

public import QuodSchemes.RepeatedRound.Protocol
public import QuodLibrary.Transport.Line
public import Demonstrandum.Semantics.Checked.Law
public import Demonstrandum.Semantics.Checked.Reads
public import Demonstrandum.Bridge.Restrict

/-!
# A round repeated: soundness over the line

The scheme is the loop of rounds deployed over the line, at the one natural that counts its
rounds. Its hearer and its decision are the programs that projection gives of the loop; its
relation is that the claim is true.

Its goal of soundness follows from `QuodLibrary.Transport.goal_of_line` at every table of the
line and every count of rounds, with the record of the loop computed from the record of one
round (`QuodSchemes.RepeatedRound.Protocol.loopSound`). The record carries to the interaction
of the two programs because the hearer is the fold of the loop's hearer (`hearing_code`), and
the decision accepts no more than the fold of the loop's decision: it performs nothing, so it
ends at once, never with a fault (the law of checked code, at the transcript that the hearer
reaches, which reads at the hearer's result) and never with a stop
(`Demonstrandum.meaning_neverStops`); where it does not reject it gives the fold's
output (`decision_code`), which is given only where each round's decision passes and the last
claim is true.

The error is one half at every position: a round hears before it draws, so no block holds the
coins of two rounds; with as many blocks as rounds and the queries of the hash, the goal's error
is the queries and the rounds, each at one half.
-/

namespace QuodSchemes.RepeatedRound.Soundness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound.Protocol

@[expose] public section

/-! ## The programs that projection gives -/

/-- The program that hears the loop, as projection gives it. -/
def hearerCode : Resolved :=
  (repeatedLinked.program? vocabulary (.hear true)).get (by decide +kernel)

/-- The decision of the loop, as projection gives it. -/
def decisionCode : Resolved :=
  (repeatedLinked.program? vocabulary .decide).get (by decide +kernel)

/-- Projection gives the hearer of the loop. -/
theorem hearerCode_projected :
    repeatedLinked.program? vocabulary (.hear true) = some hearerCode :=
  (Option.some_get _).symm

/-- Projection gives the decision of the loop. -/
theorem decisionCode_projected : repeatedLinked.program? vocabulary .decide = some decisionCode :=
  (Option.some_get _).symm

/- What projection gives is read through the two equations above and decided by the kernel;
the elaborator does not compute it. -/
attribute [local irreducible] hearerCode decisionCode

theorem hearerCode_linked : hearerCode.linked vocabulary = true := by decide +kernel

theorem decisionCode_linked : decisionCode.linked vocabulary = true := by decide +kernel

/-- The hearer of the scheme: the projected hearer, with what it links that it does not reach
taken away. -/
def hearer : Resolved := hearerCode.restrict

/-- The decision of the scheme, restricted alike. -/
def decision : Resolved := decisionCode.restrict

theorem hearer_checked : hearer.checked vocabulary false = true := by decide +kernel

theorem decision_checked : decision.checked vocabulary false = true := by decide +kernel

theorem hearer_stopFree : hearer.stopFree = true := by decide +kernel

theorem decision_stopFree : decision.stopFree = true := by decide +kernel

/-- The hearer hears and draws, and performs nothing else. -/
theorem hearer_keys :
    hearer.signature.interface.keys ⊆ [Core.coin.key, Core.receive.key] := by
  decide +kernel

/-- The decision performs nothing: the vocabulary has no kind of oracle message to ask. -/
theorem decision_keys : decision.signature.interface.keys = [] := by decide +kernel

/-- The hearer takes the claim at the one natural. -/
theorem hearer_shape : hearer.signature.naturals = 1 ∧ hearer.signature.parameters = [.bool] := by
  decide +kernel

/-- The decision takes the claim and what the hearer gives, at the one natural. -/
theorem decision_shape : decision.signature.naturals = 1 ∧
    decision.signature.parameters = [.bool, hearer.signature.result] := by
  decide +kernel

/-! ## The scheme -/

/-- The relation: the claim, of a witness of the unit type, at the count of rounds. -/
def relation : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.bool, .tuple []], .bool, ⟨[], []⟩⟩
  body := .mk [] 1

/-- The relation in hand. -/
def relationR : Resolved := .mk relation 0 [] [] [] []

/-- The purpose of the scheme, in the root of its line. -/
def purpose : List UInt8 := [2]

/-- The class of the queries of the hash. -/
def queries : Key := key% "line.queries"

/-- Soundness, with the error of a guess of a coin at each line asked and at each round. -/
def goal : Goal Resolved where
  property := Property.soundness
  construction := none
  reductions := []
  error := .mul (.add (.count queries) (.ratio (.parameter 0) (.literal 1)))
    (.ratio (.literal 1) (.literal 2))

/-- **The scheme**: the loop of rounds deployed over the line, at a count of rounds. -/
def scheme (count : Nat) : CheckedScheme :=
  ⟨[repeatedLinked], relationR, lineDeployment purpose 0 1 1, [count], [goal]⟩

theorem relation_checked : relation.check = .ok () := by decide +kernel

/-- The scheme's hearer is the projected hearer, restricted, at every count. -/
theorem heard (count : Nat) : (scheme count).hearer vocabulary = some hearer := by
  simp only [CheckedScheme.hearer, CheckedScheme.claimStage, scheme, List.getLast?_singleton,
    Option.bind_some, ResolvedDescription.roleProgram?, hearerCode_projected, Option.map_some,
    hearer]

/-- The scheme's decision is the projected decision, restricted, at every count. -/
theorem decided (count : Nat) : (scheme count).decision vocabulary = some decision := by
  simp only [CheckedScheme.decision, CheckedScheme.claimStage, scheme, List.getLast?_singleton,
    Option.bind_some, ResolvedDescription.roleProgram?, decisionCode_projected, Option.map_some,
    decision]

/-- The games of the scheme take a Boolean claim, bytes of a proof and the unit witness. -/
theorem inputs (count : Nat) :
    (scheme count).inputs vocabulary = some ⟨.bool, .bytes, .tuple []⟩ := by
  have generated : (scheme count).verifier vocabulary = some (lineEntry purpose 0 1 1 hearer
      decision 1 [repeated.signature.claim, repeated.signature.transcript,
        repeated.signature.output] []) := by
    unfold CheckedScheme.verifier
    rw [heard, decided]
    rfl
  unfold CheckedScheme.inputs
  rw [generated]
  rfl

/-! ## The record over the two programs -/

variable {I : Interpretation vocabulary}

/-- That a claim is valid: it is true, of the unit witness. -/
def valid (stated : El I.carrier .bool) : Prop :=
  ∃ witness, holdsTrue (encode I.carrier .bool stated) witness

/-- A claim reads at the hearer's parameters. -/
theorem hearer_reads (count : Nat) (stated : El I.carrier .bool) :
    ReadsAll I (groundAll [count] [] [] hearer.signature.parameters)
      [encode I.carrier .bool stated] := by
  rw [hearer_shape.2]
  exact (readsAll_cons I).mpr ⟨reads_encode I _ _, rfl⟩

/-- The hearer of the scheme, read over universal values, is the hearing of the loop. -/
theorem hearing_same (count : Nat) (stated : El I.carrier .bool) :
    (valueInteraction I hearer decision [count] .bool).hearing stated =
      ((loopInteraction noAnswers count).comap (encode I.carrier .bool)).hearing stated := by
  unfold valueInteraction hearingOf hearer
  dsimp only
  rw [meaning_restrict_of_linked hearerCode hearerCode_linked]
  exact (hearing_code (decode I.carrier) repeatedExport.supported hearerCode_projected
    (sizes := [count]) rfl stated).trans (repeated_hearing noAnswers count _)

/-- A transcript that the hearing of the loop reaches is the one that the loop binds of some
rounds. -/
theorem reached_bound {count : Nat} {claim : Val I.carrier}
    {path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)} {transcript : Val I.carrier}
    (reached : ((loopInteraction noAnswers count).hearing claim).advance path =
      some (.done transcript)) :
    ∃ heard, transcript = bound count heard := by
  change ((rounds noAnswers count).hearing claim |>.map (bound count)).advance path = _ at reached
  rw [Hearing.advance_map, Option.map_eq_some_iff] at reached
  obtain ⟨ended, -, changed⟩ := reached
  cases ended with
  | done heard => exact ⟨heard, (Hearing.done.inj changed).symm⟩
  | reject => cases changed
  | hear _ => cases changed
  | coin _ _ => cases changed

/-- **The decision accepts no more than the loop**, at a transcript that the hearing reaches. -/
theorem accepts_fewer (count : Nat) (stated : El I.carrier .bool)
    (path : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) (transcript : Val I.carrier)
    (result : Unit)
    (reached : (((loopInteraction noAnswers count).comap (encode I.carrier .bool)).hearing
      stated).advance path = some (.done transcript))
    (accepted : (valueInteraction I hearer decision [count] .bool).accepts stated transcript
      result) :
    ((loopInteraction noAnswers count).comap (encode I.carrier .bool)).accepts stated transcript
      result := by
  have readsTranscript : Reads I (hearer.signature.result.eval [count] [] []) transcript := by
    rw [← hearing_same] at reached
    exact Safe.done_of_advance (decode I.carrier)
      (meaning_safe I false hearer hearer_checked [count] _ hearer_shape.1.symm
        (hearer_reads count stated)) reached
  have readsBoth : ReadsAll I (groundAll [count] [] [] decision.signature.parameters)
      [encode I.carrier .bool stated, transcript] := by
    rw [decision_shape.2]
    exact (readsAll_cons I).mpr ⟨reads_encode I _ _, (readsAll_cons I).mpr ⟨readsTranscript, rfl⟩⟩
  have only : Effects.Only []
      (meaning I decision [count] [encode I.carrier .bool stated, transcript]) := by
    have bound := Effects.of_checked I false decision decision_checked [count]
      [encode I.carrier .bool stated, transcript]
    rwa [decision_keys] at bound
  obtain ⟨output, gives, -⟩ := answeredBy_of_not_reject noAnswers only
    (meaning_safe I false decision decision_checked [count] _ decision_shape.1.symm readsBoth)
    (meaning_neverStops I false decision decision_checked decision_stopFree [count] _
      decision_shape.1.symm readsBoth) accepted
  have folded : answeredBy I noAnswers
      (linkedDecision I repeatedLinked [count] (encode I.carrier .bool stated) transcript) =
        some output := by
    unfold decision at gives
    rw [meaning_restrict_of_linked decisionCode decisionCode_linked] at gives
    unfold answeredBy at gives ⊢
    rwa [decision_code decisionCode_projected (sizes := [count]) rfl] at gives
  obtain ⟨heard, rfl⟩ := reached_bound reached
  refine ⟨.bool true, ?_, (), rfl⟩
  show (rounds noAnswers count).accepts _ (unbound count (bound count heard)) _
  rw [unbound_bound]
  exact rounds_accepts_true noAnswers (repeated_accepts noAnswers folded)

/-- **The record of soundness of the scheme's two programs**, carried from the record of the
loop, which is computed from the record of one round. -/
noncomputable def sound [∀ type, SampleableType (CoinOf I type)] (count : Nat) :
    RoundByRound (valueInteraction I hearer decision [count] .bool)
      (fun stated (_ : Unit) => valid stated) (fun _ (_ : Unit) => True)
      (Backward.unit _ _ _ _)
      (fun stated => roundsError noAnswers count (encode I.carrier .bool stated)) :=
  ((loopSound noAnswers count).comap (encode I.carrier .bool)).ofFewer
    (hearing_same count) (accepts_fewer count)

/-- The hearer has at most as many blocks as rounds. -/
theorem atMost (count : Nat) (stated : El I.carrier .bool) :
    ((valueInteraction I hearer decision [count] .bool).hearing stated).blocksAtMost count := by
  rw [hearing_same]
  exact Hearing.blocksAtMost_map (bound count) _ (rounds_blocks noAnswers count _)

/-- The hearer asks only `receive` and `coin`, as its checked interface says. -/
theorem only (count : Nat) (stated : El I.carrier .bool) :
    Effects.Only [Core.coin.key, Core.receive.key]
      (meaning I hearer [count] [encode I.carrier .bool stated]) :=
  (Effects.of_checked I false hearer hearer_checked [count] _).mono hearer_keys

/-- The hearer ends with a verdict on every path: it is checked and cannot stop. -/
theorem total (count : Nat) (stated : El I.carrier .bool) :
    EndsByVerdict (meaning I hearer [count] [encode I.carrier .bool stated]) :=
  endsByVerdict_of_safe
    (meaning_safe I false hearer hearer_checked [count] _ hearer_shape.1.symm
      (hearer_reads count stated))
    (meaning_neverStops I false hearer hearer_checked hearer_stopFree [count] _
      hearer_shape.1.symm (hearer_reads count stated))

/-- The decision performs nothing, so it is its value or an end. -/
theorem decides (count : Nat) (stated : El I.carrier .bool) (transcript : Val I.carrier) :
    ∃ outcome : Except Ending (Val I.carrier),
      meaning I decision [count] [encode I.carrier .bool stated, transcript] = orEnd outcome := by
  have bound := Effects.of_checked I false decision decision_checked [count]
    [encode I.carrier .bool stated, transcript]
  rw [decision_keys] at bound
  exact eq_orEnd_of_only bound

/-- The relation's meaning is the claim. -/
theorem relation_meaning (count : Nat) (stated : El I.carrier .bool) (witness : Val I.carrier) :
    meaning I relationR [count] [.bool stated, witness] = pure (.bool stated) := rfl

/-- A claim is valid exactly where the relation holds of it and the unit. -/
theorem related (count : Nat) (stated : El I.carrier .bool) :
    valid stated ↔ ∃ witnessed : El I.carrier (.tuple []),
      relates I relationR [count] [encode I.carrier .bool stated,
        encode I.carrier (.tuple []) witnessed] := by
  refine ⟨fun ⟨_, held⟩ => ⟨(), ?_⟩, fun ⟨_, held⟩ => ⟨(), ?_⟩⟩
  · show meaning I relationR [count] [.bool stated, _] = pure (.bool true)
    rw [relation_meaning]
    exact congrArg pure held
  · have same : meaning I relationR [count] [.bool stated, _] = pure (.bool true) := held
    rw [relation_meaning, OracleComp.pure_inj] at same
    exact same

/-- The error of the goal at every budget is at least what the record gives: the queries of
the hash and the rounds, each at one half. -/
theorem stated (count : Nat) (budget : Budget) :
    ∃ bound, errorAt [count] budget [] goal.error = some bound ∧
      ((budget queries + count : Nat) : ENNReal) * (1 ^ 1 * (1 / 2)) ≤ bound :=
  ⟨((budget queries : ENNReal) + (count : ENNReal) / 1) * ((1 : ENNReal) / 2),
    by simp [goal, errorAt, ratioTerms, NatExpr.eval?, queries], by simp⟩

/-! ## The goal -/

/-- **The goal of soundness of the repeated round**, at every table of the line with one slot
of one byte, whose charge is the class of the queries, and at every count of rounds: a player
that makes a false claim accepted makes at most the queries of the hash and the rounds each
win a guess of a fair coin. -/
theorem goalHolds (a : OracleTable vocabulary ByteArray (Seed 1 1))
    (found : vocabulary.operationInScope? (hash 1 1).key = some (hash 1 1))
    (line : a = lineTable a.library a.sampling a.name a.charge found)
    (installed : a.assembly.valid = true)
    (supplied : entry a.library.carrier 1 1 ∈ a.library.units)
    [∀ type, SampleableType (CoinOf a.model.interpretation type)]
    (each : SlotWithin (Fin 1 → Fin 256) (slotCoin a.model.interpretation 1) 1)
    (written : Function.Injective (writeValue a.model.interpretation.formats 0 .bool))
    (charged : a.charge = queries) (count : Nat) :
    GoalStatement a.model (scheme count) ⟨0, Nat.zero_lt_one⟩ :=
  goal_of_line a found line installed supplied 1 le_rfl each (scheme count) ⟨0, Nat.zero_lt_one⟩
    rfl rfl rfl purpose 0 rfl rfl rfl rfl (heard count) (decided count) (inputs count) rfl
    written (only count) (total count) (decides count) valid (sound count) count (atMost count)
    (1 / 2) (fun stated path => roundsError_le noAnswers count _ path) (related count)
    (fun budget => by rw [charged]; exact stated count budget)

end

end QuodSchemes.RepeatedRound.Soundness
