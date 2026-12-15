module

public import DemonstrandumTests.Source.LoopCalls
public import DemonstrandumTests.Source.TwoCallsRecords
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Theory.Compose.Inside

/-!
# The records of a loop of calls, from its child's

The parent of `DemonstrandumTests.Source.LoopCalls` checks its claim, calls a child in each
round of a loop at the value carried, carrying the child's output, and checks the last value
carried; its output is the empty tuple. Its export is built from exports of its child at every
round, from the relation of a round to the relation of the next, over the child's exported
interaction, which the proofs do not unfold: the rounds' export (`Export.callRounds`) between the
exports of its own steps, each an interaction whose acceptance settles the relation
(`Export.ofAccepts`), in sequence (`Export.seq`), carried to the parent's interaction, which agrees
with the sequence. The parent's claim relation is that its claim is true and in the first
round's relation; where the last check passes, a witness of the relation after the last round at
the bit true closes the rounds. Its error is the rounds', each round the child's at the value
carried (`parentExport_error`), and where the child's hearing never starts at a coin it is at
most a bound of the child's error (`parentExport_error_le`): the round-by-round record that the
loop gives.

The record of completeness is built alike (`parentComplete`): the rounds' record
(`Complete.callRounds`) from the child's at every round, at the number of rounds times the
child's error, where the relation after the last round holds only of the bit true, so that the
last check passes; every value that the parent's prover says is one that the child's says
(`parentComplete_says`).

At the check that hears a bit, the child is exported and complete at the relation that its claim
is the bit true, in and out, with no error (`saysSound`, `saysComplete`): the parent is sound at
the claim true and complete there at every count, its prover saying the bit true at each round.
The values that the records select are stated at the instance: the parent's prover says the bit
true at the start of each round and nothing at the end, it carries the empty witness, and its
error is none at every path.

Controls: the child has no export at the relation that its claim is the bit false
(`says_not_sound_false`); at the claim false the parent accepts nothing, at every count and
transcript (`says_false_rejects`); without a witness of the bit true after the last round, at the
relation that holds of nothing, every round of the child has an export and the parent has none
(`parent_not_sound_without_closes`); and where the relation after the last round holds of the bit
false, the check of the last value carried has no record of completeness below one
(`last_not_complete_without_final`), since it rejects the bit false
(`says_last_false_rejects`).
-/

namespace DemonstrandumTests.Source.LoopCallsRecords

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources
  DemonstrandumTests.Source.LoopCalls OracleSpec OracleComp
open DemonstrandumTests.Source.Blocks (I V answers read)
open DemonstrandumTests.Source.TwoCallsRecords (advance_done)

@[expose] public section

/-! ## The parent's steps -/

section Child

variable (witness : Ty) (protocol : DescriptionSignature) (child : Exported vocabulary)
  (count : Nat)

/-- Where the check of the claim gives values, the first value is true and the values are
unchanged. -/
theorem claim_decides_some {values : List V} {result : Nat × List V}
    (decided : answeredBy I answers (Local.decidesAll (bench witness protocol child count)
      claimCheck.decides [] (.tuple []) 0 values) = some result) :
    values[0]? = some (.bool true) ∧ result = (0, values) := by
  rcases values with _ | ⟨c, rest⟩
  · exact absurd (decided.symm.trans rfl) (Option.some_ne_none result)
  have called : answeredBy I answers (callMeaning (bench witness protocol child count).environment
      (bench witness protocol child count).naturals [] (c :: rest) 0 [] [0]) = some c :=
    rfl
  simp only [claimCheck, Local.decidesAll, Local.decides, answeredBy_bind, called,
    Option.bind_some, answeredBy_map, answeredBy_pure] at decided
  simp only [List.getElem?_cons_zero]
  unfold checked at decided
  split at decided <;> simp_all

/-- Where the check of the last value carried gives values, the second value is true and the
values are unchanged. -/
theorem last_decides_some {values : List V} {result : Nat × List V}
    (decided : answeredBy I answers (Local.decidesAll (bench witness protocol child count)
      lastCheck.decides [] (.tuple []) 0 values) = some result) :
    values[1]? = some (.bool true) ∧ result = (0, values) := by
  rcases values with _ | ⟨a, _ | ⟨c, rest⟩⟩
  iterate 2 exact absurd (decided.symm.trans rfl) (Option.some_ne_none result)
  have called : answeredBy I answers (callMeaning (bench witness protocol child count).environment
      (bench witness protocol child count).naturals [] (a :: c :: rest) 0 [] [1]) = some c :=
    rfl
  simp only [lastCheck, Local.decidesAll, Local.decides, answeredBy_bind, called,
    Option.bind_some, answeredBy_map, answeredBy_pure] at decided
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
  unfold checked at decided
  split at decided <;> simp_all

/-- The check of the claim passes, with the values unchanged, where the first value is true. -/
theorem claim_decides_true {values : List V} (holds : values[0]? = some (.bool true)) :
    answeredBy I answers (Local.decidesAll (bench witness protocol child count) claimCheck.decides
      [] (.tuple []) 0 values) = some (0, values) := by
  rcases values with _ | ⟨c, rest⟩ <;>
    simp only [List.getElem?_cons_zero, List.getElem?_nil, reduceCtorEq, Option.some.injEq] at holds
  subst holds
  rfl

/-- The check of the last value carried passes, with the values unchanged, where the second
value is true. -/
theorem last_decides_true {values : List V} (holds : values[1]? = some (.bool true)) :
    answeredBy I answers (Local.decidesAll (bench witness protocol child count) lastCheck.decides
      [] (.tuple []) 0 values) = some (0, values) := by
  rcases values with _ | ⟨a, _ | ⟨c, rest⟩⟩ <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil, reduceCtorEq,
      Option.some.injEq] at holds
  subst holds
  rfl

/-- The shared computation puts the empty tuple in front of the decision's values. -/
theorem shared_decides (values : List V) :
    answeredBy I answers (Local.decidesAll (bench witness protocol child count) sharedBlock.decides
      [] (.tuple []) 0 values) = some (0, .tuple [] :: values) :=
  rfl

/-- A block of the parent that hears nothing ends only with no entry. -/
theorem nothing_reached {block : Block} (none : block.hears = []) {frame : Frame I.carrier}
    {path : Path V (CoinTypeOf vocabulary) (CoinOf I)} {entries : List V}
    (reached : ((blockOf witness protocol child count block).hearing frame).advance path =
      some (.done entries)) :
    entries = [] := by
  have length := Block.entries_length (place witness protocol child count)
    (bench witness protocol child count) answers [] block frame reached
  rw [none] at length
  exact List.eq_nil_of_length_eq_zero length

end Child

/-! ## Soundness -/

section Soundness

variable (witness : Ty) (protocol : DescriptionSignature) (child : Exported vocabulary)
  (count : Nat) {Witness : Type} (relation : Nat → V → Witness → Prop)

/-- **What the parent's soundness says**: its claim is true and in the first round's relation. -/
def claimSound (claim : V) (known : Witness) : Prop :=
  claim = .bool true ∧ relation 0 claim known

/-- In the frame of the claim: the decision's first value true and in the first round's
relation. -/
def soundChecked (frame : Frame I.carrier) (known : Witness) : Prop :=
  frame.decision[0]? = some (.bool true) ∧ relation 0 (Frame.decidedAt 0 frame) known

/-- Entering the frame of the claim. -/
noncomputable def enterExport :
    Export (Block.enter (Message := V) I) (claimSound relation) (soundChecked relation) :=
  Export.ofAccepts (fun _ _ known => known) fun claim _ _ frame _ _ entered related => by
    have same : frame = Frame.ofClaim claim := entered
    subst same
    exact ⟨by simpa [Frame.ofClaim] using related.1, related.2⟩

/-- The check of the claim: where it accepts, the claim is true and the frame is unchanged. -/
noncomputable def claimExport :
    Export (blockOf witness protocol child count claimCheck) (soundChecked relation)
      (fun frame (known : Unit × Unit × Unit × Witness) => True ∧
        Block.callHolds relation 0 (frame, (valuesAt frame.decision [0]).getD []) known.2) :=
  Export.ofAccepts (fun _ _ known => known.2.2.2) fun frame _ entries after _ reached accepted
      related => by
    obtain rfl := nothing_reached witness protocol child count rfl reached
    obtain ⟨hearer, decided⟩ := accepted
    obtain ⟨result, answered, same⟩ := Option.map_eq_some_iff.mp decided
    obtain ⟨holds, rfl⟩ := claim_decides_some witness protocol child count answered
    simp only [List.reverse_nil, List.nil_append] at hearer
    obtain ⟨after_hearer, after_decision⟩ := after
    simp only at hearer same
    subst hearer same
    obtain ⟨-, -, -, related⟩ := related
    rw [Frame.decidedAt_round_initial] at related
    exact ⟨holds, related⟩

/-- The rounds of the child in the frame, from the child's export at every round. -/
noncomputable def roundsExport (each : ∀ round, Export (child.interaction I read answers [])
      (relation round) (relation (round + 1))) :=
  Export.callRounds (child.output answers []) relation count .bool each

/-- The check of the last value carried: where it accepts, the value is true, which a witness of
the relation after the last round at the bit true relates. -/
noncomputable def lastExport (closeWith : Witness)
    (closes : relation (roundAfter 0 count) (.bool true) closeWith) :
    Export (blockOf witness protocol child count lastCheck)
      (fun after (known : Unit × Unit × Unit × Witness) =>
        relation (roundAfter 0 count) (Frame.decidedAt 1 after) known.2.2.2)
      (fun _ (_ : Unit) => True) :=
  Export.ofAccepts (fun _ _ _ => ((), (), (), closeWith)) fun frame _ entries _ _ reached accepted
      _ => by
    obtain rfl := nothing_reached witness protocol child count rfl reached
    obtain ⟨-, decided⟩ := accepted
    obtain ⟨result, answered, -⟩ := Option.map_eq_some_iff.mp decided
    obtain ⟨holds, -⟩ := last_decides_some witness protocol child count answered
    simpa [Frame.decidedAt, holds] using closes

/-- A part of the parent that owes nothing. -/
noncomputable def freeExport {Claim Transcript Output : Type}
    (interaction : Interaction V (CoinTypeOf vocabulary) (CoinOf I) Claim Transcript Output) :
    Export interaction (fun _ (_ : Unit) => True) (fun _ (_ : Unit) => True) :=
  Export.ofAccepts (fun _ _ known => known) fun _ _ _ _ _ _ _ _ => trivial

/-- **The export of the parent's sequence with the loop the rounds of the child**, from the
child's export at every round and the parent's own steps. -/
noncomputable def framedExport
    (each : ∀ round, Export (child.interaction I read answers []) (relation round)
      (relation (round + 1)))
    (closeWith : Witness) (closes : relation (roundAfter 0 count) (.bool true) closeWith) :
    Export (framed witness protocol child count) (claimSound relation) (fun _ (_ : Unit) => True) :=
  Export.seq (fun claim _ => Frame.ofClaim claim) (enterExport relation)
    (Export.seq (afterOf witness protocol child count claimCheck)
      (claimExport witness protocol child count relation)
      (Export.seq (roundsAfter child count) (roundsExport child count relation each)
        (Export.seq (afterOf witness protocol child count lastCheck)
          (lastExport witness protocol child count relation closeWith closes)
          (Export.seq (afterOf witness protocol child count sharedBlock) (freeExport _)
            (freeExport _)))))

variable {witness protocol child count relation}
  (supported : Supported vocabulary (parent witness protocol child.description))
  (hearer : (loopCallsAt witness protocol).hearer = .ok (parentBlock protocol.transcript).hears)
  (view : ((loopCallsAt witness protocol).view []).map View.body =
    .ok (.mk (parentBlock protocol.transcript).decides [0]))
  (unheard : Unheard child)

/-- **The parent's export**, from its child's at every round: where the parent accepts, its
claim is true and in the first round's relation. -/
noncomputable def parentExport
    (each : ∀ round, Export (child.interaction I read answers []) (relation round)
      (relation (round + 1)))
    (closeWith : Witness) (closes : relation (roundAfter 0 count) (.bool true) closeWith) :
    Export ((whole witness protocol child supported).interaction I read answers [count])
      (claimSound relation) (fun _ (_ : Unit) => True) :=
  (framedExport witness protocol child count relation each closeWith closes).ofInside
    (whole_agree_framed witness protocol child count supported hearer view unheard).1

/-- **The parent's error** is the error of the sequence of its parts: nothing for its own steps,
and the rounds' at the frame of the claim, the iteration of the child's errors at the values
carried. -/
theorem parentExport_error
    (each : ∀ round, Export (child.interaction I read answers []) (relation round)
      (relation (round + 1)))
    (closeWith : Witness) (closes : relation (roundAfter 0 count) (.bool true) closeWith) :
    (parentExport supported hearer view unheard each closeWith closes).error =
      (framedExport witness protocol child count relation each closeWith closes).error :=
  rfl

/-- **The parent's error is at most a bound of its child's**, where the child's hearing never
starts at a coin: the round-by-round record of the loop. -/
theorem parentExport_error_le
    (each : ∀ round, Export (child.interaction I read answers []) (relation round)
      (relation (round + 1)))
    (closeWith : Witness) (closes : relation (roundAfter 0 count) (.bool true) closeWith)
    {largest : ENNReal} (below : ∀ round claim path, (each round).error claim path ≤ largest)
    (starts : ∀ claim, ((child.interaction I read answers []).hearing claim).atCoin = false)
    (claim : V) (path : Path V (CoinTypeOf vocabulary) (CoinOf I)) :
    (parentExport supported hearer view unheard each closeWith closes).error claim path ≤
      largest := by
  change (framedExport witness protocol child count relation each closeWith closes).error claim
    path ≤ largest
  refine le_trans (Export.seq_error_le (enterExport relation) _ (fun _ _ => le_refl 0)
    (Export.seq_error_le (claimExport witness protocol child count relation) _
      (fun _ _ => le_refl 0)
      (Export.seq_error_le (roundsExport child count relation each) _
        (Export.callRounds_error_le (child.output answers []) relation count .bool each below starts)
        (Export.seq_error_le (lastExport witness protocol child count relation closeWith closes) _
          (fun _ _ => le_refl 0)
          (Export.seq_error_le (freeExport _) (freeExport _) (fun _ _ => le_refl 0)
            fun _ _ => le_refl 0)))) claim path) (le_of_eq ?_)
  simp

end Soundness

/-! ## Completeness -/

section Completeness

variable (witness : Ty) (protocol : DescriptionSignature) (child : Exported vocabulary)
  (count : Nat) {Witness : Type} (relation : Nat → V → Witness → Prop)

/-- In the frame of the claim, for completeness: the decision's first value true and in the
first round's relation. -/
def completeChecked (frame : Frame I.carrier) (known : Unit × Unit × Unit × Witness) : Prop :=
  frame.decision[0]? = some (.bool true) ∧ relation 0 (.bool true) known.2.2.2

/-- Entering the frame of the claim. -/
noncomputable def enterComplete :
    Complete (Block.enter (Message := V) I) (fun claim _ => Frame.ofClaim claim)
      (claimSound relation) (completeChecked relation) 0 :=
  Complete.ofDone (fun _ => ()) (fun _ => rfl) (fun _ known => ((), (), (), known))
    fun claim _ ⟨claimed, related⟩ => by
      subst claimed
      exact ⟨rfl, rfl, related⟩

/-- The check of the claim passes at a true claim and keeps the frame. -/
noncomputable def claimComplete :
    Complete (blockOf witness protocol child count claimCheck)
      (afterOf witness protocol child count claimCheck) (completeChecked relation)
      (fun frame (known : Unit × Unit × Unit × Witness) => True ∧
        Block.callCompletes relation 0 (frame, (valuesAt frame.decision [0]).getD []) known.2) 0 :=
  Complete.ofDone (fun _ => []) (fun _ => rfl) (fun _ known => known)
    fun frame _ ⟨claimed, related⟩ => by
      have initial : (valuesAt frame.decision [0]).getD [] = [.bool true] := by
        simp [valuesAt, claimed]
      simp only [Block.interaction, Block.after, claim_decides_true witness protocol child count
        claimed, Option.map_some, Option.getD_some, List.reverse_nil, List.nil_append, and_self,
        true_and, Block.callCompletes, initial]
      exact ⟨⟨_, rfl⟩, related⟩

/-- The rounds of the child in the frame, from the child's record at every round. -/
noncomputable def roundsComplete {failure : ENNReal}
    (each : ∀ round, round < count → Complete (child.interaction I read answers [])
      (child.output answers []) (relation round) (relation (round + 1)) failure) :=
  Complete.callRounds relation count .bool each

/-- The check of the last value carried passes where the relation after the last round holds
only of the bit true, and keeps the frame. -/
noncomputable def lastComplete
    (final : ∀ value known, relation (roundAfter 0 count) value known → value = .bool true) :
    Complete (blockOf witness protocol child count lastCheck)
      (afterOf witness protocol child count lastCheck)
      (fun after (known : Unit × Unit × Unit × Witness) => ∃ value,
        after.decision[1]? = some value ∧ relation (roundAfter 0 count) value known.2.2.2)
      (fun _ (_ : Unit) => True) 0 :=
  Complete.ofDone (fun _ => []) (fun _ => rfl) (fun _ _ => ()) fun frame _ ⟨value, found, related⟩ => by
    rw [final _ _ related] at found
    simp [Block.interaction, Block.after, last_decides_true witness protocol child count found]

/-- The shared computation, which puts a value in front of the decision's. -/
noncomputable def sharedComplete :
    Complete (blockOf witness protocol child count sharedBlock)
      (afterOf witness protocol child count sharedBlock) (fun _ (_ : Unit) => True)
      (fun frame (_ : Unit) => ∃ output, frame.decision[0]? = some output) 0 :=
  Complete.ofDone (fun _ => []) (fun _ => rfl) (fun _ known => known) fun frame _ _ => by
    simp [Block.interaction, Block.after, shared_decides witness protocol child count]

/-- Leaving with the decision's first value. -/
noncomputable def leaveComplete :
    Complete leave (fun frame _ => Frame.decidedAt 0 frame)
      (fun frame (_ : Unit) => ∃ output, frame.decision[0]? = some output)
      (fun _ (_ : Unit) => True) 0 :=
  Complete.ofDone (fun _ => ()) (fun _ => rfl) (fun _ known => known)
    fun frame _ ⟨output, found⟩ => by
      simp only [Frame.decidedAt, found, Option.getD_some]
      exact ⟨found, trivial⟩

/-- **The record of completeness of the parent's sequence with the loop the rounds of the
child**, from the child's record at every round and the parent's own steps. -/
noncomputable def framedComplete {failure : ENNReal}
    (each : ∀ round, round < count → Complete (child.interaction I read answers [])
      (child.output answers []) (relation round) (relation (round + 1)) failure)
    (final : ∀ value known, relation (roundAfter 0 count) value known → value = .bool true) :=
  (Complete.seq (enterComplete relation)
    (Complete.seq (claimComplete witness protocol child count relation)
      (Complete.seq (roundsComplete child count relation each)
        (Complete.seq (lastComplete witness protocol child count relation final)
          (Complete.seq (sharedComplete witness protocol child count) leaveComplete))))).mono
    (le_of_eq (show (0 : ENNReal) + (0 + (count * (failure + 0) + (0 + (0 + 0)))) =
      count * failure by simp))

variable {witness protocol child count relation}
  (supported : Supported vocabulary (parent witness protocol child.description))
  (hearer : (loopCallsAt witness protocol).hearer = .ok (parentBlock protocol.transcript).hears)
  (view : ((loopCallsAt witness protocol).view []).map View.body =
    .ok (.mk (parentBlock protocol.transcript).decides [0]))
  (unheard : Unheard child)

/-- **The parent's record of completeness**, from its child's at every round: at a true claim in
the first round's relation, the parent's honest run fails at most the number of rounds times the
child's error, its output read by the parent's own output function. -/
noncomputable def parentComplete {failure : ENNReal}
    (each : ∀ round, round < count → Complete (child.interaction I read answers [])
      (child.output answers []) (relation round) (relation (round + 1)) failure)
    (final : ∀ value known, relation (roundAfter 0 count) value known → value = .bool true) :
    Complete ((whole witness protocol child supported).interaction I read answers [count])
      ((whole witness protocol child supported).output answers [count]) (claimSound relation)
      (fun _ (_ : Unit) => True) (count * failure) :=
  (framedComplete witness protocol child count relation each final).ofInsideSelects
    (whole_agree_framed witness protocol child count supported hearer view unheard).2
    (Exported.output_fixes read answers (whole witness protocol child supported) [count]).selects

/-- **What the parent's prover says and carries** is what the record of its sequence does. -/
theorem parentComplete_speak_carry {failure : ENNReal}
    (each : ∀ round, round < count → Complete (child.interaction I read answers [])
      (child.output answers []) (relation round) (relation (round + 1)) failure)
    (final : ∀ value known, relation (roundAfter 0 count) value known → value = .bool true) :
    (parentComplete supported hearer view unheard each final).speak =
        (framedComplete witness protocol child count relation each final).speak ∧
      (parentComplete supported hearer view unheard each final).carry =
        (framedComplete witness protocol child count relation each final).carry :=
  ⟨rfl, rfl⟩

/-- **Every value that the parent's prover says is one that its child's says** at some round:
where those pass a test, so do the parent's. -/
theorem parentComplete_says {failure : ENNReal}
    (each : ∀ round, round < count → Complete (child.interaction I read answers [])
      (child.output answers []) (relation round) (relation (round + 1)) failure)
    (final : ∀ value known, relation (roundAfter 0 count) value known → value = .bool true)
    {good : V → Prop}
    (eachGood : ∀ round high claim known path message,
      (each round high).speak claim known path = some message → good message)
    (claim : V) (known : Witness) (path : Path V (CoinTypeOf vocabulary) (CoinOf I))
    (message : V)
    (said : (parentComplete supported hearer view unheard each final).speak claim known path =
      some message) :
    good message := by
  have silent : ∀ {Claim Transcript Output Known OutputKnown : Type}
      {interaction : Interaction V (CoinTypeOf vocabulary) (CoinOf I) Claim Transcript Output}
      {read : Claim → Transcript → Output} {relationIn : Claim → Known → Prop}
      {relationOut : Output → OutputKnown → Prop}
      (record : Complete interaction read relationIn relationOut 0),
      record.speak = (fun _ _ _ => none) → ∀ claim known path message,
        record.speak claim known path = some message → good message :=
    fun _ silent _ _ _ _ spoken => by rw [silent] at spoken; cases spoken
  simp only [parentComplete, framedComplete, Complete.ofInsideSelects, Complete.ofInside,
    Complete.mono] at said
  refine Complete.speak_seq (silent _ rfl) ?_ claim known path message said
  refine Complete.speak_seq (silent _ rfl) ?_
  refine Complete.speak_seq (Complete.callRounds_says relation count .bool each eachGood) ?_
  refine Complete.speak_seq (silent _ rfl) ?_
  exact Complete.speak_seq (silent _ rfl) (silent _ rfl)

end Completeness

/-! ## At the check that hears a bit -/

/-- The relation of the check that hears a bit, at every round: the value is the bit true. -/
def isTrue (_ : Nat) (value : V) (_ : Unit) : Prop := value = .bool true

/-- What the check that hears a bit accepts: its claim is the bit true. -/
theorem says_accepts {claim transcript output : V}
    (accepted : (checkSaysExport.interaction I read answers []).accepts claim transcript output) :
    claim = .bool true := by
  cases claim with
  | bool value =>
    cases value
    · exact absurd (accepted.symm.trans rfl) (Option.some_ne_none output)
    · rfl
  | _ => exact absurd (accepted.symm.trans rfl) (Option.some_ne_none output)

/-- **The child's export**: where the check that hears a bit accepts, its claim is the bit
true. -/
noncomputable def saysSound (round : Nat) :
    Export (checkSaysExport.interaction I read answers []) (isTrue round) (isTrue (round + 1)) :=
  Export.ofAccepts (fun _ _ known => known) fun _ _ _ _ _ _ accepted _ => says_accepts accepted

/-- The child's export has no error. -/
theorem saysSound_error (round : Nat) : (saysSound round).error = fun _ _ => 0 := rfl

/-- **The parent's export at the check that hears a bit**: where the parent accepts, its claim is
the bit true; its error is none. -/
noncomputable def concreteSound (count : Nat) :
    Export (saysParent.interaction I read answers [count]) (claimSound isTrue)
      (fun _ (_ : Unit) => True) :=
  parentExport saysSupported saysHearer saysView says_unheard saysSound () rfl


/-- At the claim true, the check that hears a bit accepts the bit true heard, its output the bit
true. -/
theorem says_accepts_true :
    answeredBy I answers (linkedDecision I checkSaysLinked [] (.bool true) (.tuple [.bool true])) =
      some (.bool true) := by
  kernel_rfl

/-- **Control**: the child has no export at the relation that its claim is the bit false. The
check that hears a bit accepts the true claim on a path with no coin, the bit true heard, and a
record of an interaction gives, on an accepted path with no coin, a witness of the claim whatever
its error. -/
theorem says_not_sound_false :
    Export (checkSaysExport.interaction I read answers [])
      (fun claim (_ : Unit) => claim = .bool false) (fun _ (_ : Unit) => True) → False :=
  fun evidence => by
    obtain ⟨_, wrong⟩ := evidence.record.coinless_perfect (.bool true) [.heard (.bool true)]
      (.tuple [.bool true]) (.bool true) () rfl
      (fun _ member => ⟨_, by simpa using member⟩) says_accepts_true trivial
    exact absurd wrong (by simp)

/-! ## Completeness at the check that hears a bit -/

/-- The prover of the check that hears a bit: the bit true at the start, nothing after. -/
def saysSpeak : Path V (CoinTypeOf vocabulary) (CoinOf I) → Option V
  | [] => some (.bool true)
  | _ :: _ => none

/-- **The child's record of completeness**, with no error: at the claim true its prover says the
bit true, which is the output. -/
noncomputable def saysComplete (round : Nat) :
    Complete (checkSaysExport.interaction I read answers []) (checkSaysExport.output answers [])
      (isTrue round) (isTrue (round + 1)) 0 where
  speak _ _ := saysSpeak
  carry _ _ _ := some ()
  fails claim _ related := by
    have claimed : claim = .bool true := related
    subst claimed
    have honest : ((checkSaysExport.interaction I read answers []).hearing (.bool true)).honest
        saysSpeak = pure (some ([.heard (.bool true)], .tuple [.bool true])) := by
      rfl
    have output : checkSaysExport.output answers [] (.bool true) (.tuple [.bool true]) =
        .bool true := by
      simp only [Exported.output]
      rw [show checkSaysExport.description = checkSaysLinked from rfl, says_accepts_true]
      rfl
    rw [honest]
    refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun ended inside failed => failed ?_)
    simp only [support_pure, Set.mem_singleton_iff] at inside
    subst inside
    exact ⟨says_accepts_true.trans (congrArg some output.symm), (), rfl, output⟩

/-- **The parent's record of completeness at the check that hears a bit**: at the claim true, at
every count, its honest run passes with no error. -/
noncomputable def concreteComplete (count : Nat) :
    Complete (saysParent.interaction I read answers [count]) (saysParent.output answers [count])
      (claimSound isTrue) (fun _ (_ : Unit) => True) 0 :=
  (parentComplete saysSupported saysHearer saysView says_unheard (fun round _ => saysComplete round)
    fun _ _ held => held).mono (le_of_eq (mul_zero _))

/-- The parent's prover says the bit true, at every count: every value that it says is one that
the child's prover says. -/
theorem concrete_says (count : Nat) (claim : V) (path : Path V (CoinTypeOf vocabulary) (CoinOf I))
    (message : V) (said : (concreteComplete count).speak claim () path = some message) :
    message = .bool true :=
  parentComplete_says saysSupported saysHearer saysView says_unheard
    (fun round _ => saysComplete round)
    (fun _ _ held => held) (good := fun message => message = .bool true)
    (fun _ _ _ _ path message spoken => by
      cases path with
      | nil => exact (Option.some.inj spoken).symm
      | cons _ _ => cases spoken)
    claim () path message said

/-- **Control**: at the claim false, outside the relation, the parent accepts nothing, at every
count and every transcript: its check of the claim comes first. -/
theorem says_false_rejects (count : Nat) (transcript : V) :
    answeredBy I answers (linkedDecision I saysParent.description [count] (.bool false)
      transcript) = none := by
  rfl

/-- **Control**: the relation after the last round holds only of the bit true, since the last
check rejects the bit false. -/
theorem says_last_false_rejects (first : V) (rest : List V) (count : Nat) :
    answeredBy I answers (Local.decidesAll (bench .bool checkSays.signature checkSaysExport count)
      lastCheck.decides [] (.tuple []) 0 (first :: .bool false :: rest)) = none := by
  rfl

/-! ## The values that the records select, and the controls of their conditions -/

example : (concreteComplete 2).speak (.bool true) () [] = some (.bool true) := by kernel_rfl
example : (concreteComplete 2).speak (.bool true) () [.heard (.bool true)] = some (.bool true) := by
  kernel_rfl
example : (concreteComplete 2).speak (.bool true) () [.heard (.bool true), .heard (.bool true)] =
    none := by
  kernel_rfl
example : (concreteComplete 2).carry (.bool true) () [.heard (.bool true), .heard (.bool true)] =
    some () := by
  kernel_rfl

/-- The parent's error at the check that hears a bit is none, at every path. -/
theorem concreteSound_error (count : Nat) (claim : V)
    (path : Path V (CoinTypeOf vocabulary) (CoinOf I)) :
    (concreteSound count).error claim path = 0 :=
  nonpos_iff_eq_zero.mp (parentExport_error_le _ _ _ _ _ _ _ (fun _ _ _ => le_rfl) (fun _ => rfl)
    claim path)

/-- The child's export at the relation that holds of nothing, at every round. -/
noncomputable def saysNowhere (_ : Nat) :
    Export (checkSaysExport.interaction I read answers []) (fun _ (_ : Unit) => False)
      (fun _ (_ : Unit) => False) :=
  Export.ofAccepts (fun _ _ known => known) fun _ _ _ _ _ _ _ related => related

/-- **Control of `closes`**: at the relation that holds of nothing, every round of the child has
an export (`saysNowhere`) but no witness relates to the bit true after the last round, and the
parent has no export: it accepts the claim true at two rounds on a path of no coin, and an export
gives there a witness of its claim. -/
theorem parent_not_sound_without_closes :
    Export (saysParent.interaction I read answers [2]) (claimSound fun _ _ (_ : Unit) => False)
      (fun _ (_ : Unit) => True) → False :=
  fun evidence => by
    obtain ⟨_, -, wrong⟩ := evidence.record.coinless_perfect (.bool true)
      [.heard (.bool true), .heard (.bool true)] (saysTranscript true true) (.tuple []) ()
      (by kernel_rfl) (fun _ member => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> exact ⟨_, rfl⟩)
      says_true_true_accepts trivial
    exact wrong

/-- **Control of `final`**: where the relation after the last round holds of the bit false, the
check of the last value carried has no record of completeness below one: at a frame whose second
value is the bit false it accepts nothing. -/
theorem last_not_complete_without_final (failure : ENNReal) (below : failure < 1) :
    ¬ Nonempty (Complete (blockOf .bool checkSays.signature checkSaysExport 2 lastCheck)
      (afterOf .bool checkSays.signature checkSaysExport 2 lastCheck)
      (fun after (known : Unit × Unit × Unit × Unit) => ∃ value,
        after.decision[1]? = some value ∧ known.2.2.2 = ())
      (fun _ (_ : Unit) => True) failure) :=
  DemonstrandumTests.Theory.Compose.Inside.no_complete below
    (claim := ⟨[], [.bool true, .bool false]⟩) (witness := ((), (), (), ())) ⟨_, rfl, rfl⟩
    fun _ accepted _ _ => by
      obtain ⟨-, decided⟩ := accepted
      obtain ⟨_, answered, -⟩ := Option.map_eq_some_iff.mp decided
      have holds := (last_decides_some .bool checkSays.signature checkSaysExport 2 answered).1
      simp at holds

end

end DemonstrandumTests.Source.LoopCallsRecords
