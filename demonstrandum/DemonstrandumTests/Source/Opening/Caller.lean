module

public import DemonstrandumTests.Source.Opening.Deployed
import DemonstrandumTests.Support.KernelRfl

/-! The deployment of a call at the name of a committed layer, at the provider of the layered test.

The caller's description hears one value and draws in one block (`heard`, `rawBlocks`,
`idealBlocks`, `slots`), and at every value of the layer a path of its ideal hearing ends at a
packet accepted exactly where the value is zero, at the empty tuple (`outcome`). The author's
export of that interaction comes from evidence for its part (`author`), and an output relation
with a witness at the empty tuple closes it (`closes`).

Over the positional reader of one round (`wire`, `positional`, `resources`), a reached and
accepted ideal packet gives a reached wire packet that the compiled verifier accepts under any
fixed functions (`commitments`, `realize`, `realized`, `zero_accepted`); at the value one the
ideal hearing reaches a packet accepted at no output (`nonzero_refused`), and the compiled verifier
refuses every transcript that holds an opening whose root is not the digest of its layer
(`forged_refused`). At two digests and `firstDigest` both are written out (`accepted_first`,
`refused_forged`).

The provider's transfer and the deployment's route give a bound of the game over the call's wire
(`transfer`, `deployed`, `deployed_bound`), at the evidence that every claim witnesses itself
(`identityRoute`) and at written values (`identity_bounded`). -/

@[expose] public section

namespace DemonstrandumTests.Source.Opening.Caller

open Quod.Datum Demonstrandum Demonstrandum.Source Demonstrandum.Opening
open OracleSpec OracleComp
open DemonstrandumTests.Source.Opening.Layered DemonstrandumTests.Source.Opening.Deployed
open DemonstrandumTests.Layers DemonstrandumTests.Source.Follows.Caller
open DemonstrandumTests.Source.Follows.Runs (values_hears values_reads caller_runs)
open scoped Classical

/-- The interaction at names of the caller's export, at the test's reader and no sizes. -/
abbrev stage := callerExport.names model reader []

/-- The linked description of the caller is checked at the test's vocabulary. -/
theorem checked : callerLinked.checked vocabulary = true := by decide +kernel

/-- The tally of the heard values over the caller's description, from zero, is one. -/
theorem messages : callerLinked.tally heardTally [] 0 = some 1 := by kernel_rfl

/-- The caller's hearing at names hears at most one value. -/
theorem heard (claim : Value) : (stage.hearing claim).heardAtMost 1 :=
  (names_tells (heardTally_tells reader 1) callerExport checked [] claim 0 1 messages
    ⟨le_rfl, trivial⟩ (fun _ => ⟨le_rfl, trivial⟩)).2

/-- The tally of blocks over the caller's description, from no open block, ends in one open
block. -/
theorem blocks : callerLinked.tally blockTally [] (0, false) = some (0, true) := by kernel_rfl

/-- The caller's hearing at names draws in at most one block. -/
theorem rawBlocks (claim : Value) : (stage.hearing claim).blocksAtMost 1 :=
  (names_tells (blockTally_tells reader 1) callerExport checked [] claim
    (0, false) (0, true) blocks ⟨le_rfl, by simp [Hearing.blocksInside]⟩
    (fun _ => ⟨le_rfl, by simp [Hearing.blocksInside]⟩)).2

/-- The ideal hearing of the caller at the roots of a digest draws in at most one block. -/
theorem idealBlocks (Digest : Type) (claim : Value) :
    ((stage.ideal (Root Digest) atPosition).hearing claim).blocksAtMost 1 :=
  (Demonstrandum.Opening.blocks_positioned (stage.hearing claim)
    ([] : Handles OracleLabel (Salted (Root Digest) Payload))).1 (rawBlocks claim)

/-- The caller's hearing at names draws only types that one slot supports, at most two in a block
and two in all. -/
theorem slots (claim : Value) :
    (stage.hearing claim).permitsWithin (fun t => slotSupports model 1 t = true) 2 2 :=
  have within : 1 ≤ 2 ∧ ∀ type ∈ [GroundTy.bounded length],
      coinReduces model.ranks.sizes 1 type = true :=
    ⟨by omega, fun type member => by rw [List.mem_singleton.mp member]; kernel_rfl⟩
  (names_tells (demandTally_tells reader (coinReduces model.ranks.sizes 1) 2) callerExport checked
    [] claim {} ⟨1, 1, [.bounded length]⟩ (by kernel_rfl) ⟨within, trivial⟩
    (fun _ => ⟨within, trivial⟩)).2

/-- At every claim and value of the layer, a path of the caller's ideal hearing ends at a packet
that is accepted at an output exactly where the value is zero and the output is the empty tuple. -/
theorem outcome (claim : Value) (value : Nat) :
    ∃ path packet, ((stage.ideal Unsalted atPosition).hearing claim).advance path =
        some (.done packet) ∧
      ∀ out, (stage.ideal Unsalted atPosition).accepts claim packet out ↔
        value = 0 ∧ out = .tuple [] := by
  obtain ⟨⟨path, reached⟩, accepts⟩ := caller_runs (Salt := Unsalted) atPosition reader
    values_hears values_reads claim () (fun _ => value) ⟨0, by decide⟩
  exact ⟨path, _, reached, fun out => by rw [accepts out, item]⟩

variable {Witness Given : Type} {relationIn : Value → Witness → Prop}
  {relationOut : Value → Given → Prop}

/-- Evidence for the caller's part over the payloads with no salt, from the input relation at the
claim to the output relation at the call's output. -/
abbrev Evidence (relationIn : Value → Witness → Prop) (relationOut : Value → Given → Prop) :=
  Export (callerOver (Salt := Unsalted) reader atPosition)
    (fun claim => relationIn claim.1) (fun after => relationOut (outputOf after.2.1))

variable (evidence : Evidence relationIn relationOut)
  (empty : ∃ given, relationOut (.tuple []) given)

/-- The author's export of the caller's ideal interaction, from evidence for its part, whose second
component is the callee's own part. -/
noncomputable def author : Export (stage.ideal Unsalted atPosition) relationIn relationOut :=
  Exported.idealExport Unsalted reader atPosition
    (next := fun claim later => ((claim, later.1), probePacket later.2))
    (gives := fun after => outputOf after.2.1) evidence
    (caller_inside reader atPosition values_hears)

include empty in
/-- Where the output relation has a witness at the empty tuple, every output that the caller's
ideal interaction accepts at a reached end has a witness. -/
theorem closes : Closes (stage.ideal Unsalted atPosition) relationOut := by
  intro claim path packet out reached accepted
  obtain ⟨_, _, _, _, decided⟩ := caller_ideal (Salt := Unsalted) reader atPosition
    values_hears claim reached
  rw [((decided out).mp accepted).2]
  exact empty

variable (Digest : Type) [DecidableEq Digest]

/-- The compiled hearing of the call read through the positional reader of one round. -/
noncomputable def wire (claim : Value) :=
  Hearing.through (readAt Digest 1 claim) []
    (((provider Digest).compile format stage).hearing claim)

/-- The wire of the call is a positional reading of the compiled hearing. -/
noncomputable def positional : PositionalReading (wire Digest)
    ((provider Digest).compile format stage).hearing :=
  .ofReader _ (readAt Digest 1) (injective Digest 1)

/-- The compiled hearing of the call hears at most two values, draws in at most one block and only
types that one slot supports, at most two in a block and two in all. -/
theorem resources (claim : Value) :
    let h := ((provider Digest).compile format stage).hearing claim
    h.heardAtMost 2 ∧ h.blocksAtMost 1 ∧
      h.permitsWithin (fun type => slotSupports model 1 type = true) 2 2 :=
  (provider Digest).resources format stage 1 1 2 1 1 tariff
    (fun type => slotSupports model 1 type = true) claim (heard claim)
    (rawBlocks claim) (slots claim) (callBounded reader)

section Realization

variable {Digest : Type} [DecidableEq Digest] (claim : Value)

set_option maxHeartbeats 650000 in
/-- The first phase has filled every message position with a commitment.
Every word of the phase can be read at its intended offset. -/
theorem commitments {path : Path (Message Digest) (CoinTypeOf vocabulary) Coins}
    {initial : Value × Handles OracleLabel (Root Digest)}
    (found : ((stage.over (Root Digest)).hearing claim).advance path = some (.done initial))
    (size : initial.2.length = 1) (labels : ∀ a ∈ initial.2, a.1 = layerLabel) :
    ∃ sent, (Path.messages sent).length = 1 ∧
      (wire Digest claim).advance sent =
        some (Hearing.through (readAt Digest 1 claim) (Path.messages sent)
          (openingHearing format stage claim initial)) := by
  have handles : initial.2 = Heard.handles (Path.messages path) := by
    simpa using Hearing.positioned_handles path (stage.hearing claim) [] initial found
  rw [handles] at size labels
  have bound := positionedLength (h := stage.hearing claim) (table := [])
    (heard claim) found
  have full := bound.trans_eq size.symm
  have exactLength := (Nat.le_antisymm full (Heard.length_handles _)).trans size
  have step := Hearing.advance_bind_of_advance ((stage.over (Root Digest)).hearing claim)
    (openingHearing format stage claim) found
  obtain ⟨sent, count, reached⟩ := throughPath (readAt Digest 1 claim) step [] (by
    intro place _ early m member
    obtain ⟨digest, rfl⟩ := filled full labels m member
    simp only [List.length_nil, Nat.zero_add, exactLength] at early
    exact ⟨.inl digest, by simp [readAt, early]⟩)
  exact ⟨sent, count.trans exactLength, reached⟩

variable (fixed : QueryImpl (Layer →ₒ Digest) Id)

/-- A reached, accepted ideal packet with a full table of layers gives
a reached wire packet accepted under any fixed answers to the hash oracle.
Both the claim and the decision's output are preserved. -/
theorem realize {path : Path (Heard Value OracleLabel (Provider.Unsalted Payload))
      (CoinTypeOf vocabulary) Coins} {view output : Value}
    {table : Handles OracleLabel (Provider.Unsalted Payload)}
    (found : ((stage.ideal Unsalted atPosition).hearing claim).advance path =
      some (.done (view, table)))
    (size : table.length = 1) (labels : ∀ a ∈ table, a.1 = layerLabel)
    (accepted : (stage.ideal Unsalted atPosition).accepts claim (view, table) output) :
    ∃ sent items,
      let initial := (view, Handles.mapHandle (root fixed) table)
      (wire Digest claim).advance sent = some (.done (initial, output, items)) ∧
      (((provider Digest).compile format stage).answered fixed).accepts claim
        (initial, output, items) output := by
  let initial := (view, Handles.mapHandle (root fixed) table)
  have first := Hearing.Along.advance_done path
    (Hearing.along_positioned (root fixed) (stage.hearing claim) []) (view, table) found
  obtain ⟨pre, count, reached⟩ := commitments claim (initial := initial) first
    (by simpa [initial, Handles.mapHandle] using size) (by
      intro a member
      obtain ⟨b, prior, rfl⟩ := List.mem_map.mp member
      exact labels b prior)
  obtain ⟨items, driven, honest⟩ := issueAll fixed
    ((stage.over (Provider.Unsalted Payload)).decision claim (view, table)).run output accepted
  have walked : (openingHearing format stage claim initial).advance (items.map word) =
      some (.done (initial, output, items)) := by
    simp only [openingHearing, initial, decision_map, Hearing.advance_map, driven, Option.map_some,
      Hearing.map]
  obtain ⟨post, _, endAt⟩ := throughPath (readAt Digest 1 claim) walked (Path.messages pre)
    (fun place late _ => writable 1 claim place (count.ge.trans late) items)
  refine ⟨pre ++ post, items, ?_, ?_⟩
  · rw [Hearing.advance_append, reached, Option.bind_some, endAt]
    rfl
  · exact ((provider Digest).accepts_iff fixed format stage claim _ output).mpr
      ⟨opens Digest fixed items honest, rfl⟩

/-- All ideal acceptances at this description have that shape. -/
theorem realized {path : Path (Heard Value OracleLabel (Provider.Unsalted Payload))
      (CoinTypeOf vocabulary) Coins} {tr output}
    (found : ((stage.ideal Unsalted atPosition).hearing claim).advance path = some (.done tr))
    (accepted : (stage.ideal Unsalted atPosition).accepts claim tr output) :
    ∃ sent packet, (wire Digest claim).advance sent = some (.done packet) ∧
      (((provider Digest).compile format stage).answered fixed).accepts claim packet
        output := by
  obtain ⟨_, _, _, rfl, _⟩ := caller_ideal (Salt := Unsalted)
    reader atPosition values_hears claim found
  obtain ⟨sent, items, done, passed⟩ := realize claim fixed found rfl
    (by simp) accepted
  exact ⟨sent, _, done, passed⟩

/-- Under any fixed functions, a path of the call's wire ends at a packet that the compiled
verifier accepts at the empty tuple. -/
theorem zero_accepted :
    ∃ sent packet, (wire Digest claim).advance sent = some (.done packet) ∧
      (((provider Digest).compile format stage).answered fixed).accepts claim packet
        (.tuple []) := by
  obtain ⟨_, _, path, result⟩ := outcome claim 0
  exact realized claim fixed path ((result _).mpr ⟨rfl, rfl⟩)

/-- A path of the caller's ideal hearing, at the value one, ends at a packet that is accepted at no
output. -/
theorem nonzero_refused :
    ∃ path packet, ((stage.ideal Unsalted atPosition).hearing claim).advance path =
        some (.done packet) ∧ ∀ output,
      ¬ (stage.ideal Unsalted atPosition).accepts claim packet output := by
  obtain ⟨path, packet, found, result⟩ := outcome claim 1
  exact ⟨path, packet, found, fun output h => Nat.one_ne_zero ((result output).mp h).1⟩

/-- **The compiled verifier of the call refuses a forged opening**: answered by fixed functions, it
accepts no transcript among whose openings is one whose root is not the digest of its layer. -/
theorem forged_refused (initial : Value × Handles OracleLabel (Root Digest))
    (items : List (Offered Digest)) (output answer : Value) (forged : Offered Digest)
    (member : forged ∈ items) (wrong : fixed forged.2.2.2.2 ≠ forged.2.1) :
    ¬ (((provider Digest).compile format stage).answered fixed).accepts claim
      (initial, output, items) answer := by
  rw [Rules.accepts_iff]
  rintro ⟨passed, -⟩
  have tested := ((flat Digest).separate fixed items).mp passed forged member
  obtain ⟨l, root, p, value, data⟩ := forged
  simp [flat, Flat.hash, encoding, OptionT.lift, OptionT.mk, Option.elimM] at tested wrong
  simp [OptionT.run, simulateQ_map] at tested
  split at tested
  · exact wrong ‹_ ∧ _›.1
  · simp [failure, OptionT.fail, OptionT.mk] at tested

end Realization

/-- At two digests and the fixed function `firstDigest`, a path of the call's wire is accepted at
the empty tuple at every claim. -/
theorem accepted_first (claim : Value) :
    ∃ sent packet, (wire (Fin 2) claim).advance sent = some (.done packet) ∧
      (((provider (Fin 2)).compile format stage).answered firstDigest).accepts claim packet
        (.tuple []) :=
  zero_accepted claim firstDigest

/-- At the same values, a transcript of the call that holds `forgedZero` is refused at every
output. -/
theorem refused_forged (claim : Value) (initial : Value × Handles OracleLabel (Root (Fin 2)))
    (output answer : Value) (items : List (Offered (Fin 2))) :
    ¬ (((provider (Fin 2)).compile format stage).answered firstDigest).accepts claim
      (initial, output, forgedZero :: items) answer :=
  forged_refused claim firstDigest initial _ output answer forgedZero List.mem_cons_self
    (by change (0 : Fin 2) ≠ 1; decide)

variable [Fintype Digest] [SampleableType Digest] (key : Key)
  (largest : ENNReal) (below : ∀ claim path, evidence.error (claim, []) path ≤ largest)

/-- The provider's game over the call's wire, at a validity of the claims. -/
noncomputable def source (validity : Value → Prop) :=
  (provider Digest).overWire drawing (Layer →ₒ Digest).randomOracle ∅ (Hashed.classes Layer key)
    validity (wire Digest) (line Digest)

/-- The provider's transfer of the game over the call's wire to the ideal game at the names and to
the provider's game at one round. -/
noncomputable def transfer (validity : Value → Prop) :
    Route (source Digest key validity)
      [stage.idealGame (Root Digest) atPosition drawing validity, providerGame Digest key 1] :=
  (provider Digest).transfer format stage drawing (Layer →ₒ Digest).randomOracle ∅
    (Hashed.classes Layer key) validity (flat Digest).extract tariff 1 1 1
    (wire Digest) (line Digest) (positional Digest) (extracts Digest)
    heard (callBounded reader)

/-- The route of the call's deployment with no target, from the author's evidence, the output
witness and its error cap. -/
noncomputable def deployed : Route (source Digest key (valid relationIn)) [] :=
  deployDescription (description := callerExport) (hears := reader) (sizes := [])
    (provider Digest) drawing (author evidence) (closes empty) 1
    (idealBlocks Digest) largest below format (Layer →ₒ Digest).randomOracle ∅
    (Hashed.classes Layer key) (flat Digest).extract tariff 1 1 1 (wire Digest) (line Digest)
    (positional Digest) (extracts Digest) heard (callBounded reader) (certificate Digest key 1)

include evidence empty below in
/-- The game over the call's wire, at the claims that have a witness, is bounded by the loss at one
round. -/
theorem deployed_bound :
    (source Digest key (valid relationIn)).bounded (loss Digest 1 key largest) := by
  intro budget player held
  refine ((deployed evidence empty Digest key largest below).bounded budget player held).trans_eq ?_
  let a := ((extractingIdealCounts 2 budget cells + 1 : Nat) : ENNReal) *
    (drawing.ratio * largest)
  let b := Opening.Hash.loss Digest key 1 1 1 (CommitmentPackage.extractionCounts 2 budget)
  change [a, b].sum = a + b
  simp

/-- The evidence that every claim witnesses itself and that the output is the empty tuple. -/
def identityEvidence : Evidence self result :=
  Export.ofAccepts (fun claim _ _ => claim.1) (fun _ _ _ _ _ _ _ _ => rfl)

/-- The deployment's route at `identityEvidence`, at no error of the part. -/
noncomputable def identityRoute : Route (source Digest key (valid self)) [] :=
  deployed identityEvidence ⟨(), rfl⟩ Digest key 0 (fun _ _ => le_rfl)

/-- **The call's deployment is bounded at written values**: at two digests and the key of the
declarations, with the evidence that every claim witnesses itself, the source game over the call's
wire is bounded by the loss at one round and no error of the part. -/
theorem identity_bounded :
    (source (Fin 2) CommitmentPackage.declared (valid self)).bounded
      (loss (Fin 2) 1 CommitmentPackage.declared 0) :=
  deployed_bound identityEvidence ⟨(), rfl⟩ (Fin 2) CommitmentPackage.declared 0
    (fun _ _ => le_rfl)

end DemonstrandumTests.Source.Opening.Caller

end
