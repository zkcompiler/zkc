module

public import DemonstrandumTests.Source.Opening.Layered
public import DemonstrandumTests.Theory.Opening.Controls
/-!
Checks of the layered deployment of `DemonstrandumTests.Source.Opening.Layered`, from its ideal
runs to written values.

An accepted ideal run is realized on the wire. The honest openings of an accepting decision are
words that the reader of chunks reads after the commitments (`writable`), and they drive the
compiled decision to the same output (`issueAll`). In the first phase the wire hears every
commitment (`commitments`), so a reached and accepted ideal packet with a full table of layers
gives a reached wire packet that the compiled interaction accepts under any fixed answers of the
hash, at the same claim and output (`realize`); every ideal acceptance at this description is of
that kind (`realized`).

At every count and claim the all-zero layers are reached and accepted at the empty tuple
(`zeroLayers`), and at every positive count the all-one layers are reached and refused at every
output (`oneLayers`). The first gives an accepted path of the wire under any fixed answers
(`wire_accepts`), and a transcript with an opening whose root is not the fixed hash of its layer is
refused (`wire_refuses`). At two digests and the fixed function `firstDigest` both occur: a path of
the wire is accepted (`accepted_first`), and a transcript that holds the forged opening
`forgedZero` is refused (`refused_forged`).

The controls: acceptance closes an output relation exactly where it holds of the empty tuple
(`closes_iff`), so it does not close the empty relation (`noClosure`) though an export at it exists
(`emptyExport`); an interaction that accepts at once has no round-by-round record from the empty
relation (`noPointAcceptance`); and the raw payloads cannot serve extraction, for a label outside
the vocabulary has none (`noRawExtraction`).

The evidence that every claim witnesses itself gives a route with no target at every count
(`identityRoute`). The loss expands with the exact test on the key (`loss_eq`), and at the written
values of two digests, two rounds and the key of the declarations the source game is bounded
(`identity_bounded`) by the loss of the hash alone (`identity_loss`).
-/

@[expose] public section

namespace DemonstrandumTests.Source.Opening.Deployed

open Demonstrandum DemonstrandumTests.Source.Opening.Layered

section

open Quod.Datum Demonstrandum.Source Demonstrandum.Opening OracleSpec OracleComp
open DemonstrandumTests.Layers

/-- The coins of `model`. -/
abbrev Coins := CoinOf model
/-- An opening on the wire: a label, a digest as its root, a position, a reply and a layer as
evidence. -/
abbrev Offered (Digest : Type) :=
  Assertion (Root Digest) (QueryPosition model) (AnswerOf model) Payload
/-- A message of the compiled hearing: a value, or a commitment of a label as a digest. -/
abbrev Message (Digest : Type) := Heard Value OracleLabel (Root Digest)
/-- A decision at handles of payloads with no salt: it asks queries at positions and gives a value
or nothing. -/
abbrev Program := OracleComp (Queries OracleLabel (Provider.Unsalted Payload)
  (QueryPosition model) (AnswerOf model)) (Option Value)

variable {Digest : Type}

/-- The wire step of an opening: the plain value that `format` writes of its reply and evidence. -/
def word (a : Offered Digest) : Path.Step (Message Digest) (CoinTypeOf vocabulary) Coins :=
  .heard (.plain (format.write a.1 a.2.2.2))

/-- Each actual query has a wire word the positional reader will accept in
the opening phase. This uses admission on the query, even for an arbitrary list. -/
theorem writable (n : Nat) (claim : Value) (place : List (Chunk Digest)) (late : n ≤ place.length)
    (items : List (Offered Digest)) :
    ∀ m ∈ Path.messages (items.map word), ∃ x, readAt Digest n claim place x = some m := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨l, d, p, value, data⟩ := a
    obtain rfl := onlyLayer l p.property
    intro m member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨.inr (value, data), ite_eq_right (Nat.not_lt.mpr late)⟩
    · exact ih m later

variable [DecidableEq Digest] (fixed : QueryImpl (Layer →ₒ Digest) Id)

/-- The commitment of a payload with no salt by the flat prover, at fixed answers of the hash. -/
abbrev root := (Flat.prover (Position := QueryPosition model) Digest encoding).root fixed

/-- Execute the actual positioned program on its own oracle answers. After
replacing payloads by digests, the same decision reaches the same output with
a list of honest openings. Nothing requires the digests to be distinct. -/
theorem issueAll (program : Program) (output : Value)
    (accepted : (simulateQ (reads atPosition) program).run = some output) :
    ∃ items : List (Offered Digest),
      (driveDecision (Coin := Coins) format (simulateQ (redirect (root fixed)) program)).advance
        (items.map word) = some (.done (output, items)) ∧
      ∀ a ∈ items, ∃ l data p, honestAssertion (provider Digest) (Flat.prover Digest encoding)
        fixed l data p = a := by
  induction program using OracleComp.inductionOn with
  | pure value =>
    change value = some output at accepted
    subst value
    exact ⟨[], rfl, by simp⟩
  | query_bind q next ih =>
    obtain ⟨l, ⟨⟨⟩, data⟩, p⟩ := q
    obtain ⟨items, reached, honest⟩ := ih (atPosition l data p) accepted
    let a := honestAssertion (provider Digest) (Flat.prover Digest encoding) fixed l data p
    refine ⟨a :: items, ?_, ?_⟩
    · rw [redirect_step, driveDecision_step, List.map_cons, word, Hearing.advance]
      simp only [a, honestAssertion, format.roundtrip, Hearing.advance_map, provider, Hash.rules,
        flat, Flat.hash, reached, Option.map_some, Hearing.map]
      rfl
    · intro b member
      rcases List.mem_cons.mp member with rfl | inside
      · exact ⟨l, data, p, rfl⟩
      · exact honest _ inside

end

section

open Quod.Datum Demonstrandum.Source Demonstrandum.Opening OracleSpec OracleComp
open DemonstrandumTests.Layers
open DemonstrandumTests.Source.Follows.Layered (Heards tableOf layered_ideal)
open DemonstrandumTests.Source.Follows.Runs (values_hears)

variable {Digest : Type} [DecidableEq Digest] (n : Nat) (claim : Value)

set_option maxHeartbeats 650000 in
/-- The first phase has filled every message position with a commitment.
Every word of the phase can be read at its intended offset. -/
theorem commitments {path : Path (Message Digest) (CoinTypeOf vocabulary) Coins}
    {initial : Value × Handles OracleLabel (Root Digest)}
    (found : (((names n).over (Root Digest)).hearing claim).advance path = some (.done initial))
    (size : initial.2.length = n) (labels : ∀ a ∈ initial.2, a.1 = layerLabel) :
    ∃ sent, (Path.messages sent).length = n ∧
      (wire Digest n claim).advance sent =
        some (Hearing.through (readAt Digest n claim) (Path.messages sent)
          (openingHearing format (names n) claim initial)) := by
  have handles : initial.2 = Heard.handles (Path.messages path) := by
    simpa using Hearing.positioned_handles path ((names n).hearing claim) [] initial found
  rw [handles] at size labels
  have bound := positionedLength (h := (names n).hearing claim) (table := [])
    (heard reader n claim) found
  have full := bound.trans_eq size.symm
  have exactLength := (Nat.le_antisymm full (Heard.length_handles _)).trans size
  have step := Hearing.advance_bind_of_advance (((names n).over (Root Digest)).hearing claim)
    (openingHearing format (names n) claim) found
  obtain ⟨sent, count, reached⟩ := throughPath (readAt Digest n claim) step [] (by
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
    (found : (((names n).ideal Unsalted atPosition).hearing claim).advance path =
      some (.done (view, table)))
    (size : table.length = n) (labels : ∀ a ∈ table, a.1 = layerLabel)
    (accepted : ((names n).ideal Unsalted atPosition).accepts claim (view, table) output) :
    ∃ sent items,
      let initial := (view, Handles.mapHandle (root fixed) table)
      (wire Digest n claim).advance sent = some (.done (initial, output, items)) ∧
      (((provider Digest).compile format (names n)).answered fixed).accepts claim
        (initial, output, items) output := by
  let initial := (view, Handles.mapHandle (root fixed) table)
  have first := Hearing.Along.advance_done path
    (Hearing.along_positioned (root fixed) ((names n).hearing claim) []) (view, table) found
  obtain ⟨pre, count, reached⟩ := commitments n claim (initial := initial) first
    (by simpa [initial, Handles.mapHandle] using size) (by
      intro a member
      obtain ⟨b, prior, rfl⟩ := List.mem_map.mp member
      exact labels b prior)
  obtain ⟨items, driven, honest⟩ := issueAll fixed
    (((names n).over (Provider.Unsalted Payload)).decision claim (view, table)).run output accepted
  have walked : (openingHearing format (names n) claim initial).advance (items.map word) =
      some (.done (initial, output, items)) := by
    simp only [openingHearing, initial, decision_map, Hearing.advance_map, driven, Option.map_some,
      Hearing.map]
  obtain ⟨post, _, endAt⟩ := throughPath (readAt Digest n claim) walked (Path.messages pre)
    (fun place late _ => writable n claim place (count.ge.trans late) items)
  refine ⟨pre ++ post, items, ?_, ?_⟩
  · rw [Hearing.advance_append, reached, Option.bind_some, endAt]
    rfl
  · exact ((provider Digest).accepts_iff fixed format (names n) claim _ output).mpr
      ⟨opens Digest fixed items honest, rfl⟩

/-- All ideal acceptances at this description have that shape. -/
theorem realized {path : Path (Heard Value OracleLabel (Provider.Unsalted Payload))
      (CoinTypeOf vocabulary) Coins} {tr output}
    (found : (((names n).ideal Unsalted atPosition).hearing claim).advance path = some (.done tr))
    (accepted : ((names n).ideal Unsalted atPosition).accepts claim tr output) :
    ∃ sent packet, (wire Digest n claim).advance sent = some (.done packet) ∧
      (((provider Digest).compile format (names n)).answered fixed).accepts claim packet
        output := by
  obtain ⟨layers, shift, count, rfl, _⟩ := layered_ideal (Salt := Unsalted)
    atPosition reader values_hears n claim found
  obtain ⟨sent, items, done, passed⟩ := realize n claim fixed found
    (by simp [tableOf, count]) (by
      intro a member
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      rfl) accepted
  exact ⟨sent, _, done, passed⟩

end

section

open Quod.Datum Demonstrandum.Source Demonstrandum.Opening OracleSpec OracleComp
open DemonstrandumTests.Layers
open DemonstrandumTests.Source.Follows.Layered (Heards)
open DemonstrandumTests.Source.Follows.Runs
  (values_hears values_reads layered_runs layered_accepts)

/-- `n` rounds heard, each the constant layer `value` with no salt, at the first position. -/
def copies (n value : Nat) : Heards Unsalted Payload :=
  List.replicate n ((), (fun _ => value), ⟨0, by decide⟩)

/-- The statement places no restriction on the claim. All zero layers work at every count. -/
theorem zeroLayers (n : Nat) (claim : Value) :
    ∃ path packet, (((names n).ideal Unsalted atPosition).hearing claim).advance path =
      some (.done packet) ∧
      ((names n).ideal Unsalted atPosition).accepts claim packet (.tuple []) := by
  have counted : (copies n 0).length = n := List.length_replicate
  obtain ⟨path, reached⟩ := layered_runs (Salt := Unsalted) atPosition reader
    values_hears values_reads claim (copies n 0) ⟨0, by decide⟩
  have accepts := layered_accepts (Salt := Unsalted) atPosition reader
    values_hears values_reads claim (.tuple []) (copies n 0) ⟨0, by decide⟩
  rw [counted] at reached accepts
  refine ⟨path, _, reached, accepts.mpr ⟨fun one among => ?_, rfl⟩⟩
  rw [List.eq_of_mem_replicate among, item]

/-- At every positive count the all-one layers lead to a reached refusal for every output. -/
theorem oneLayers (n : Nat) (claim : Value) :
    ∃ path packet, (((names (n + 1)).ideal Unsalted atPosition).hearing claim).advance path =
      some (.done packet) ∧
      ∀ output, ¬ ((names (n + 1)).ideal Unsalted atPosition).accepts claim packet output := by
  have counted : (copies (n + 1) 1).length = n + 1 := List.length_replicate
  obtain ⟨path, reached⟩ := layered_runs (Salt := Unsalted) atPosition reader
    values_hears values_reads claim (copies (n + 1) 1) ⟨0, by decide⟩
  have accepts := fun output => layered_accepts (Salt := Unsalted) atPosition reader
    values_hears values_reads claim output (copies (n + 1) 1) ⟨0, by decide⟩
  rw [counted] at reached accepts
  refine ⟨path, _, reached, fun output accepted => ?_⟩
  have first := ((accepts output).mp accepted).1 _ List.mem_cons_self
  rw [item] at first
  exact Nat.one_ne_zero first

variable {Digest : Type} (n : Nat) (claim : Value)

/-- At `n + 1` commitments an opening at the first place reads as nothing. -/
theorem early (pair : Nat × Layer) : readAt Digest (n + 1) claim [] (.inr pair) = none := by
  simp [readAt]

/-- At `n` commitments a digest after `n` chunks reads as nothing. -/
theorem late (before : List (Chunk Digest)) (filled : before.length = n) (digest : Digest) :
    readAt Digest n claim before (.inl digest) = none := by
  simp [readAt, filled]

/-- An actual path of the compiled verifier over the positional reader. -/
theorem wire_accepts [DecidableEq Digest] (fixed : QueryImpl (Layer →ₒ Digest) Id) :
    ∃ sent packet, (wire Digest n claim).advance sent = some (.done packet) ∧
      (((provider Digest).compile format (names n)).answered fixed).accepts claim packet
        (.tuple []) := by
  obtain ⟨_, _, reached, accepted⟩ := zeroLayers n claim
  exact realized n claim fixed reached accepted

end

section

open Quod.Datum Demonstrandum.Source Demonstrandum.Opening OracleSpec OracleComp
open DemonstrandumTests.Layers

variable {Digest : Type} [DecidableEq Digest] (n : Nat)

/-- **The compiled verifier refuses a forged opening**: answered by fixed functions, it accepts
no transcript among whose openings is one whose root is not the digest of its layer. -/
theorem wire_refuses (fixed : QueryImpl (Layer →ₒ Digest) Id) (claim : Value)
    (initial : Value × Handles OracleLabel (Root Digest)) (items : List (Offered Digest))
    (output answer : Value) (forged : Offered Digest) (member : forged ∈ items)
    (wrong : fixed forged.2.2.2.2 ≠ forged.2.1) :
    ¬ (((provider Digest).compile format (names n)).answered fixed).accepts claim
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

/-- The fixed function of two digests that answers every layer with the first. -/
def firstDigest : QueryImpl (Layer →ₒ Fin 2) Id := ⟨fun _ => 0⟩

/-- An opening of the zero layer at the first position under the second digest as its root. -/
def forgedZero : Offered (Fin 2) :=
  ⟨layerLabel, 1, positionAt ⟨0, by decide⟩,
    atPosition layerLabel (fun _ => 0) (positionAt ⟨0, by decide⟩), fun _ => 0⟩

/-- At two digests and the fixed function `firstDigest`, a path of the wire is accepted at the
empty tuple at every count and claim. -/
theorem accepted_first (claim : Value) :
    ∃ sent packet, (wire (Fin 2) n claim).advance sent = some (.done packet) ∧
      (((provider (Fin 2)).compile format (names n)).answered firstDigest).accepts claim packet
        (.tuple []) :=
  wire_accepts n claim firstDigest

/-- At the same values, a transcript that holds `forgedZero` is refused at every output. -/
theorem refused_forged (claim : Value) (initial : Value × Handles OracleLabel (Root (Fin 2)))
    (output answer : Value) (items : List (Offered (Fin 2))) :
    ¬ (((provider (Fin 2)).compile format (names n)).answered firstDigest).accepts claim
      (initial, output, forgedZero :: items) answer :=
  wire_refuses n firstDigest claim initial _ output answer forgedZero List.mem_cons_self
    (by change (0 : Fin 2) ≠ 1; decide)

end

section

open Quod.Datum Demonstrandum.Source Demonstrandum.Opening OracleSpec OracleComp
open DemonstrandumTests.Layers
open DemonstrandumTests.Source.Follows.Runs (values_hears)

/-- The condition on the layered output is exact, even when there are no layers. -/
theorem closes_iff (n : Nat) {Result : Type} (relation : Value → Result → Prop) :
    Closes ((names n).ideal Unsalted atPosition) relation ↔
      ∃ given, relation (.tuple []) given := by
  refine ⟨fun closed => ?_, closes atPosition reader n values_hears⟩
  obtain ⟨path, packet, reached, passed⟩ := zeroLayers n (.tuple [])
  exact closed _ path packet _ reached passed

/-- The relation that holds of no value. -/
def impossible (_ : Value) (_ : Unit) := False

/-- The source export can exist for an empty output relation. -/
def emptyPart (n : Nat) : PartEvidence n impossible impossible :=
  Export.ofAccepts (fun _ _ _ => ()) (fun _ _ _ _ _ _ _ bad => bad)

/-- The author's export of the ideal interaction at `n` rounds at the empty relations, from
`emptyPart`. -/
noncomputable def emptyExport (n : Nat) :
    Export ((names n).ideal Unsalted atPosition) impossible impossible :=
  author atPosition reader values_hears n (emptyPart n)

/-- At zero rounds acceptance does not close the empty relation. -/
theorem noClosure : ¬ Closes ((names 0).ideal Unsalted atPosition) impossible := by
  intro closed
  exact ((closes_iff 0 impossible).mp closed).elim fun _ bad => bad

/-- A minimal interaction that accepts immediately. -/
def point : Interaction Unit Unit (fun _ => Unit) Value Unit Value :=
  ⟨fun _ => .done (), fun _ _ _ => True⟩

/-- An export of `point` at the empty relations. -/
def pointExport : Export point impossible impossible :=
  Export.ofAccepts (fun _ _ _ => ()) (fun _ _ _ _ _ _ _ bad => bad)

/-- No backward maps and no error give a round-by-round record of `point` from the empty relation
to the relation that always holds. -/
theorem noPointAcceptance {Candidate : Type}
    (back : Backward Unit Unit (fun _ => Unit) Value Value Unit Unit Candidate)
    (error : Value → Path Unit Unit (fun _ => Unit) → ENNReal)
    (record : RoundByRound point impossible (fun _ (_ : Unit) => True) back error) : False := by
  obtain ⟨candidate, _, held⟩ := record.finish (.tuple []) [] () (.tuple []) () rfl trivial trivial
  obtain ⟨_, _, bad⟩ := record.start _ candidate held
  exact bad

/-- A label of a kind that is not in the vocabulary, at no sizes and no types. -/
def absent : OracleLabel := ⟨key% "absent", [], []⟩

/-- With an inhabited root at every label one cannot always use the raw payload family. -/
theorem noRawExtraction {Digest : Type} (digest : Digest)
    (extract : ∀ l, Root Digest l → QueryLog (Layer →ₒ Digest) → PayloadOf model l) : False :=
  Empty.elim (show Empty from extract absent digest [])

end

section

open Quod.Datum Demonstrandum.Source Demonstrandum.Opening OracleSpec OracleComp
open scoped Classical

/-- A wiring check. Every claim witnesses itself. -/
def self (claim witness : Value) : Prop := witness = claim

/-- The output relation that holds of the empty tuple alone. -/
def result (output : Value) (_ : Unit) : Prop := output = .tuple []

/-- Every claim is valid at `self`. -/
theorem valid_self (claim : Value) : valid self claim := ⟨claim, rfl⟩

/-- Evidence for the layered part at `n` rounds at `self` and `result`: every claim is its own
witness, with no error. -/
def identityEvidence (n : Nat) : PartEvidence n self result :=
  Export.ofAccepts (fun claim _ _ => claim.1) (fun _ _ _ _ _ _ _ _ => rfl)

variable (Digest : Type) [DecidableEq Digest] [Fintype Digest] [SampleableType Digest]
  (n : Nat) (key : Key)

/-- At an arbitrary count no proof arguments remain. The validity predicate is universal. -/
noncomputable def identityRoute : Route (source Digest n key (valid self)) [] :=
  deployed Digest n key (identityEvidence n) ⟨(), rfl⟩ 0 (fun _ _ => le_rfl)

/-- The ratio of `drawing` is `(17 / 16) ^ 2`. -/
theorem ratio : drawing.ratio = (17 / 16 : ENNReal) ^ 2 := by
  change slotRatio 1 ^ 2 = _
  rw [slotRatio_one]

omit [DecidableEq Digest] [SampleableType Digest] in
/-- Expansion retaining the exact test on the key, even when it is the declaration key. -/
theorem loss_eq (largest : ENNReal) (budget : Budget) :
    loss Digest n key largest budget =
      let added := budget cells * (n + n)
      let asked := budget key + (if key = CommitmentPackage.declared then added else 0) + n
      let noted := budget CommitmentPackage.declared + added + n
      ((budget cells + (n + n + 1) + (n - 1 + 1) : Nat) : ENNReal) *
        ((17 / 16) ^ 2 * largest) +
      ((asked * (asked + noted) : Nat) : ENNReal) / Fintype.card Digest := by
  simp only [loss, extractingIdealCounts, ite_true, blockCount, ratio, Opening.Hash.loss,
    CommitmentPackage.extractionCounts, Nat.one_mul]

/-- **The layered deployment is bounded at written values**: at two digests, two rounds and the
key of the declarations, with the evidence that every claim witnesses itself, the source game
over the wire is bounded by the loss at no error of the part. -/
theorem identity_bounded :
    (source (Fin 2) 2 CommitmentPackage.declared (valid self)).bounded
      (loss (Fin 2) 2 CommitmentPackage.declared 0) :=
  deployed_bound (Fin 2) 2 CommitmentPackage.declared (identityEvidence 2) ⟨(), rfl⟩ 0
    (fun _ _ => le_rfl)

/-- At the same values the loss is the hash's alone: with the declarations' count
`d = budget declared + budget cells * 4 + 2`, it is `d * (d + d) / 2`. -/
theorem identity_loss (budget : Budget) :
    loss (Fin 2) 2 CommitmentPackage.declared 0 budget =
      (((budget CommitmentPackage.declared + budget cells * 4 + 2) *
        ((budget CommitmentPackage.declared + budget cells * 4 + 2) +
          (budget CommitmentPackage.declared + budget cells * 4 + 2)) : Nat) : ENNReal) / 2 := by
  rw [loss_eq]
  simp

end

end DemonstrandumTests.Source.Opening.Deployed

end
