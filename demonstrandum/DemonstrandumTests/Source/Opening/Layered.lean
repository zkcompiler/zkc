module

public import DemonstrandumTests.Source.Follows.Runs
public import Demonstrandum.Source.Opening
public import Demonstrandum.Theory.Opening.HashOpenings
public import Demonstrandum.Bridge.World.Coins
import DemonstrandumTests.Support.KernelRfl
/-!
The loop of committed rounds of `DemonstrandumTests.Layers`, deployed over a flat hash. At a count
`n` of rounds the hearing at names hears at most `n` values (`heard`), has at most `blockCount n`
blocks (`rawBlocks`, and `idealBlocks` for the ideal hearing), and draws at most two coins in each
block (`slots`). Each bound is the tally of the checked description at `n` (`checked`, `messages`,
`blocks`, `finalSlots`).

The decision asks one query in each round (`decisionCost`), so at a tariff of one for each opening
the interaction at names is bounded at `n` queries and `n` of work (`bounded`). The same count gives
one query for the call whose claim is a handle (`callCost`, `callBounded`) and `2 * n + 1` for the
loop of folds (`foldsCost`, `foldsBounded`).

The provider is the flat hash over the layer of naturals (`flat`, `provider`), at the interpretation
of the source runs (`model`), whose one admitted label is the layer's (`onlyLayer`) and is read by
the interpretation's reader (`atPosition`). The flat prover's openings pass the provider's check
(`opens`), the provider extracts at every label (`extracts`), and its game is bounded by the loss of
the hash at weight one (`providerBound`, `certificate`).

The wire carries chunks (`Chunk`): the first `n` read as commitments and the rest as openings
(`readAt`), one to one at each place (`injective`), so the hearing of chunks (`wire`) reads the
compiled hearing by position (`positional`). The compiled hearing keeps the bounds of the hearing at
names, with `n` more values for the openings (`resources`), and the provider's transfer routes the
game over the wire to the ideal game and the provider's game (`transfer`).

The author's part is the layered part of `DemonstrandumTests.Source.Follows.Layered`: the ideal
interaction is inside it (`inside`), its acceptance closes every output relation that holds of the
empty tuple (`closes`), and evidence for the part is an export of the ideal interaction with the
same error (`author`, `author_error`). The deployment joins these into a route from the game over
the wire to no target (`deployed`), whose error at every budget is `loss` (`deployed_error`), so the
game over the wire is bounded by `loss` (`deployed_bound`).
-/

@[expose] public section

namespace DemonstrandumTests.Source.Opening.Layered

open Demonstrandum

section

open Quod.Datum Demonstrandum.Source OracleSpec OracleComp

open DemonstrandumTests.Layers DemonstrandumTests.Source.Follows.Layered

variable {I : Interpretation vocabulary} {Plain : Type}
  (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))

/-- The linked layered description is checked at the vocabulary. -/
theorem checked : layeredLinked.checked vocabulary = true := by decide +kernel

/-- The tally of the values heard over the linked layered description at `n` rounds goes from zero
to `n`. -/
theorem messages (n : Nat) : layeredLinked.tally heardTally [n] 0 = some n := by
  rw [layeredLinked, ResolvedDescription.tally_of_view heardTally
    (show layered.view layered.signature.verifiers = .ok layeredView from layered_view)
    ⟨Nat.zero_le _, rfl⟩]
  simpa [layeredView, LocalBlock.steps, Local.tallies, Local.tally, Size.at?,
    Size.wellScoped_parameter, Size.eval_parameter, heardTally] using
    foldlM_along (fold := fun before _ => some (before + 1)) id (fun _ => rfl) n

/-- At `n` rounds the hearing at names of the layered export hears at most `n` values, those that
fail to decode included. -/
theorem heard (n : Nat) (claim : Val I.carrier) :
    ((layeredExport.names I read [n]).hearing claim).heardAtMost n :=
  (names_tells (heardTally_tells read n) layeredExport checked [n] claim 0 n (messages n)
    ⟨le_rfl, trivial⟩ (fun _ => ⟨le_rfl, trivial⟩)).2

/-- The final draw continues the open block. With no layer it opens the only block. -/
theorem blocks (n : Nat) :
    layeredLinked.tally blockTally [n] (0, false) = some (n - 1, true) := by
  have loop := foldlM_along
    (fold := fun (s : Nat × Bool) _ => some (if s.2 then s.1 + 1 else s.1, true))
    (fun n => (n - 1, decide (0 < n))) (by intro n; cases n <;> rfl) n
  simp at loop
  rw [layeredLinked, ResolvedDescription.tally_of_view blockTally
    (show layered.view layered.signature.verifiers = .ok layeredView from layered_view)
    ⟨Nat.zero_le _, rfl⟩]
  simp [layeredView, LocalBlock.steps, Local.tallies, Local.tally, Size.at?,
    Size.wellScoped_parameter, Size.eval_parameter, blockTally, loop]

/-- The bound of the blocks at `n` rounds: `n` at a positive count, and one at no round. -/
abbrev blockCount (n : Nat) := n - 1 + 1

/-- At `n` rounds and every claim the hearing at names has at most `blockCount n` blocks. -/
theorem rawBlocks (n : Nat) (claim : Val I.carrier) :
    ((layeredExport.names I read [n]).hearing claim).blocksAtMost (blockCount n) := by
  have root := names_tells (blockTally_tells read (blockCount n)) layeredExport checked [n]
    claim (0, false) (n - 1, true) (blocks n) ⟨le_rfl, by simp [Hearing.blocksInside]⟩
      (fun _ => ⟨le_rfl, by simp [Hearing.blocksInside]⟩)
  exact root.2

/-- At `n` rounds and every claim the ideal hearing at names, at any commitments and any reading of
the payloads, has at most `blockCount n` blocks. -/
theorem idealBlocks {Com Payload : OracleLabel → Type}
    (payloads : (l : OracleLabel) → Payload l → QueryPosition I l → AnswerOf I l)
    (n : Nat) (claim : Val I.carrier) :
    (((layeredExport.names I read [n]).ideal Com payloads).hearing claim).blocksAtMost
      (blockCount n) := by
  have h := rawBlocks read n claim
  generalize layeredExport.names I read [n] = names at h ⊢
  exact (Demonstrandum.Opening.blocks_positioned (names.hearing claim)
    ([] : Handles OracleLabel (Salted Com Payload))).1 h

/-- The demand of coins: positions alone, and the last block has a second coin exactly when the
loop is nonempty. -/
theorem finalSlots (n : Nat) :
    layeredLinked.tally demandTally [n] {} =
      some { opened := min n 1 + 1, widest := min n 1 + 1, types := [.bounded length] } := by
  have loop := foldlM_along
    (fold := fun (before : Demand) (_ : Nat) => some
      { opened := 1, widest := max before.widest 1,
        types := if ∃ type ∈ before.types, type.same (.bounded length) = true then before.types
          else before.types ++ [.bounded length] })
    (fun round => if round = 0 then {} else ⟨1, 1, [.bounded length]⟩)
    (fun round => by cases round <;> simp [GroundTy.same_self]) n
  simp only [ite_true] at loop
  have place : ∀ ns fs is, position.eval ns fs is = .bounded length := fun _ _ _ => rfl
  rw [layeredLinked, ResolvedDescription.tally_of_view demandTally
    (show layered.view layered.signature.verifiers = .ok layeredView from layered_view)
    ⟨Nat.zero_le _, rfl⟩]
  simp only [layeredView, LocalBlock.steps, Local.tallies, Local.tally, Size.at?,
    Size.wellScoped_parameter, Size.eval_parameter, demandTally, Demand.draw, Demand.draws,
    place]
  simp [loop]
  cases n <;> simp [GroundTy.same_self]

/-- At a test of coin types that passes the bounded type of a position, the hearing at names at `n`
rounds and every claim permits at most two coins in each block, each of a type that passes it. -/
theorem slots (ok : GroundTy → Bool) (supported : ok (.bounded length) = true)
    (n : Nat) (claim : Val I.carrier) :
    ((layeredExport.names I read [n]).hearing claim).permitsWithin
      (fun t => ok t.val = true) 2 2 :=
  have within : (min n 1 + 1 ≤ 2 ∧ ∀ type ∈ [GroundTy.bounded length], ok type = true) :=
    ⟨by omega, fun _ member => List.mem_singleton.mp member ▸ supported⟩
  (names_tells (demandTally_tells read ok 2) layeredExport checked [n] claim {} _
    (finalSlots n) ⟨within, trivial⟩ (fun _ => ⟨within, trivial⟩)).2

end

section

open Quod.Datum Demonstrandum.Source Demonstrandum.Opening DemonstrandumTests.Layers

/-- A flat opening uses one verification query. -/
def tariff (_ : OracleLabel) := 1

/-- Count every operation in one counter. Primitive functions have separate counters. -/
def price : Performing := fun _ _ => Cost.one (.operation query)

/-- The program of the linked layered description that decides. -/
def code : Resolved :=
  (layeredLinked.program? vocabulary .decide).get (by decide +kernel)

/-- The program of the exported layered description that decides is `code`. -/
theorem projected : layeredExport.description.program? vocabulary .decide = some code :=
  (Option.some_get _).symm

/-- A count of zero in each round sums to zero over `n` rounds. -/
theorem nonePerRound (n : Nat) : overRounds (fun _ => 0) n = 0 := by
  induction n <;> simp_all [overRounds]

/-- A count of one in each round sums to `n` over `n` rounds. -/
theorem onePerRound (n : Nat) : overRounds (fun _ => 1) n = n := by
  induction n <;> simp_all [overRounds]

/-- The decision traverses the transcript without querying. It then checks
the layers, calling a slot whose loop asks once in each round. -/
theorem decisionCost (n : Nat) : costIn code price [n] (.operation query) = n := by
  let size := fun m => (Size.parameter 0).eval [m] []
  calc
    _ = 0 + (0 + (overRounds (fun _ => 0) (size n) +
        (0 + (0 + (0 + overRounds (fun _ => 1) (size (size n))))))) := by kernel_rfl
    _ = n := by simp [nonePerRound, onePerRound, size, Size.eval_parameter, List.getD]

/-- At every interpretation and reader and at `n` rounds the interaction at names is bounded at
`tariff`, `n` queries and `n` of work. -/
theorem bounded {I : Interpretation vocabulary} {Plain : Type}
    (read : Reader I (Heard Plain OracleLabel (Name OracleLabel))) (n : Nat) :
    Bounded (layeredExport.names I read [n]) tariff n n :=
  bounded_of_cost read layeredExport [n] projected
    (fun _ _ _ => ⟨le_rfl, le_rfl⟩) (decisionCost n).le (decisionCost n).le

end

section

open Quod.Datum Demonstrandum.Source Demonstrandum.Opening DemonstrandumTests.Layers

variable {I : Interpretation vocabulary} {Plain : Type}
  (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))

/-- The program of the linked caller that decides. -/
def callCode : Resolved :=
  (callerLinked.program? vocabulary .decide).get (by decide +kernel)

/-- The program of the exported caller that decides is `callCode`. -/
theorem callProjected : callerExport.description.program? vocabulary .decide = some callCode :=
  (Option.some_get _).symm

/-- The decision of the caller asks one query. -/
theorem callCost : costIn callCode price [] (.operation query) = 1 := by kernel_rfl

/-- The interaction at names of the caller is bounded at `tariff`, one query and one of work. -/
theorem callBounded : Bounded (callerExport.names I read []) tariff 1 1 :=
  bounded_of_cost read callerExport [] callProjected
    (fun _ _ _ => ⟨le_rfl, le_rfl⟩) callCost.le callCost.le

/-- The program of the linked loop of folds that decides. -/
def foldsCode : Resolved :=
  (foldsLinked.program? vocabulary .decide).get (by decide +kernel)

/-- The program of the exported loop of folds that decides is `foldsCode`. -/
theorem foldsProjected : foldsExport.description.program? vocabulary .decide = some foldsCode :=
  (Option.some_get _).symm

/-- A count of two in each round sums to `2 * n` over `n` rounds. -/
theorem twoPerRound (n : Nat) : overRounds (fun _ => 2) n = 2 * n := by
  induction n <;> simp_all [overRounds, Nat.mul_succ]

/-- Two occurrences per fold, then a single occurrence in the final probe. -/
theorem foldsCost (n : Nat) : costIn foldsCode price [n] (.operation query) = 2 * n + 1 := by
  let size := (Size.parameter 0).eval [n] []
  calc
    _ = 0 + (0 + (0 + (overRounds (fun _ => 2) size + 1))) := by kernel_rfl
    _ = 2 * n + 1 := by simp [twoPerRound, size, Size.eval_parameter, List.getD]

/-- At `n` rounds the interaction at names of the loop of folds is bounded at `tariff`, `2 * n + 1`
queries and `2 * n + 1` of work. -/
theorem foldsBounded (n : Nat) :
    Bounded (foldsExport.names I read [n]) tariff (2 * n + 1) (2 * n + 1) :=
  bounded_of_cost read foldsExport [n] foldsProjected
    (fun _ _ _ => ⟨le_rfl, le_rfl⟩) (foldsCost n).le (foldsCost n).le

end

section

open Quod.Datum Demonstrandum.Source Demonstrandum.Opening DemonstrandumTests.Layers
open OracleSpec OracleComp
open scoped Classical

/-- The interpretation of the source runs, at no primitive type of its own. -/
abbrev model := DemonstrandumTests.Source.Follows.Runs.plain
/-- The reader of values of the source runs. -/
abbrev reader := DemonstrandumTests.Source.Follows.Runs.values
/-- A value of `model`. -/
abbrev Value := Val model.carrier
/-- A layer: a natural at each of the `length` positions. -/
abbrev Layer := Fin length → Nat
/-- The payload at every label: a layer. -/
abbrev Payload (_ : OracleLabel) := Layer
/-- The commitment at every label: a digest. -/
abbrev Root (Digest : Type) (_ : OracleLabel) := Digest

/-- An uninterpreted label need not have an inhabitant of its source payload type.
Every label still has a vector for extraction. Every admitted query is a layer query. -/
theorem onlyLayer (l : OracleLabel) (ok : l.admitted vocabulary = true) : l = layerLabel := by
  rcases l with ⟨kind, sizes, types⟩
  by_cases same : layer.key = kind
  · subst kind
    change admits vocabulary (layer.operation .query) sizes types = true at ok
    have good := readable_of_admits (kind := layer) ok
    obtain rfl := List.length_eq_zero_iff.mp (show sizes.length = 0 from good.count)
    obtain rfl := List.length_eq_zero_iff.mp (show types.length = 0 from good.length)
    rfl
  · simp [OracleLabel.admitted, Vocabulary.kind?, vocabulary, same] at ok

/-- At any usable position the provider uses the interpretation's reader. -/
def atPosition (l : OracleLabel) (data : Payload l) (p : QueryPosition model l) :
    AnswerOf model l := by
  obtain rfl := onlyLayer l p.property
  exact model.read layerLabel data p

/-- At the layer label `atPosition` is the reading of `model`. -/
theorem atLayer (data : Layer) (p : QueryPosition model layerLabel) :
    atPosition layerLabel data p = model.read layerLabel data p := rfl

/-- The answer of a layer at the position of a place is the layer's natural there. -/
theorem item (data : Layer) (p : Fin length) :
    answerNat (atPosition layerLabel data (positionAt p)) = data p := by kernel_rfl

/-- The same plain type used by the source test also carries one answer and
one opening. The query itself determines the label of the decoder. -/
def format : Demonstrandum.Opening.Format Value (AnswerOf model) Payload where
  write l pair := .tuple [encode model.carrier (l.answer vocabulary) pair.1,
    encode model.carrier (layerLabel.payload vocabulary) pair.2]
  read l
    | .tuple [answer, data] => do
      let reply ← decode model.carrier (l.answer vocabulary) answer
      let layer ← decode model.carrier (layerLabel.payload vocabulary) data
      pure (reply, layer)
    | _ => none
  roundtrip := by
    rintro l ⟨answer, data⟩
    have back := decode_encode model.carrier (layerLabel.payload vocabulary) data
    simp only [back, decode_encode]
    rfl

/-- The sampling of the primitive coin types of `model`, each of one value. -/
def sampling : Sampling model := ⟨fun _ _ => inferInstanceAs (SampleableType Unit)⟩

/-- The uniform sampler of every coin type of `model`, from `sampling`. -/
scoped instance sampled (t : CoinTypeOf vocabulary) : SampleableType (CoinOf model t) :=
  sampling.uniform t

/-- Two byte slots per block, including the final pair of positions. -/
noncomputable def drawing := slotDrawing model 1 2

/-- A layer encoded and decoded as itself. -/
def encoding : Encoding Payload Layer := ⟨fun _ data => data, fun _ data => data, fun _ _ => rfl⟩

variable (Digest : Type) [DecidableEq Digest]

/-- The flat hash over layers at a type of digests, reading a payload by `atPosition`. -/
noncomputable def flat : Demonstrandum.Opening.Hash Layer Digest Payload (QueryPosition model)
    (AnswerOf model) Payload :=
  Flat.hash Digest encoding atPosition

/-- The rules of the flat hash. -/
noncomputable def provider := (flat Digest).rules

/-- At every label the provider extracts by the extraction of the flat hash. -/
theorem extracts (l : OracleLabel) :
    (provider Digest).holding l = .extracts ((flat Digest).extract l) := rfl

/-- The openings of the flat prover pass the check of the provider. -/
theorem opens : Opens (provider Digest) (Flat.prover Digest encoding) :=
  Flat.opens Digest encoding atPosition

variable [Fintype Digest] [SampleableType Digest] (key : Key) (n : Nat)

/-- The game of the provider at `tariff`, `n` queries and `n` of work, under the random oracle from
layers to digests, from no state, with every query of the hash counted at `key`. -/
noncomputable def providerGame :=
  (provider Digest).game tariff n n (Layer →ₒ Digest).randomOracle ∅ (Hashed.classes Layer key)

/-- The game of the provider is bounded by the loss of the hash at weight one, `n` queries and `n`
of work. -/
theorem providerBound :
    (providerGame Digest key n).bounded (Opening.Hash.loss Digest key 1 n n) :=
  (flat Digest).bounded (Flat.sound Digest encoding atPosition) key n n

/-- The certificate of the game of the provider: no problems, by `providerBound`. -/
noncomputable def certificate : Certificate (providerGame Digest key n) :=
  ⟨[], Route.ofBounded (providerBound Digest key n)⟩

end

section

open Quod.Datum Demonstrandum.Source Demonstrandum.Opening DemonstrandumTests.Layers OracleSpec
open OracleComp
open scoped Classical

/-- The interaction at names of the layered description at `n` rounds, at `model` and `reader`. -/
abbrev names (n : Nat) := layeredExport.names model reader [n]

/-- A chunk carries a digest or a claimed natural with the opened vector.
An opening gives no label, name or position. -/
abbrev Chunk (Digest : Type) := Digest ⊕ (Nat × Layer)

variable (Digest : Type) (n : Nat)

/-- The reader of chunks at `n` commitments: before `n` chunks a digest reads as a commitment of the
layer label and an opening as nothing; from there on an opening reads as the plain value that
`format` writes of it, and a digest as nothing. -/
def readAt (_ : Value) (before : List (Chunk Digest)) :
    Chunk Digest → Option (Heard Value OracleLabel (Root Digest))
  | .inl d => if before.length < n then some (.oracle layerLabel d) else none
  | .inr pair => if before.length < n then none else some (.plain (format.write layerLabel pair))

/-- Two chunks that `readAt` reads as one message at one place are equal. -/
theorem injective (claim : Value) (before : List (Chunk Digest)) (x y : Chunk Digest)
    (message : Heard Value OracleLabel (Root Digest))
    (a : readAt Digest n claim before x = some message)
    (b : readAt Digest n claim before y = some message) : x = y := by
  have unique : Function.Injective (format.write layerLabel) := by
    intro x y eq
    exact Option.some.inj ((format.roundtrip layerLabel x).symm.trans
      ((congrArg (format.read layerLabel) eq).trans (format.roundtrip layerLabel y)))
  cases x <;> cases y <;> by_cases early : before.length < n <;>
    simp [readAt, early] at a b
  · exact congrArg Sum.inl (eq_of_heq (Heard.oracle.inj (a.trans b.symm)).2)
  · exact congrArg Sum.inr (unique (Heard.plain.inj (a.trans b.symm)))

/-- A typed line. Its cell address retains the claim and the entire prefix. -/
def line : Line Value (Chunk Digest) (Value × List (Chunk Digest)) :=
  ⟨id, some, fun _ => rfl, by intros; simp_all⟩

variable [DecidableEq Digest]

/-- The hearing of chunks at a claim: the compiled hearing of the provider at `n` rounds, through
`readAt` from no chunk. -/
noncomputable def wire (claim : Value) :=
  Hearing.through (readAt Digest n claim) []
    (((provider Digest).compile format (names n)).hearing claim)

/-- The wire reads the compiled hearing by position, by `readAt` and `injective`. -/
noncomputable def positional :
    PositionalReading (wire Digest n) ((provider Digest).compile format (names n)).hearing :=
  .ofReader _ (readAt Digest n) (injective Digest n)

/-- At every claim the compiled hearing hears at most `n + n` values, has at most `blockCount n`
blocks, and permits at most two coins in each block, each of a type that a slot of width one
supports. -/
theorem resources (claim : Value) :
    let h := ((provider Digest).compile format (names n)).hearing claim
    h.heardAtMost (n + n) ∧ h.blocksAtMost (blockCount n) ∧
      h.permitsWithin (fun type => slotSupports model 1 type = true) 2 2 :=
  (provider Digest).resources format (names n) n (blockCount n) 2 n n tariff
    (fun type => slotSupports model 1 type = true) claim (heard reader n claim)
    (rawBlocks reader n claim)
    (slots reader (coinReduces model.ranks.sizes 1) (by decide +kernel) n claim)
    (bounded reader n)

variable [Fintype Digest] [SampleableType Digest] (key : Key) (valid : Value → Prop)

/-- The ideal game of the interaction at names at `n` rounds, with digests as commitments, reading
the payloads by `atPosition`, at the claims that are `valid`. -/
noncomputable def ideal :=
  (names n).idealGame (Root Digest) atPosition drawing valid

/-- The game over the wire of the provider's rules at `n` rounds, under the random oracle from
layers to digests, from no state, with every query of the hash counted at `key`, at the claims that
are `valid`, over `line`. -/
noncomputable def source :=
  (provider Digest).overWire drawing (Layer →ₒ Digest).randomOracle ∅ (Hashed.classes Layer key)
    valid (wire Digest n) (line Digest)

/-- The provider's transfer of the game over the wire to the ideal game at the names and to the
provider's game, at `n` rounds. -/
noncomputable def transfer :
    Route (source Digest n key valid) [ideal Digest n valid, providerGame Digest key n] :=
  (provider Digest).transfer format (names n) drawing (Layer →ₒ Digest).randomOracle ∅
    (Hashed.classes Layer key) valid (flat Digest).extract tariff n n n
    (wire Digest n) (line Digest) (positional Digest n) (extracts Digest)
    (heard reader n) (bounded reader n)

end

section

open Quod.Datum Demonstrandum.Source DemonstrandumTests.Layers
open DemonstrandumTests.Source.Follows.Layered

variable {I : Interpretation vocabulary} {Plain : Type} {Payload Salt : OracleLabel → Type}
  (payloads : (l : OracleLabel) → Payload l → QueryPosition I l → AnswerOf I l)
  (read : Reader I (Heard Plain OracleLabel (Name OracleLabel)))
  (handles : HearsHandles read) (n : Nat)

/-- The ideal interaction at the names of the layered export is inside the layered part,
observed at its next state and read in the frame that starts each claim at the empty table and
gives the decision's output. -/
theorem inside (handles : HearsHandles read) :
    ((layeredExport.names I read [n]).ideal Salt payloads).Inside
      (((layeredPart (Salt := Salt) payloads read n).observed (layeredNext n)
        fun after => after.2.1).inFrame (fun claim => (claim, [])) fun _ _ output => output) := by
  refine Exported.ideal_inside Salt read payloads fun claim => ?_
  refine (layered_root (Salt := Salt) payloads read handles n (claim, [])).weaken ?_
  rintro packet transcript ⟨_, judged⟩ output accepted
  have result := (Exported.detailedAt_accepts (read := read) (exported := layeredExport)
    (sizes := [n]) (claim := (claim, [])) (packet := packet) (output := output)
    (keeping := payloadsHeard Plain Salt payloads) judged).mp accepted
  exact ⟨result.1, by rw [result.2]⟩

variable {Witness Given : Type} {relationIn : Val I.carrier → Witness → Prop}
  {relationOut : Val I.carrier → Given → Prop}

/-- It suffices to exhibit one output witness for the empty tuple. -/
theorem closes (handles : HearsHandles read) (empty : ∃ given, relationOut (.tuple []) given) :
    Closes ((layeredExport.names I read [n]).ideal Salt payloads) relationOut := by
  intro claim path packet output reached accepted
  obtain ⟨_, _, _, _, decided⟩ :=
    layered_ideal (Salt := Salt) payloads read handles n claim reached
  rw [((decided output).mp accepted).2]
  exact empty

variable [∀ type, SampleableType (CoinOf I type)]
  (evidence : Export (layeredPart (Salt := Unsalted) payloads read n)
    (fun claim => relationIn claim.1) (fun after => relationOut after.2.1))

/-- The only evidence from the author is at the actual test part. -/
noncomputable def author :
    Export ((layeredExport.names I read [n]).ideal Unsalted payloads) relationIn relationOut :=
  Exported.idealExport Unsalted read payloads (next := layeredNext n)
    (gives := fun after => after.2.1) evidence (inside payloads read n handles)

/-- The error of `author` at a claim and a path is the error of the part's evidence at the claim
with the empty table and the path. -/
theorem author_error (handles : HearsHandles read) (claim path) :
    (author payloads read handles n evidence).error claim path =
      evidence.error (claim, []) path :=
  rfl

end

section

open Quod.Datum Demonstrandum.Source Demonstrandum.Opening OracleSpec OracleComp
open DemonstrandumTests.Layers DemonstrandumTests.Source.Follows.Layered
open DemonstrandumTests.Source.Follows.Runs (values_hears)
open scoped Classical

variable (Digest : Type) [DecidableEq Digest] [Fintype Digest] [SampleableType Digest]
  (n : Nat) (key : Key)
  {Witness Given : Type} {relationIn : Value → Witness → Prop} {relationOut : Value → Given → Prop}

/-- Evidence for the layered part at `n` rounds: at `relationIn` of the value of the claim, and at
`relationOut` of the output. -/
abbrev PartEvidence (n : Nat) (relationIn : Value → Witness → Prop)
    (relationOut : Value → Given → Prop) :=
  Export (layeredPart (Salt := Unsalted) atPosition reader n)
    (fun claim => relationIn claim.1) (fun after => relationOut after.2.1)

/-- A claim is valid where some witness is in `relationIn` with it. -/
abbrev valid (relationIn : Value → Witness → Prop) (claim : Value) :=
  ∃ witness, relationIn claim witness

variable (evidence : PartEvidence n relationIn relationOut)
  (empty : ∃ given, relationOut (.tuple []) given)
  (largest : ENNReal) (below : ∀ claim path, evidence.error (claim, []) path ≤ largest)

/-- Apply the generic step to the actual exported description, at any number of rounds.
Only the author's part evidence, the output witness and its error cap are arguments. -/
noncomputable def deployed : Route (source Digest n key (valid relationIn)) [] :=
  deployDescription (description := layeredExport) (hears := reader) (sizes := [n])
    (provider Digest) drawing (author atPosition reader values_hears n evidence)
    (closes atPosition reader n values_hears empty) (blockCount n)
    (idealBlocks reader atPosition n) largest below format
    (Layer →ₒ Digest).randomOracle ∅ (Hashed.classes Layer key) (flat Digest).extract tariff
    n n n (wire Digest n) (line Digest) (positional Digest n) (extracts Digest)
    (heard reader n) (bounded reader n) (certificate Digest key n)

omit [Fintype Digest] in
/-- The counts of the two target players of `transfer` at a budget: those of the ideal extracting
player and of the commitment's extraction, at `n + n`. -/
theorem counts (validity : Value → Prop) (budget : Budget) :
    (transfer Digest n key validity).constructions.counts budget =
      [extractingIdealCounts (n + n) budget,
       CommitmentPackage.extractionCounts (n + n) budget] := rfl

/-- The full loss, including the additional cells and declaration budget.
The hash key is allowed to coincide with another cost key. -/
noncomputable def loss (Digest : Type) [Fintype Digest] (n : Nat) (key : Key)
    (largest : ENNReal) (budget : Budget) : ENNReal :=
  (((extractingIdealCounts (n + n) budget cells + blockCount n : Nat) : ENNReal) *
    (drawing.ratio * largest)) +
  Opening.Hash.loss Digest key 1 n n (CommitmentPackage.extractionCounts (n + n) budget)

include evidence empty below in
/-- The error of `deployed` at every budget is `loss` at that budget. -/
theorem deployed_error (budget : Budget) :
    (deployed Digest n key evidence empty largest below).error budget [] =
      loss Digest n key largest budget := by
  let a := ((extractingIdealCounts (n + n) budget cells + blockCount n : Nat) : ENNReal) *
    (drawing.ratio * largest)
  let b :=
    Opening.Hash.loss Digest key 1 n n (CommitmentPackage.extractionCounts (n + n) budget)
  change [a, b].sum = a + b
  simp

include evidence empty below in
/-- The game over the wire at the claims that have a witness is bounded by `loss` at `largest`. -/
theorem deployed_bound :
    (source Digest n key (valid relationIn)).bounded (loss Digest n key largest) := by
  intro budget player held
  exact ((deployed Digest n key evidence empty largest below).bounded budget player held).trans_eq
    (deployed_error Digest n key evidence empty largest below budget)

end

end DemonstrandumTests.Source.Opening.Layered

end
