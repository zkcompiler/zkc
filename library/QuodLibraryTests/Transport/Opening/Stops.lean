module

public import Quod.Datum.Check.Total
public import QuodLibraryTests.Transport.Opening.InHandAccepts
public import QuodLibraryTests.Transport.Opening.OwnHandles

/-! Code that stops, in the two wrappers in hand at the tree.

A hearer that stops before it hears (`hearer`), and a decision that stops after its query is
answered (`decision`). The wrappers in hand around each are checked code, and the check of totality
(`Resolved.stopFree`) refuses them.

**Run.** The verifier around the hearer asks nothing: it ends with a stop at every proof that is
frames end to end, and rejects the others before the hearer runs. The verifier around the decision
checks the occurrence at the query, before the decision has its answer: at a right opening it ends
with a stop after the three hashes of the path, and at a wrong one it rejects after them, as the
verifier around a decision that returns does. The sender around the decision gives no bytes: it runs
the decision to find what to open.

**Under the law of the verifier's side** (`hearer_reads`, `decision_reads`, by `reads_of_inHand`).
The law compares acceptances, and a stop is none. On its right side a stop is no acceptance either:
the hearing of wire messages of the hearer that stops is a rejection (`hearer_wire`), and the ideal
decision that stops gives no value (`gives_nothing`).

**Control at the law of the honest run.** At the decision that stops, the premise `passes` of
`accepts_of_inHand` fails, at every vector, tape, table and choice of the coins (`fails`), and so
does the conclusion: from full caches the honest run is a refusal with certainty (`refused`,
`unaccepted`). -/

namespace QuodLibraryTests.Transport.Opening.Stops

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt transcriptAt vectorHandle
  vectorUse runNoted)
open QuodLibraryTests.FixedRun (linesOf namesOf)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.OwnHandles (program position)
open QuodLibraryTests.Transport.Opening.Refused (served)
open QuodLibraryTests.Commitment.Premises
open QuodLibraryTests.Commitment.Premises.Tree
open QuodLibraryTests.Commitment.Premises.Finite (Submitted LC)
open QuodLibraryTests.Commitment.Premises.Finite.Exact (fixedLine hashes)
open scoped Classical

@[expose] public section

/-! ## The programs and the wrappers around them -/

/-- A hearer that stops before it hears. -/
def hearer : Resolved :=
  program [] [Core.unit] (transcriptAt 3) [Core.coin.key, .ofKind vectorUse .receive] [
    .exit .stop,
    .op vectorHandle (.ofKind vectorUse .receive) ⟨[], []⟩ [],
    .op position Core.coin.key ⟨[], [position]⟩ [],
    .compute (transcriptAt 3) (.tuple [1, 0])]

/-- A decision that asks the vector at the position drawn, and then stops. -/
def decision : Resolved :=
  program [] [Core.unit, transcriptAt 3] Core.unit [.ofKind vectorUse .query] [
    .compute vectorHandle (.project 0 0),
    .compute position (.project 1 1),
    .op .nat (.ofKind vectorUse .query) ⟨[], []⟩ [1, 0],
    .exit .stop,
    .compute Core.unit (.tuple [])]

/-- The verifier in hand at the tree, around a hearer and a decision. -/
def verifierOf (hearer decision : Resolved) : Resolved :=
  verifierInHand (jointAt 3) Run.uses Run.root 0 1 1 hearer decision reader 0 verifierTypes

/-- The sender in hand at the tree, around the stage's speaking group and a decision. -/
def senderOf (decision : Resolved) : Resolved :=
  senderInHand (jointAt 3) Run.uses [] Run.root 0 1 1 (speakerAt 3) decision reader 0 []
    senderTypes

/-- The wrappers in hand around the code that stops: the verifier around the hearer, and the
verifier and the sender around the decision. -/
def stopping : List Resolved :=
  [verifierOf hearer (decisionAt 3 1), verifierOf (hearerAt 3) decision, senderOf decision]

-- They are checked code, and the check of totality refuses each. It passes the two around the
-- decision that returns after the same query.
example : stopping.map (·.checked (jointAt 3)) = List.replicate 3 true ∧
    stopping.map Resolved.stopFree = List.replicate 3 false := by decide +kernel
example : [verifierOf (hearerAt 3) (decisionAt 3 1), senderOf (decisionAt 3 1)].map
    Resolved.stopFree = [true, true] := by decide +kernel

/-! ## Run -/

/-- How the run of a verifier in hand on a proof ends at the offset 2, no end where it accepts, with
the number of cells of the line and of hashes of the tree that it asked. -/
def outcome (verifier : Resolved) (proof : List UInt8) : Option Ending × Nat × Nat :=
  let (outcome, asked) := (runNoted J 2
    (meaning J verifier [] [.bytes ⟨#[]⟩, .tuple [], .bytes ⟨proof.toArray⟩])).run []
  (match outcome with
    | .ok _ => none
    | .error which => some which, (linesOf asked).length, (namesOf asked).length)

/-- Proofs at the root of the vector 5, 9, 4, where the position drawn is 2: its opening; the
opening with the item 9 for 4; the opening of the position 0; and no opening. -/
def proofs : List (List UInt8) :=
  [[2, 135, 1, 3, 4, 1, 35], [2, 135, 1, 3, 9, 1, 35], [2, 135, 1, 3, 5, 10, 23], [2, 135, 1]]

-- Around the hearer that stops, each of them ends with a stop, and nothing is asked. A proof whose
-- last frame is cut is rejected.
example : proofs.map (outcome (verifierOf hearer (decisionAt 3 1))) =
    List.replicate 4 (some .stop, 0, 0) := by decide +kernel
example : outcome (verifierOf hearer (decisionAt 3 1)) [2, 135] = (some .reject, 0, 0) := by
  decide +kernel
-- Around the decision that stops, the right opening ends with a stop after its three hashes, and
-- the others are rejected as they are around the decision that returns, which accepts the first.
example : proofs.map (outcome (verifierOf (hearerAt 3) decision)) =
    [(some .stop, 1, 3), (some .reject, 1, 3), (some .reject, 1, 3), (some .reject, 1, 0)] := by
  decide +kernel
example : proofs.map (outcome (verifierOf (hearerAt 3) (decisionAt 3 1))) =
    [(none, 1, 3), (some .reject, 1, 3), (some .reject, 1, 3), (some .reject, 1, 0)] := by
  decide +kernel

-- The sender around the decision that stops gives no bytes, and the one around the decision that
-- returns gives the first of the proofs.
example : [senderOf decision, senderOf (decisionAt 3 1)].map (proofOf · 2 [5, 9, 4]) =
    [none, some [2, 135, 1, 3, 4, 1, 35]] := by decide +kernel

/-! ## Under the law of the verifier's side -/

/-- The hearing of wire messages at the tree, of a hearer and a decision: the compiled hearing heard
through the reader of a place. -/
noncomputable def wireOf (hearer decision : Resolved) (stated : Tagged) :=
  Hearing.through (stageReader J 0 g (kindAt stated.2)) []
    ((provider.compile (occurrenceFormat J 0 g Tree.exact)
      (taggedNames J 0 hearer decision [] claim)).hearing stated)

/-- The hearing at names of the hearer that stops is a rejection. -/
theorem hearer_hearing (stated : El J.carrier claim) :
    (namesOf J 0 hearer (decisionAt 3 1) [] claim).hearing stated = .reject := by
  kernel_rfl

/-- The hearing of wire messages of the hearer that stops is a rejection. -/
theorem hearer_wire (stated : Tagged) : wireOf hearer (decisionAt 3 1) stated = .reject := by
  kernel_rfl

/-- What the hearer that stops hears at a place is fixed: it hears nothing. -/
theorem hearer_kinds : (namesOf J 0 hearer (decisionAt 3 1) [] claim).KindsByPlace kindAt := by
  intro stated
  rw [hearer_hearing]
  trivial

/-- **The verifier in hand around the hearer that stops accepts at most as often as its proof is
accepted on the line of wire messages.** -/
theorem hearer_reads (given : Submitted) (lc : LC) (cache : services.prim.QueryCache) :
    Pr{let accepted ← (Demonstrandum.accepts <$> services.model.runs
      (verifierOf hearer (decisionAt 3 1)) [] (encodeAll J.carrier _ given)).run'
        (services.state lc cache)}[accepted = true] ≤
    Pr{let accepted ← (wireAccepts provider (wireOf hearer (decisionAt 3 1)) written drawing world
      (read given) lc cache)}[accepted = true] := by
  refine @reads_of_inHand _ 1 1 services
    (fun type => inferInstanceAs (SampleableType (CoinOf J type)))
    serviceInstalled ?apart install (jointAt 3) Run.uses _ provider 0 Tree.exact canonical
    Tree.said serves setups Run.root hearer (decisionAt 3 1) reader []
    verifierTypes claim typedInHand kindAt hearer_kinds ?hears ?asks ?carried ?injective ?paid
    ?projected ?decides ?checked ?covered given lc cache
  case apart => decide +kernel
  case decides => exact testOf_of_shares setups (by decide +kernel) shares ▸ decides
  case hears =>
    exact fun stated => (Effects.of_checked J false hearer (by decide +kernel) [] [stated]).mono
      (by decide +kernel)
  case asks =>
    exact fun stated view => (Effects.of_checked J false (decisionAt 3 1) (by decide +kernel) []
      [stated, view]).mono (by decide +kernel)
  case carried => exact fun stated => Tree.carried stated
  case paid => exact fun _ => rfl
  case projected => exact fun _ => rfl
  case checked => decide +kernel
  case covered => decide +kernel

/-- **The verifier in hand around the decision that stops accepts at most as often as its proof is
accepted on the line of wire messages.** -/
theorem decision_reads (given : Submitted) (lc : LC) (cache : services.prim.QueryCache) :
    Pr{let accepted ← (Demonstrandum.accepts <$> services.model.runs
      (verifierOf (hearerAt 3) decision) [] (encodeAll J.carrier _ given)).run'
        (services.state lc cache)}[accepted = true] ≤
    Pr{let accepted ← (wireAccepts provider (wireOf (hearerAt 3) decision) written drawing world
      (read given) lc cache)}[accepted = true] := by
  refine @reads_of_inHand _ 1 1 services
    (fun type => inferInstanceAs (SampleableType (CoinOf J type)))
    serviceInstalled ?apart install (jointAt 3) Run.uses _ provider 0 Tree.exact canonical
    Tree.said serves setups Run.root (hearerAt 3) decision reader []
    verifierTypes claim typedInHand kindAt kinds ?hears ?asks ?carried ?injective ?paid ?projected
    ?decides ?checked ?covered given lc cache
  case apart => decide +kernel
  case decides => exact testOf_of_shares setups (by decide +kernel) shares ▸ decides
  case hears => exact fun stated => hears stated
  case asks =>
    exact fun stated view => (Effects.of_checked J false decision (by decide +kernel) []
      [stated, view]).mono (by decide +kernel)
  case carried => exact fun stated => Tree.carried stated
  case paid => exact fun _ => rfl
  case projected => exact fun _ => rfl
  case checked => decide +kernel
  case covered => decide +kernel

/-! ## The control at the law of the honest run -/

/-- The interaction at names: the stage's hearer, and the decision that stops. -/
noncomputable abbrev named := namesOf J 0 (hearerAt 3) decision [] claim

/-- **The ideal decision that stops gives no value**, at any payload and position, whatever the
read. -/
theorem gives_nothing (read : (label : OracleLabel) → Sent label → QueryPosition J label →
      AnswerOf J label) (payload : Sent served) (drawn : Fin 3) (output : Val J.carrier) :
    ¬ (named.ideal (fun _ => Unit) read).accepts ()
      (.tuple [.handle Tag [] [] 0, .nat drawn.val], [⟨served, ((), payload)⟩]) output := by
  intro given
  have nothing (drawn : Fin 3) : (simulateQ (Demonstrandum.reads read)
      ((named.over (Salted (fun _ => Unit) Sent)).decision ()
        (.tuple [.handle Tag [] [] 0, .nat drawn.val], [⟨served, ((), payload)⟩])).run).run =
          none := by
    fin_cases drawn <;> kernel_rfl
  cases (nothing drawn).symm.trans given

/-- **At the decision that stops the premise `passes` of `accepts_of_inHand` fails**, at every
vector, tape, table of cells and choice of the coins: the path of the speaking group ends the
hearing, and the ideal decision gives no value at its transcript. -/
theorem fails (vector : Vector) (tape : Tape J)
    (cells : (index : ByteArray ⊕ HashService.Asked services.hashes) → services.Cells.Range index)
    (choose : Path (Heard (List UInt8) OracleLabel Com) (CoinTypeOf (jointAt 3)) (CoinOf J) →
      (type : CoinTypeOf (jointAt 3)) → CoinOf J type) :
    ¬ ∃ output, Ends ((named.over (Provider.Unsalted Sent)).hearing ())
      (fun transcript view => view = transcript.1 ∧
        (named.ideal (fun _ => Unit) provider.read).accepts () transcript output)
      (Speaking.said (fixedAll J (services.fixedAt cells))
        (fun path type => some (choose (Path.mapHeard
          (Heard.mapHandle (prover.root ⟨fun q => cells (.inr q)⟩)) path) type))
        (atNames g (speakerAt 3) vector tape) []) := by
  rintro ⟨output, view, path, transcript, said, reached, -, accepted⟩
  rw [tree_names] at said
  obtain ⟨drawn, told⟩ := told_said (uses := Run.uses) (by decide +kernel)
    (fixedAll J (services.fixedAt cells)) (fun path => choose (Path.mapHeard
      (Heard.mapHandle (prover.root ⟨fun q => cells (.inr q)⟩)) path)) vector
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (told.symm.trans said))
  have ended := (told_heard (uses := Run.uses) (by decide +kernel) vector drawn).symm.trans reached
  cases ended
  exact gives_nothing provider.read _ drawn output accepted

/-- The honest run around the decision that stops, of the vector `5, 9, 4` from the caches
`fixedLine` and `hashes`, is a refusal with certainty. -/
theorem refused : (services.model.honest (verifierOf (hearerAt 3) decision) (senderOf decision) []
    .bytes [.bytes ⟨#[]⟩, .tuple []] (.sequence #[.nat 5, .nat 9, .nat 4])).run
      (services.state fixedLine hashes) = pure (false, services.state fixedLine hashes) := by
  kernel_rfl

/-- **Control**: at the decision that stops, not every outcome of the honest run is an
acceptance. -/
theorem unaccepted : ¬ ∀ ended ∈ support ((services.model.honest
    (verifierOf (hearerAt 3) decision) (senderOf decision) [] .bytes [.bytes ⟨#[]⟩, .tuple []]
      (.sequence #[.nat 5, .nat 9, .nat 4])).run (services.state fixedLine hashes)),
        ended.1 = true := by
  rw [refused]
  intro all
  cases all _ (mem_support_pure_iff _ _ |>.mpr rfl)

end

end QuodLibraryTests.Transport.Opening.Stops
