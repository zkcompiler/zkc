module

public import Demonstrandum.Semantics.Checked.Law
public import Demonstrandum.Semantics.Checked.Reads
public import QuodLibraryTests.Transport.Opening.InHandAccepts
public import QuodLibraryTests.Transport.Opening.OwnHandles

/-! A commitment heard after a coin, in the two wrappers in hand.

The hearer draws a position and then hears the handle of a vector (`hearer`); the speaking group
hears the position and then says its vector (`speaker`). The kind, the decision and the services are
the stage's.

**Run.** The position is the coin of the cell that no chunk has entered, so at one offset of the
line's hash it is the same at every vector. The honest bytes are accepted, at the tree and at the
payload in the clear. The bytes that the sender of the stage writes, whose position is drawn after
the vector, are refused where that position is another, and accepted where it is the same.

**Under the laws, at the tree.** The verifier in hand accepts at most as often as its proof is
accepted on the line of wire messages (`reads`, by `reads_of_inHand`), where the hearing of wire
messages draws before it hears (`wire_draws`). Every outcome of the honest run is an acceptance
(`accepts`, by `accepts_of_inHand`): the path of the speaking group begins with the coin
(`told_said`).

**Control.** The hearing of wire messages of the stage's own hearer hears first (`stage_hears`), so
it is not the one of `reads`. -/

namespace QuodLibraryTests.Transport.Opening.CoinFirst

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.VectorStage (jointAt decisionAt transcriptAt vectorAt vectorHandle vectorUse
  spokenAt)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.OwnHandles (program position)
open QuodLibraryTests.Transport.Opening.Refused (served)
open QuodLibraryTests.Commitment.Premises
open QuodLibraryTests.Commitment.Premises.Finite (Submitted LC)
open scoped Classical

@[expose] public section

/-! ## The programs and the wrappers around them -/

/-- The hearer: it draws a position, and then hears the handle of a vector. -/
def hearer : Resolved :=
  program [] [Core.unit] (transcriptAt 3) [Core.coin.key, .ofKind vectorUse .receive] [
    .op position Core.coin.key ⟨[], [position]⟩ [],
    .op vectorHandle (.ofKind vectorUse .receive) ⟨[], []⟩ [],
    .compute (transcriptAt 3) (.tuple [0, 1])]

/-- The speaking group: it hears the position, and then says its vector as the kind's oracle
message. -/
def speaker : Resolved :=
  program [] [Core.unit, vectorAt 3] (spokenAt 3) [.ofKind vectorUse .send, Core.getCoin.key] [
    .op position Core.getCoin.key ⟨[], [position]⟩ [],
    .op vectorHandle (.ofKind vectorUse .send) ⟨[], []⟩ [1],
    .compute (transcriptAt 3) (.tuple [0, 1]),
    .compute Core.unit (.tuple []),
    .compute (.tuple []) (.tuple []),
    .compute (spokenAt 3) (.tuple [2, 1, 0])]

/-- The verifier in hand at uses and a reader of their setups. -/
def verifier (uses : List Use) (reader : Resolved) : Resolved :=
  verifierInHand (jointAt 3) uses Run.root 0 1 1 hearer (decisionAt 3 2) reader 0 verifierTypes

/-- The sender in hand at uses and a reader of their setups. -/
def sender (uses : List CommittingUse) (reader : Resolved) : Resolved :=
  senderInHand (jointAt 3) uses [] Run.root 0 1 1 speaker (decisionAt 3 2) reader 0 [] senderTypes

example : [verifier Run.uses Tree.reader, sender Run.committed Tree.reader,
    verifier Run.clear Clear.reader, sender Run.clearCommitted Clear.reader].map
      (·.checked (jointAt 3)) = List.replicate 4 true := by decide +kernel

/-! ## Run -/

-- At three offsets, the honest bytes of the vector 5, 9, 4: the positions are 2, 0 and 1. The
-- verifier accepts each.
example : (List.range 3).map (proofOf (sender Run.committed Tree.reader) · [5, 9, 4]) =
    [some [1, 135, 3, 4, 1, 35, 3, 4, 1, 35], some [1, 135, 3, 5, 10, 23, 3, 5, 10, 23],
      some [1, 135, 3, 9, 6, 23, 3, 9, 6, 23]] := by decide +kernel
example : (List.range 3).map (fun offset => (proofOf (sender Run.committed Tree.reader) offset
    [5, 9, 4]).bind (verdictOf (verifier Run.uses Tree.reader) offset)) =
      List.replicate 3 (some true) := by decide +kernel

-- At the offset 1 the position is 0 at three vectors. The sender of the stage, whose position is
-- drawn after the vector, opens them at 0, at 2 and at 1.
example : [[5, 9, 4], [30, 9, 4], [50, 9, 4]].map (proofOf (sender Run.committed Tree.reader) 1) =
    [some [1, 135, 3, 5, 10, 23, 3, 5, 10, 23], some [1, 104, 3, 30, 10, 23, 3, 30, 10, 23],
      some [1, 28, 3, 50, 10, 23, 3, 50, 10, 23]] := by decide +kernel
example : [[5, 9, 4], [30, 9, 4], [50, 9, 4]].map (proofOf (senderAt Run.committed Tree.reader) 1) =
    [some [1, 135, 3, 5, 10, 23, 3, 5, 10, 23], some [1, 104, 3, 4, 1, 110, 3, 4, 1, 110],
      some [1, 28, 3, 9, 51, 23, 3, 9, 51, 23]] := by decide +kernel

/-- The verdicts, at three offsets, of a verifier in hand on what a sender in hand writes of a
vector. -/
def verdicts (verifier sender : Resolved) (vector : List Nat) : List (Option Bool) :=
  (List.range 3).map fun offset => (proofOf sender offset vector).bind (verdictOf verifier offset)

-- What the sender of the stage writes is refused where its position is another, and so is what this
-- sender writes by the verifier of the stage. Where the two positions are the same, each is
-- accepted.
example : verdicts (verifier Run.uses Tree.reader) (senderAt Run.committed Tree.reader) [30, 9, 4] =
      List.replicate 3 (some false) ∧
    verdicts (verifierAt Run.uses Tree.reader) (sender Run.committed Tree.reader) [30, 9, 4] =
      List.replicate 3 (some false) := by decide +kernel
example : verdicts (verifier Run.uses Tree.reader) (senderAt Run.committed Tree.reader) [5, 9, 4] =
      List.replicate 3 (some true) ∧
    verdicts (verifierAt Run.uses Tree.reader) (sender Run.committed Tree.reader) [5, 9, 4] =
      List.replicate 3 (some true) := by decide +kernel

-- The payload in the clear: the honest bytes, accepted, and the bytes of the stage's sender,
-- refused.
example : (List.range 3).map (proofOf (sender Run.clearCommitted Clear.reader) · [5, 9, 4]) =
    [some [3, 5, 9, 4, 1, 4, 1, 4], some [3, 5, 9, 4, 1, 5, 1, 5],
      some [3, 5, 9, 4, 1, 9, 1, 9]] := by decide +kernel
example : verdicts (verifier Run.clear Clear.reader) (sender Run.clearCommitted Clear.reader)
      [5, 9, 4] = List.replicate 3 (some true) ∧
    verdicts (verifier Run.clear Clear.reader) (senderAt Run.clearCommitted Clear.reader)
      [5, 9, 4] = List.replicate 3 (some false) := by decide +kernel

/-! ## The interaction at names -/

/-- The interaction at names: the hearer that draws first, and the stage's decision. -/
noncomputable abbrev named := namesOf J 0 hearer (decisionAt 3 2) [] claim

/-- The hearing after the coin: one value, a rejection where it reads as no handle, and otherwise
the handle and the coin. -/
def afterCoin (drawn : Fin 3) (heard : Labelled) :
    Hearing Labelled (CoinTypeOf (jointAt 3)) (CoinOf J) (Val J.carrier) :=
  match acceptedHandle heard with
  | none => .reject
  | some handle => .done (.tuple [encode J.carrier (.handle Tag [] []) handle, .nat drawn.val])

/-- The hearing at any claim draws a coin, and then hears one value. -/
theorem hearing (stated : El J.carrier claim) :
    named.hearing stated = .coin draw fun drawn => .hear (afterCoin drawn) := by
  kernel_rfl

/-- What the hearing hears at a place is fixed by the values heard before it, as at the stage. -/
theorem kinds : named.KindsByPlace kindAt := by
  intro stated
  rw [hearing, Hearing.KindsByPlace]
  intro drawn
  refine ⟨some served, rfl, fun heard => ⟨fun other => ?_, ?_⟩⟩
  · unfold afterCoin
    rw [show acceptedHandle heard = none from heardChunk_handle J 0 served heard other]
  · unfold afterCoin
    cases acceptedHandle heard with
    | none => trivial
    | some _ => rfl

/-- What the hearer performs: the coin and the kind's receive. -/
theorem hears (stated : Val J.carrier) :
    Effects.Only ([Core.coin.key, Core.receive.key] ++ Run.uses.map (.ofKind ·.kind.key .receive))
      (meaning J hearer [] [stated]) :=
  (Effects.of_checked J false hearer (by decide +kernel) [] [stated]).mono (by decide +kernel)

/-- **A slot of one byte gives the coin of the hearing**, and a block of the hearing draws one. -/
theorem permitted (stated : El J.carrier claim) :
    (named.hearing stated).permits (fun type => slotSupports J 1 type = true) 1 := by
  rw [hearing]
  refine ⟨by decide +kernel, fun drawn heard => ?_⟩
  unfold afterCoin
  cases acceptedHandle heard <;> trivial

/-! ## Under the law of the verifier's side -/

section Reads

open QuodLibraryTests.Commitment.Premises.Tree

/-- The hearing of wire messages at the tree: the compiled hearing of the hearer that draws first,
heard through the reader of a place. -/
noncomputable def wire (stated : Tagged) :=
  Hearing.through (stageReader J 0 g (kindAt stated.2)) []
    ((provider.compile (occurrenceFormat J 0 g Tree.exact)
      (taggedNames J 0 hearer (decisionAt 3 2) [] claim)).hearing stated)

/-- **The hearing of wire messages draws before it hears.** -/
theorem wire_draws (stated : Tagged) : (wire stated).atCoin = true := by kernel_rfl

/-- **Control**: the hearing of wire messages of the stage's hearer hears first. -/
theorem stage_hears (stated : Tagged) : (taggedWire stated).atCoin = false := by kernel_rfl

/-- **The verifier in hand around the hearer that draws first accepts at most as often as its proof
is accepted on the line of wire messages**, at every submission and two caches. -/
theorem reads (given : Submitted) (lc : LC) (cache : services.prim.QueryCache) :
    Pr{let accepted ← (Demonstrandum.accepts <$> services.model.runs
      (verifier Run.uses Tree.reader) [] (encodeAll J.carrier _ given)).run'
        (services.state lc cache)}[accepted = true] ≤
    Pr{let accepted ← (wireAccepts provider wire written drawing world
      (read given) lc cache)}[accepted = true] := by
  refine @reads_of_inHand _ 1 1 services
    (fun type => inferInstanceAs (SampleableType (CoinOf J type)))
    serviceInstalled ?apart install (jointAt 3) Run.uses _ provider 0 Tree.exact canonical
    Tree.said serves setups Run.root hearer (decisionAt 3 2) Tree.reader []
    verifierTypes claim typedInHand kindAt kinds ?hears ?asks ?carried ?injective ?paid ?projected
    ?decides ?checked ?covered given lc cache
  case apart => decide +kernel
  case decides => exact testOf_of_shares setups (by decide +kernel) shares ▸ decides
  case hears => exact fun stated => hears stated
  case asks => exact fun stated view => decision_only stated view
  case carried => exact fun stated => Tree.carried stated
  case paid => exact fun _ => rfl
  case projected => exact fun _ => rfl
  case checked => decide +kernel
  case covered => decide +kernel

end Reads

/-! ## Under the law of the honest run -/

section Accepts

open QuodLibraryTests.Commitment.Premises.Tree

/-- The use of the tree serves the label of the stage. -/
theorem served_here : g.serves served = true := by decide +kernel

/-- What the speaking group awaits and says at names: a coin, then the kind's oracle message of a
vector, and at the end the view of the handle and the coin. -/
def told {ι : Type} {own : OracleSpec.{0, 0} ι} (vector : Vector) :
    Speaking own (Heard (List UInt8) OracleLabel (Provider.Unsalted Sent)) (CoinOf J)
      (Val J.carrier) :=
  Speaking.await draw >>= fun drawn : Fin 3 =>
  Speaking.say (.oracle served ((), sentAt served_here vector)) >>= fun _ =>
  pure (.tuple [.handle Tag [] [] 0, .nat drawn.val])

/-- **The path of the speaking group begins with the coin**: at any answers of its own operations
and at coins chosen as a function of the path, `told` gives the view of the handle and the coin
chosen before anything is heard. -/
theorem told_said {ι : Type} {own : OracleSpec.{0, 0} ι} (answer : QueryImpl own Option)
    (choose : Path (Heard (List UInt8) OracleLabel (Provider.Unsalted Sent))
      (CoinTypeOf (jointAt 3)) (CoinOf J) → (type : CoinTypeOf (jointAt 3)) → CoinOf J type)
    (vector : Vector) :
    Speaking.said answer (fun path type => some (choose path type)) (told vector) [] =
      some (.tuple [.handle Tag [] [] 0, .nat (show Fin 3 from choose [] draw).val],
        [.coin draw (choose [] draw), .heard (.oracle served ((), sentAt served_here vector))]) :=
  rfl

/-- The path of a coin and a vector ends the hearing, with the payload in the clear, at the
transcript of the handle and the coin. -/
theorem told_heard (vector : Vector) (drawn : Fin 3) :
    ((named.over (Provider.Unsalted Sent)).hearing ()).advance
        [.coin draw drawn, .heard (.oracle served ((), sentAt served_here vector))] =
      some (.done (.tuple [.handle Tag [] [] 0, .nat drawn.val],
        [⟨served, ((), sentAt served_here vector)⟩])) := by
  kernel_rfl

/-- **The speaking group ends the hearing at an accepted transcript**: where a program at names is
`told` of a vector, then at any answers of its own operations and any coins chosen along the path it
gives the view of the transcript at which its path ends the hearing, and the ideal decision gives a
value there. -/
theorem told_ends (read : (label : OracleLabel) → Sent label → QueryPosition J label →
      AnswerOf J label)
    {ι : Type} {own : OracleSpec.{0, 0} ι} (answer : QueryImpl own Option)
    (choose : Path (Heard (List UInt8) OracleLabel (Provider.Unsalted Sent))
      (CoinTypeOf (jointAt 3)) (CoinOf J) → (type : CoinTypeOf (jointAt 3)) → CoinOf J type)
    (vector : Vector) {program : Speaking own
      (Heard (List UInt8) OracleLabel (Provider.Unsalted Sent)) (CoinOf J) (Val J.carrier)}
    (same : program = told vector) :
    ∃ output, Ends ((named.over (Provider.Unsalted Sent)).hearing ())
      (fun transcript view => view = transcript.1 ∧
        (named.ideal (fun _ => Unit) read).accepts () transcript output)
      (Speaking.said answer (fun path type => some (choose path type)) program []) := by
  subst same
  exact ⟨.tuple [], _, _, _, told_said answer choose vector, told_heard vector _, rfl,
    decided read _ _⟩

/-- At every tape, the speaking group at names is `told` of its vector. -/
theorem speaker_names (vector : Vector) (tape : Tape J) :
    atNames g speaker vector tape = told vector := by
  have same : resolved J tape (meaning J speaker [] [encode J.carrier claim (),
      encode J.carrier witness vector]) = meaning J speaker [] [encode J.carrier claim (),
        encode J.carrier witness vector] :=
    resolved_of_only (by decide +kernel) (Effects.of_checked J false speaker (by decide +kernel) []
      [encode J.carrier claim (), encode J.carrier witness vector]) tape
  rw [atNames, same]
  refine Eq.trans ?_ (congrArg told (reread_eq vector))
  kernel_rfl

/-- What the speaking group performs: the coin and the kind's send. -/
theorem speaks (stated known : Val J.carrier) :
    Effects.Only ([Core.send.key, Core.getCoin.key] ++ Run.uses.map (.ofKind ·.kind.key .send) ++
        []) (meaning J speaker [] [stated, known]) :=
  (Effects.of_checked J false speaker (by decide +kernel) [] [stated, known]).mono
    (by decide +kernel)

/-- The speaking group gives three values: it is checked code, whose result is a tuple of three. -/
theorem triple (stated : El J.carrier claim) (known : El J.carrier witness) :
    Safe J (fun _ => True) (fun value => ∃ items, value = Val.tuple items ∧ items.length = 3)
      (meaning J speaker [] [encode J.carrier claim stated, encode J.carrier witness known]) := by
  have typed : ReadsAll J (groundAll [] [] [] speaker.signature.parameters)
      [encode J.carrier claim stated, encode J.carrier witness known] :=
    (congrArg Option.isSome
      (decodeAll_encodeAll J.carrier [claim, witness] (stated, known, ()))).trans rfl
  refine safe_mono J (meaning_safe J false speaker (by decide +kernel) [] _ rfl typed)
    (fun _ _ => trivial) fun value reads => ?_
  obtain ⟨items, rfl, all⟩ := (reads_tuple J).mp reads
  exact ⟨items, rfl, ReadsAll.length_eq J all⟩

/-- **The verifier in hand around the hearer that draws first accepts what the sender in hand
writes**, of every tag and every vector and from every two caches. -/
theorem accepts (given : ElAll J.carrier [.bytes, claim, witness]) (lc : LC)
    (cache : services.prim.QueryCache) :
    ∀ ended ∈ support ((services.model.honest (verifier Run.uses Tree.reader)
        (sender Run.committed Tree.reader) [] .bytes
        [encode J.carrier .bytes given.1, encode J.carrier claim given.2.1]
        (encode J.carrier witness given.2.2.1)).run (services.state lc cache)),
      ended.1 = true := by
  refine @accepts_of_inHand _ 1 1 services
    (fun type => inferInstanceAs (SampleableType (CoinOf J type)))
    serviceInstalled ?apart install (jointAt 3) Run.uses Run.runs provider prover keptAs opens
    Tree.reads 0 Tree.exact canonical Tree.said serves Tree.fits ?unsampled setups
    Run.root hearer (decisionAt 3 2) speaker Tree.reader [] [] verifierTypes
    senderTypes claim witness typedInHand typedSenderInHand rfl [] rfl ?hears ?asks speaks triple
    ?carried ?paid ?projected ?decides ?commits ?checked ?covered ?proved ?provided given ?passes
    ?permits lc cache
  case decides => exact testOf_of_shares setups (by decide +kernel) shares ▸ decides
  case commits =>
    exact programsOf_of_shares setups _ (by decide +kernel) commitShares ▸ commitsTable
  case apart => decide +kernel
  case unsampled => decide +kernel
  case hears => exact fun stated => hears stated
  case asks => exact fun stated view => decision_only stated view
  case carried => exact fun stated => Tree.carried stated
  case paid => exact fun _ => rfl
  case projected => exact fun _ => rfl
  case checked => decide +kernel
  case covered => decide +kernel
  case proved => decide +kernel
  case provided => decide +kernel
  case passes =>
    exact fun _ _ tape => told_ends provider.read _ _ _ (speaker_names given.2.2.1 tape)
  case permits => exact permitted given.2.1

end Accepts

end

end QuodLibraryTests.Transport.Opening.CoinFirst
