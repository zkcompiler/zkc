module

import Demonstrandum.Bridge.Line.Transport
import Demonstrandum.Semantics.Binders.Rules
import Demonstrandum.Semantics.Kind
import Demonstrandum.Statement.Scheme
import Demonstrandum.Source.Ties
import Demonstrandum.Theory.Opening.Acceptance
import Demonstrandum.Theory.Opening.Completeness
import Demonstrandum.Theory.Opening.HashOpenings
import DemonstrandumTests.Support.Folding
import DemonstrandumTests.Support.KernelRfl

/-!
The hearing and the decision of a description with oracle messages, the test of degree by
folding (`QuodTests.Description.Folding`), on its source. The hearing hears each handle at
the label of its step and rejects a handle of another label or a plain value in its place; the
decision fold asks the check's queries at the label and the name of each handle, and with the
queries answered from the messages sent it accepts the honest fold and rejects a fold that is
wrong at the drawn position. The hearer and the decision that the compiler gives hear and
decide alike. The interaction at names that the hearing and the decision fold give is an
interaction at names of the theory, with the types of its labels.

Compiled at rules of openings whose commitments are the roots of a hash tree, it accepts the honest
payloads and refuses an item that is not the committed one, and a label that the rules do not serve
has no commitment.
-/

namespace DemonstrandumTests.Source.Folding

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Folding OracleSpec OracleComp

/-! ## The labels and the types at them

A label of the kind `codeword` is the length and the type of an item. At the two labels of the
description the types of a payload, a position and an answer are, by `rfl`, a function from the
positions to the Booleans, the positions below the length, and a Boolean; a position that can be
queried is a position with the admission of the label. -/

example : (labelOf 4).admitted vocabulary = true := rfl
example : (labelOf 2).admitted vocabulary = true := rfl
example : PayloadOf I (labelOf 4) = (Fin 4 → Bool) := rfl
example : PayloadOf I (labelOf 2) = (Fin 2 → Bool) := rfl
example : PositionOf I (labelOf 4) = Fin 4 := rfl
example : PositionOf I (labelOf 2) = Fin 2 := rfl
example : QueryPosition I (labelOf 4) =
    { _index : Fin 4 // (labelOf 4).admitted vocabulary = true } := rfl
example : QueryPosition I (labelOf 2) =
    { _index : Fin 2 // (labelOf 2).admitted vocabulary = true } := rfl
example : AnswerOf I (labelOf 4) = Bool := rfl
example : AnswerOf I (labelOf 2) = Bool := rfl

-- The read of the kind is the item at the position.
example (payload : Fin 4 → Bool) (index : Fin 4) :
    I.read (labelOf 4) payload ⟨index, rfl⟩ = payload index := by kernel_rfl
example (payload : Fin 2 → Bool) (index : Fin 2) :
    I.read (labelOf 2) payload ⟨index, rfl⟩ = payload index := by kernel_rfl

-- The kind is generic in its item: at another type of item the label is admitted too.
example : PayloadOf I ⟨key% "codeword", [3], [.nat]⟩ = (Fin 3 → Nat) := rfl
example : (⟨key% "codeword", [3], [.nat]⟩ : OracleLabel).admitted vocabulary = true := rfl

-- A label of the kind at static values that are not its own has payloads and is not admitted:
-- no length, or no type of item.
example : PayloadOf I ⟨key% "codeword", [], [.bool]⟩ = (Fin 0 → Bool) := rfl
example : (⟨key% "codeword", [], [.bool]⟩ : OracleLabel).admitted vocabulary = false := rfl
example : (⟨key% "codeword", [4], []⟩ : OracleLabel).admitted vocabulary = false := rfl

-- A label of a kind that the vocabulary does not have has no payload and no position.
example : PayloadOf I ⟨key% "word", [4], [.bool]⟩ = El I.carrier (.variant []) := rfl
example (payload : PayloadOf I ⟨key% "word", [4], [.bool]⟩) : False := nomatch payload
example (position : PositionOf I ⟨key% "word", [4], [.bool]⟩) : False := nomatch position
example : (⟨key% "word", [4], [.bool]⟩ : OracleLabel).admitted vocabulary = false := rfl

/-! ## Messages, coins and transcripts of the tests -/

/-- A vector of Booleans from a list. -/
def bits (length : Nat) (items : List Bool) : Fin length → Bool :=
  fun index => items.getD index.val false

/-- The vector of four of the tests. -/
abbrev first : Fin 4 → Bool := bits 4 [true, false, false, true]

/-- A message heard over universal values. -/
abbrev said (message : Val I.carrier) :
    Path.Step (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) :=
  .heard message

/-- The challenge, a Boolean coin. -/
abbrev challenge {Message : Type} (bit : Bool) :
    Path.Step Message (CoinTypeOf vocabulary) (CoinOf I) :=
  .coin ⟨.bool, rfl⟩ bit

/-- The position, a coin below two. -/
abbrev drawn {Message : Type} (position : Fin 2) :
    Path.Step Message (CoinTypeOf vocabulary) (CoinOf I) :=
  .coin ⟨.bounded 2, rfl⟩ position

/-- The handle value of a codeword of a length, of a name. -/
abbrev handleOf (length name : Nat) : Val I.carrier := .handle key% "codeword" [length] [.bool] name

/-! ## The hearing -/

/-- The hearing of the public verifier over universal values. -/
abbrev heard : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
  publicHearing I (decode I.carrier) linked [] (.tuple [])

-- The honest path: the first handle, the challenge, the second handle, the plain value and the
-- position give the transcript, at every challenge, plain value and position.
example (bit final : Bool) (position : Fin 2) :
    heard.advance [said (handleOf 4 0), challenge bit, said (handleOf 2 1), said (.bool final),
      drawn position] = some (.done (transcriptOf bit final position)) := by kernel_rfl

-- A handle is heard at the label of its step: one of the other length is rejected, and so is a
-- plain value in its place.
example : heard.advance [said (handleOf 2 0)] = some .reject := by kernel_rfl
example : heard.advance [said (handleOf 4 0), challenge true, said (handleOf 4 1)] =
    some .reject := by kernel_rfl
example : heard.advance [said (.bool true)] = some .reject := by kernel_rfl
-- A handle where the plain value is heard is rejected.
example : heard.advance [said (handleOf 4 0), challenge true, said (handleOf 2 1),
    said (handleOf 2 1)] = some .reject := by kernel_rfl
-- A coin of another type than the step's is no step of the hearing.
example : heard.advance [said (handleOf 4 0), drawn 0] = none := by kernel_rfl

-- The hearing reads no name: whatever names the handles have, they are the transcript's.
example : heard.advance [said (handleOf 4 7), challenge false, said (handleOf 2 7),
    said (.bool false), drawn 1] =
    some (.done (.tuple [handleOf 4 7, .bool false, handleOf 2 7, .bool false, .nat 1])) := by
  kernel_rfl

-- Over chunks of bytes no handle is heard: a handle has no format.
example (chunk : List UInt8) :
    (publicHearing I (chunkReader I 0) linked [] (.tuple [])).advance [.heard chunk] =
      some .reject := by kernel_rfl

/-- The hearing of the hearer that the compiler gives, over universal values. -/
def codeHeard : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) (Val I.carrier) :=
  match linked.hearer? vocabulary with
  | some hearer => hearingOfBy I (decode I.carrier) (meaning I hearer [] [.tuple []])
  | none => .reject

-- The hearer hears as the hearing on the honest path and on the rejected ones.
example (bit final : Bool) (position : Fin 2) :
    codeHeard.advance [said (handleOf 4 0), challenge bit, said (handleOf 2 1), said (.bool final),
      drawn position] = some (.done (transcriptOf bit final position)) := by kernel_rfl
example : codeHeard.advance [said (handleOf 2 0)] = some .reject := by kernel_rfl
example : codeHeard.advance [said (.bool true)] = some .reject := by kernel_rfl

/-! ## The decision fold, with its queries answered from the messages sent -/

/-- A decision with its queries answered from the messages sent. -/
noncomputable abbrev answeredFrom {α : Type} (sent : List (Sent I))
    (decision : OptionT (OracleComp (Asks I)) α) : Option α :=
  (simulateQ (answersFrom I sent) decision.run).run

/-- The decision fold at a transcript, read as deciding. -/
abbrev decides (transcript : Val I.carrier) : OptionT (OracleComp (Asks I)) (Val I.carrier) :=
  decidingOf I (linkedDecision I linked [] (.tuple []) transcript)

-- It is the fold of the view of no role, with the check and the fold as the slots' meanings.
example (transcript : Val I.carrier) :
    linkedDecision I linked [] (.tuple []) transcript =
      View.decides ⟨[], ⟨[], meanings I []
          [(.mk QuodTests.Description.Folding.check 0 [] [] [] [], []),
          (.mk QuodTests.Description.Folding.fold 0 [] [] [] [], [])], []⟩, []⟩
        QuodTests.Description.Folding.observer (.tuple []) transcript := by kernel_rfl

/-- The decision that projection gives at a transcript, read as deciding. -/
def decided (transcript : Val I.carrier) : OptionT (OracleComp (Asks I)) (Val I.carrier) :=
  match linked.program? vocabulary .decide with
  | some decision => decidingOf I (meaning I decision [] [.tuple [], transcript])
  | none => failure

/-- The fold of the first vector at a challenge, with the item at a position flipped where one
is given. -/
def foldedWith (bit : Bool) (flipped : Option (Fin 2)) : Fin 2 → Bool :=
  fun index => if flipped = some index then !folded first bit index else folded first bit index

-- The honest fold is accepted at every challenge, plain value and position.
example (bit final : Bool) (position : Fin 2) :
    answeredFrom (sentOf first (foldedWith bit none)) (decides (transcriptOf bit final position)) =
      some (.tuple []) := by
  rcases position with ⟨_ | _ | _, below⟩ <;> cases bit <;> first | omega | kernel_rfl

-- A fold wrong at the drawn position is rejected; wrong at the other position, it is accepted:
-- the check reads one position.
example : answeredFrom (sentOf first (foldedWith true (some 0)))
    (decides (transcriptOf true false 0)) = none := by kernel_rfl
example : answeredFrom (sentOf first (foldedWith true (some 1)))
    (decides (transcriptOf true false 1)) = none := by kernel_rfl
example : answeredFrom (sentOf first (foldedWith true (some 1)))
    (decides (transcriptOf true false 0)) = some (.tuple []) := by kernel_rfl
-- The fold at the other challenge is wrong where the challenge changes the item.
example : answeredFrom (sentOf first (foldedWith false none))
    (decides (transcriptOf true false 1)) = none := by kernel_rfl
example : answeredFrom (sentOf first (foldedWith false none))
    (decides (transcriptOf true false 0)) = some (.tuple []) := by kernel_rfl

-- The decision that projection gives decides alike, on the honest fold and the wrong one.
example : answeredFrom (sentOf first (foldedWith true none)) (decided (transcriptOf true false 1)) =
    some (.tuple []) := by kernel_rfl
example : answeredFrom (sentOf first (foldedWith true (some 1)))
    (decided (transcriptOf true false 1)) = none := by kernel_rfl

-- A transcript whose position is not below two is not accepted.
example : answeredFrom (sentOf first (foldedWith true none))
    (decides (.tuple [handleOf 4 0, .bool true, handleOf 2 1, .bool false, .nat 2])) = none := by
  kernel_rfl

/-! ## The class -/

example : Supported vocabulary linked := by decide +kernel

-- The check linked with a query of the second message at a position of the first is not
-- checked code: outside the class.
example : ¬ Supported vocabulary
    (.mk QuodTests.Description.Folding.folding 0 [] []
      [(.mk (QuodTests.Description.Folding.checkAt 3) 0 [] [] [] [], []),
        (.mk QuodTests.Description.Folding.fold 0 [] [] [] [], [])] [] []) := by
  decide +kernel
-- A verifier that queries in a step of its own, or sends an oracle message, has no hearer.
example : ¬ Supported vocabulary
    (.mk (QuodTests.Description.Folding.over (QuodTests.Description.Folding.ownQuery 1)
        (roles := [QuodTests.Description.Folding.prover,
          QuodTests.Description.Folding.reading QuodTests.Description.Folding.verifier true]))
      0 [] [] [(.mk QuodTests.Description.Folding.check 0 [] [] [] [], []),
        (.mk QuodTests.Description.Folding.fold 0 [] [] [] [], [])] [] []) := by
  decide +kernel
example : ¬ Supported vocabulary
    (.mk QuodTests.Description.Folding.verifierSends 0 [] []
      [(.mk QuodTests.Description.Folding.check 0 [] [] [] [], []),
        (.mk QuodTests.Description.Folding.fold 0 [] [] [] [], [])] [] []) := by
  decide +kernel

/-! ## The interaction at names

The two folds are an interaction at names of the theory: what is heard at names is a plain value
or the handle of a label with its name, and the decision asks at the label and the name. -/

-- Its claim is the empty tuple.
example : El I.carrier (claimType linked []) = Unit := rfl

/-- What is heard at names. -/
abbrev HeardAtNames := Heard (Val I.carrier) OracleLabel (Name OracleLabel)

-- The honest path: each message heard at names, the first handle of name zero and the second of
-- name one.
example (bit final : Bool) (position : Fin 2) :
    (named.hearing ()).advance [(.heard (.oracle (labelOf 4) 0) : Path.Step HeardAtNames _ _),
      challenge bit, .heard (.oracle (labelOf 2) 1), .heard (.plain (.bool final)),
      drawn position] = some (.done (transcriptOf bit final position)) := by kernel_rfl

-- A message of the other label, a plain value in the place of a handle, and a plain value that
-- holds a handle are rejected.
example : (named.hearing ()).advance
    [(.heard (.oracle (labelOf 2) 0) : Path.Step HeardAtNames _ _)] =
    some .reject := by kernel_rfl
example : (named.hearing ()).advance
    [(.heard (.plain (.bool true)) : Path.Step HeardAtNames _ _)] = some .reject := by kernel_rfl
example : (named.hearing ()).advance
    [(.heard (.plain (handleOf 4 0)) : Path.Step HeardAtNames _ _)] = some .reject := by kernel_rfl

/-- A payload with no salt. -/
abbrev Unsalted := Salted (fun _ => Unit) (PayloadOf I)

/-- The verdict of the decision of the ideal interaction, at a transcript and the payloads
heard. -/
abbrev idealOutcome (transcript : Val I.carrier) (handles : Handles OracleLabel Unsalted) :
    Option (Val I.carrier) :=
  (simulateQ (reads I.read)
    (((named.over Unsalted).decision () (transcript, handles)).run)).run

/-- The payloads heard of the first vector and a second. -/
abbrev payloads (second : Fin 2 → Bool) : Handles OracleLabel Unsalted :=
  [⟨labelOf 4, ((), first)⟩, ⟨labelOf 2, ((), second)⟩]

/-- The fold wrong at the drawn position, answered from the messages sent: rejected. -/
theorem wrongAtDrawn : answeredFrom (sentOf first (foldedWith true (some 0)))
    (decides (transcriptOf true false 0)) = none := by kernel_rfl

/-- The fold wrong at the drawn position, in the ideal interaction: rejected. -/
theorem idealWrongAtDrawn :
    idealOutcome (transcriptOf true false 0) (payloads (foldedWith true (some 0))) = none := by
  kernel_rfl

-- With its queries answered from the messages sent, the decision accepts the honest fold and
-- not the fold that is wrong at the drawn position.
example : (named.answered (answersFrom I (sentOf first (foldedWith true none)))).accepts ()
    (transcriptOf true false 0) (.tuple []) := by
  show answeredFrom _ (decides _) = _
  kernel_rfl
example : ¬ (named.answered (answersFrom I (sentOf first (foldedWith true (some 0))))).accepts ()
    (transcriptOf true false 0) (.tuple []) := by
  intro accepted
  have verdict : answeredFrom (sentOf first (foldedWith true (some 0)))
      (decides (transcriptOf true false 0)) = some (.tuple []) := accepted
  rw [wrongAtDrawn] at verdict
  cases verdict

-- The ideal interaction of the theory at these two folds: a handle heard is a payload, and the
-- decision reads it at the name's place among the handles heard. The same verdicts.
example : ((named.ideal (fun _ => Unit) I.read).hearing ()).advance
    [.heard (.oracle (labelOf 4) ((), first)), challenge true,
      .heard (.oracle (labelOf 2) ((), foldedWith true none)), .heard (.plain (.bool false)),
      drawn 0] =
    some (.done (transcriptOf true false 0, payloads (foldedWith true none))) := by kernel_rfl
example : (named.ideal (fun _ => Unit) I.read).accepts ()
    (transcriptOf true false 0, payloads (foldedWith true none)) (.tuple []) := by
  show idealOutcome _ _ = _
  kernel_rfl
example : ¬ (named.ideal (fun _ => Unit) I.read).accepts ()
    (transcriptOf true false 0, payloads (foldedWith true (some 0))) (.tuple []) := by
  intro accepted
  have verdict : idealOutcome (transcriptOf true false 0) (payloads (foldedWith true (some 0))) =
      some (.tuple []) := accepted
  rw [idealWrongAtDrawn] at verdict
  cases verdict
-- With the handles' names exchanged, the decision asks the first message at the place of the
-- second, of another label: a rejection.
example : idealOutcome (.tuple [handleOf 4 1, .bool true, handleOf 2 0, .bool false, .nat 0])
    (payloads (foldedWith true none)) = none := by kernel_rfl

/-! ## The join with a hash tree

The interaction at names of the description is compiled at rules of openings that serve the
codewords of Booleans (`serves`), with the theory's hash of a tree over Booleans (`tree`). The
rules (`treeRules`) are at the labels of the description itself. A commitment is a digest with the
proof that its label is served (`Root`), so a label that is not served has none; a position and an
answer are the description's, and an answer is read as its kind reads it. An occurrence is checked
as the tree's occurrence at its label (`carried`).

The prover of the rules (`treeProver`) commits a vector and presents an item as the tree's does, so
its openings pass (`treeOpens`), and the honest payloads are accepted at every hash and every
sequence of coins (`honest_accepted`). An item that is not the committed one is refused, though the
decision of the description says yes at it (`flipped_refused`). -/

open Demonstrandum.Opening (Assertion HashAssertion Rules Prover Opens Encoding Format checkEach
  checkEach_iff honestAssertion speaking speaking_ends)

/-- The digests of the join. -/
abbrev JoinDigest : Type := Fin 16

/-- Whether the join serves a label: the codewords of Booleans, at every length. -/
def serves (label : OracleLabel) : Bool :=
  label.kind == key% "codeword" && label.naturals.length == 1 && label.types == [.bool]

/-- The length of the vector of a label, as the type of its positions says it. -/
def lengthOf (label : OracleLabel) : Nat :=
  match label.index vocabulary with
  | .bounded length => length
  | _ => 0

/-- A served label is the label of a codeword of Booleans of some length. -/
theorem served_label {label : OracleLabel} (served : serves label = true) :
    ∃ length, label = labelOf length := by
  obtain ⟨kind, naturals, types⟩ := label
  simp only [serves, Bool.and_eq_true, beq_iff_eq] at served
  obtain ⟨⟨rfl, one⟩, rfl⟩ := served
  obtain ⟨length, rfl⟩ := List.length_eq_one_iff.mp one
  exact ⟨length, rfl⟩

/-- At a served label a position is one of the vector, an answer is a Boolean, and a payload is a
vector of Booleans. -/
theorem served_types {label : OracleLabel} (served : serves label = true) :
    PositionOf I label = Fin (lengthOf label) ∧ AnswerOf I label = Bool ∧
      PayloadOf I label = (Fin (lengthOf label) → Bool) := by
  obtain ⟨length, rfl⟩ := served_label served
  exact ⟨rfl, rfl, rfl⟩

/-- The read of the kind is the item at the position, at every length. -/
theorem read_item (length : Nat) (payload : Fin (lengthOf (labelOf length)) → Bool)
    (position : QueryPosition I (labelOf length)) :
    I.read (labelOf length) payload position = payload position.val :=
  Val.bool.inj (Except.ok.inj
    ((I.apply_label (labelOf length) QuodTests.Description.Thread.codeword rfl payload
      position).symm.trans
      (apply_sequenceItem_typed I .bool (lengthOf (labelOf length)) payload position.val)))

/-- A commitment of a label: a digest, where the label is served. -/
abbrev Root (label : OracleLabel) : Type := { _digest : JoinDigest // serves label = true }

/-- A payload that is committed: one of a served label. -/
abbrev Held (label : OracleLabel) : Type :=
  { _payload : PayloadOf I label // serves label = true }

-- Both labels of the description are served. A label at which the vocabulary admits a query and
-- whose items are naturals is not, nor is one with no length, with no type of item or of a kind
-- that the vocabulary does not have: it has no commitment, and no payload is committed there.
example : serves (labelOf 4) = true ∧ serves (labelOf 2) = true := by decide
example (label : OracleLabel) (member : label ∈ ([⟨key% "codeword", [3], [.nat]⟩,
    ⟨key% "codeword", [], [.bool]⟩, ⟨key% "codeword", [4], []⟩,
    ⟨key% "word", [4], [.bool]⟩] : List OracleLabel)) :
    IsEmpty (Root label) ∧ IsEmpty (Held label) := by
  have refused : serves label = false := by revert label; decide
  exact ⟨⟨fun root => nomatch refused.symm.trans root.property⟩,
    ⟨fun held => nomatch refused.symm.trans held.property⟩⟩

/-- The siblings of an opening. -/
abbrev Siblings (_ : OracleLabel) : Type := List JoinDigest

/-- A Boolean as a leaf, as itself. -/
def leaf : Encoding (fun _ : OracleLabel => Bool) Bool := ⟨fun _ => id, fun _ => id, fun _ _ => rfl⟩

/-- The layout of the trees: each label at its length, at the least depth that holds it. -/
abbrev shape : Opening.Tree.Layout OracleLabel := Opening.Tree.layout lengthOf

-- Two levels for the vector of four, one for the vector of two, and ten for one of a thousand.
example : shape.depth (labelOf 4) = 2 := by decide
example : shape.depth (labelOf 2) = 1 := by decide
example : shape.depth (labelOf 1000) = 10 := by decide

/-- The theory's hash of a tree over Booleans, at the length of each label. -/
abbrev tree := Opening.Tree.hash JoinDigest leaf shape

/-- The vector of a payload that is committed. -/
def vectorOf {label : OracleLabel} (payload : Held label) : Fin (lengthOf label) → Bool :=
  cast (served_types payload.property).2.2 payload.val

/-- An occurrence at a label of the description, as one of the tree at that label. -/
def carried (item : Assertion Root (QueryPosition I) (AnswerOf I) Siblings) :
    HashAssertion JoinDigest shape.Index (fun _ => Bool) Siblings :=
  have types := served_types item.2.1.property
  ⟨item.1, item.2.1.val, cast types.1 item.2.2.1.val, cast types.2.1 item.2.2.2.1, item.2.2.2.2⟩

/-- **The rules of the tree over the description's labels**: a payload is read as the description
reads it, and an occurrence is checked as the tree's at its label. -/
def treeRules :
    Rules (TreeHash Bool JoinDigest) Root Held (QueryPosition I) (AnswerOf I) Siblings where
  read label payload := I.read label payload.val
  holding label := .extracts fun root log =>
    ⟨cast (served_types root.property).2.2.symm (tree.extract label root.val log), root.property⟩
  check := checkEach fun item => tree.test (carried item)

/-- The prover of the rules: the tree's, at the vector of a payload. -/
def treeProver : Prover (TreeHash Bool JoinDigest) Root Held (QueryPosition I) Siblings where
  Kept := (Opening.Tree.prover JoinDigest leaf shape).Kept
  commit label payload := (fun made => (⟨made.1, payload.property⟩, made.2)) <$>
    (Opening.Tree.prover JoinDigest leaf shape).commit label (vectorOf payload)
  present label payload kept position :=
    (Opening.Tree.prover JoinDigest leaf shape).present label (vectorOf payload) kept
      (cast (served_types payload.property).1 position.val)

/-- What the prover keeps of a payload is what the tree's keeps of its vector. -/
theorem saved (answers : QueryImpl (TreeHash Bool JoinDigest) Id) (label : OracleLabel)
    (payload : Held label) :
    treeProver.save answers label ((), payload) =
      let held := (Opening.Tree.prover JoinDigest leaf shape).save answers label
        ((), vectorOf payload)
      (⟨held.1, payload.property⟩, payload, held.2.2) := by
  simp only [Prover.save, treeProver, simulateQ_map, Id.run_map]

/-- An honest occurrence at a label of the description is an honest one of the tree. -/
theorem carried_honest (answers : QueryImpl (TreeHash Bool JoinDigest) Id) (label : OracleLabel)
    (payload : Held label) (position : QueryPosition I label) :
    carried (honestAssertion treeRules treeProver answers label payload position) =
      honestAssertion tree.rules (Opening.Tree.prover JoinDigest leaf shape) answers label
        (vectorOf payload) (cast (served_types payload.property).1 position.val) := by
  obtain ⟨payload, served⟩ := payload
  obtain ⟨length, rfl⟩ := served_label served
  have read : treeRules.read (labelOf length) ⟨payload, served⟩ position =
      payload position.val := read_item length payload position
  simp only [carried, honestAssertion, read, saved]
  rfl

/-- **The openings of the prover pass the check of the rules**, whatever the hash answers. -/
theorem treeOpens : Opens treeRules treeProver := by
  intro answers items issued
  refine (checkEach_iff answers _ items).mpr fun item member => ?_
  obtain ⟨label, payload, position, rfl⟩ := issued item member
  rw [carried_honest]
  exact (checkEach_iff answers _ _).mp (Opening.Tree.opens JoinDigest leaf shape answers [_]
    fun _ inside => ⟨_, _, _, (List.mem_singleton.mp inside).symm⟩) _ (List.mem_singleton_self _)

/-- A digest read from a universal value. -/
def digestOf : Val I.carrier → Option JoinDigest
  | .nat value => if inside : value < 16 then some ⟨value, inside⟩ else none
  | _ => none

theorem digestOf_mapM (digests : List JoinDigest) :
    (digests.map fun digest => (Val.nat digest.val : Val I.carrier)).mapM digestOf =
      some digests := by
  induction digests with
  | nil => rfl
  | cons digest rest later => simp [List.mapM_cons, digestOf, digest.isLt, later]

/-- An answer with its siblings as a universal value: the pair of the two. -/
def treeFormat : Format (Val I.carrier) (AnswerOf I) Siblings where
  write label pair := .tuple [encode I.carrier (label.answer vocabulary) pair.1,
    .tuple (pair.2.map fun digest => .nat digest.val)]
  read label
    | .tuple [answer, .tuple siblings] =>
      (decode I.carrier (label.answer vocabulary) answer).bind fun reply =>
        (siblings.mapM digestOf).map fun siblings => (reply, siblings)
    | _ => none
  roundtrip label pair := by simp only [decode_encode, digestOf_mapM]; rfl

/-- The interaction at names of the description, compiled at the rules of the tree. -/
abbrev compiled := treeRules.compile treeFormat named

/-- A payload that is committed, with no salt. -/
abbrev HeldUnsalted := Provider.Unsalted Held

/-- The honest prover of the description: it says the vector of four, its fold at the challenge and
the plain value, and returns the transcript at the coins that it hears. -/
def speaker {κ : Type} {own : OracleSpec.{0, 0} κ} :
    Speaking own (Heard (Val I.carrier) OracleLabel HeldUnsalted) (CoinOf I) (Val I.carrier) := do
  Speaking.say (.oracle (labelOf 4) ((), ⟨first, rfl⟩))
  let bit : Bool ← Speaking.await (⟨.bool, rfl⟩ : CoinTypeOf vocabulary)
  Speaking.say (.oracle (labelOf 2) ((), ⟨foldedWith bit none, rfl⟩))
  Speaking.say (.plain (.bool false))
  let position : Fin 2 ← Speaking.await (⟨.bounded 2, rfl⟩ : CoinTypeOf vocabulary)
  pure (transcriptOf bit false position)

/-- The payloads heard of the honest prover at a challenge. -/
abbrev heldAt (bit : Bool) : Handles OracleLabel HeldUnsalted :=
  [⟨labelOf 4, ((), ⟨first, rfl⟩)⟩, ⟨labelOf 2, ((), ⟨foldedWith bit none, rfl⟩)⟩]

/-- Along the path of the honest payloads, the interaction at payloads ends at the transcript at the
challenge and the position, with the payloads heard. -/
theorem honest_heard (bit : Bool) (position : Fin 2) :
    ((named.over HeldUnsalted).hearing ()).advance
      [.heard (.oracle (labelOf 4) ((), ⟨first, rfl⟩)), challenge bit,
        .heard (.oracle (labelOf 2) ((), ⟨foldedWith bit none, rfl⟩)),
        .heard (.plain (.bool false)), drawn position] =
      some (.done (transcriptOf bit false position, heldAt bit)) := by kernel_rfl

/-- The ideal interaction accepts the honest payloads, at every challenge and position. -/
theorem ideal_accepts (bit : Bool) (position : Fin 2) :
    (named.ideal (fun _ => Unit) treeRules.read).accepts ()
      (transcriptOf bit false position, heldAt bit) (.tuple []) := by
  show (simulateQ (reads treeRules.read) (((named.over HeldUnsalted).decision ()
    (transcriptOf bit false position, heldAt bit)).run)).run = _
  rcases position with ⟨_ | _ | _, below⟩ <;> cases bit <;> first | omega | kernel_rfl

/-- **The honest payloads are accepted**: whatever the hash answers and whatever the coins are, the
run of the honest prover, compiled with the prover of the tree, ends the compiled interaction at a
transcript that the compiled decision accepts. -/
theorem honest_accepted (answers : QueryImpl (TreeHash Bool JoinDigest) Id)
    (draw : Path (Heard (Val I.carrier) OracleLabel Root) (CoinTypeOf vocabulary) (CoinOf I) →
      (type : CoinTypeOf vocabulary) → CoinOf I type) :
    Ends (compiled.hearing ())
      (fun transcript (_ : Unit) => (compiled.answered answers).accepts () transcript (.tuple []))
      (Speaking.said ((⟨fun asked => nomatch asked⟩ : QueryImpl []ₒ Option) + answering answers)
        (fun path type => some (draw path type))
        (speaking treeRules treeProver treeFormat named speaker ()) []) := by
  refine speaking_ends _ _ _ _ treeOpens answers speaker _ () (Val.tuple []) draw ?_
  exact ⟨_, _, _, rfl, honest_heard _ _, rfl, ideal_accepts _ _⟩

/-- A hash of leaves and of two digests, with no collision on the trees of the tests. -/
def joinHash : QueryImpl (TreeHash Bool JoinDigest) Id := ⟨fun
  | .inl true => (1 : JoinDigest)
  | .inl false => 2
  | .inr (left, right) => (3 * left + 5 * right + 8 : JoinDigest)⟩

/-- The commitment of a payload under that hash. -/
def rootOf (length : Nat) (payload : Held (labelOf length)) : Root (labelOf length) :=
  treeProver.root joinHash (labelOf length) ((), payload)

/-- The commitments of the honest payloads at the challenge one. -/
def roots : Handles OracleLabel Root :=
  [⟨labelOf 4, rootOf 4 ⟨first, rfl⟩⟩, ⟨labelOf 2, rootOf 2 ⟨foldedWith true none, rfl⟩⟩]

/-- The occurrence of an item and siblings at a position of the vector of four, under its
commitment. -/
def openedFour (position : Fin 4) (item : Bool) (siblings : List JoinDigest) :
    Assertion Root (QueryPosition I) (AnswerOf I) Siblings :=
  ⟨labelOf 4, rootOf 4 ⟨first, rfl⟩, ⟨position, rfl⟩, item, siblings⟩

/-- The occurrence of the fold at the position one, under its commitment. -/
def openedTwo : Assertion Root (QueryPosition I) (AnswerOf I) Siblings :=
  honestAssertion treeRules treeProver joinHash (labelOf 2) ⟨foldedWith true none, rfl⟩
    ⟨(1 : Fin 2), rfl⟩

/-- A path of the compiled hearing at the challenge one and the position one, with what is said of
each occurrence. -/
def saidOf (items : List (Assertion Root (QueryPosition I) (AnswerOf I) Siblings)) :
    Path (Heard (Val I.carrier) OracleLabel Root) (CoinTypeOf vocabulary) (CoinOf I) :=
  [.heard (.oracle (labelOf 4) (rootOf 4 ⟨first, rfl⟩)), challenge true,
    .heard (.oracle (labelOf 2) (rootOf 2 ⟨foldedWith true none, rfl⟩)),
    .heard (.plain (.bool false)), drawn 1] ++
  items.map fun item => .heard (.plain (treeFormat.write item.1 item.2.2.2))

/-- The transcript of those occurrences. -/
abbrev transcriptAt (items : List (Assertion Root (QueryPosition I) (AnswerOf I) Siblings)) :
    Opening.Transcript Root (QueryPosition I) (AnswerOf I) Siblings (Val I.carrier)
      (Val I.carrier) :=
  ((transcriptOf true false 1, roots), (.tuple [], items))

/-- The honest occurrences: the items one and three of the vector of four, and the item one of the
fold. -/
def honest : List (Assertion Root (QueryPosition I) (AnswerOf I) Siblings) :=
  [openedFour 1 false [3, 1], openedFour 3 true [5, 2], openedTwo]

/-- The same with both items of the vector of four flipped. Their fold at the challenge one is the
honest one. -/
def flipped : List (Assertion Root (QueryPosition I) (AnswerOf I) Siblings) :=
  [openedFour 1 true [3, 1], openedFour 3 false [5, 2], openedTwo]

/-- What the compiled decision gives at the occurrences, under the hash of the tests. -/
abbrev outcomeAt (items : List (Assertion Root (QueryPosition I) (AnswerOf I) Siblings)) :
    Option (Val I.carrier) :=
  (simulateQ joinHash (compiled.decision () (transcriptAt items)).run).run

-- The honest occurrences are the prover's; they are heard to the end and accepted.
example : openedFour 1 false [3, 1] = honestAssertion treeRules treeProver joinHash (labelOf 4)
    ⟨first, rfl⟩ ⟨(1 : Fin 4), rfl⟩ := by kernel_rfl
example : (compiled.hearing ()).advance (saidOf honest) = some (.done (transcriptAt honest)) := by
  kernel_rfl
example : (compiled.answered joinHash).accepts () (transcriptAt honest) (.tuple []) := by
  show outcomeAt honest = _
  kernel_rfl

/-- **A wrong item is refused.** The flipped items are heard to the end too, since the decision of
the description says yes at them; the check of the rules refuses. -/
theorem flipped_refused :
    (compiled.hearing ()).advance (saidOf flipped) = some (.done (transcriptAt flipped)) ∧
      ¬ (compiled.answered joinHash).accepts () (transcriptAt flipped) (.tuple []) := by
  refine ⟨by kernel_rfl, fun accepted => ?_⟩
  have refused : outcomeAt flipped = none := by kernel_rfl
  exact nomatch refused.symm.trans accepted

-- A plain value in the place of an occurrence is rejected.
example : (compiled.hearing ()).advance (saidOf [] ++ [.heard (.plain (.bool false))]) =
    some .reject := by kernel_rfl

/-! ## The description as a scheme with a provider -/

/-- A relation of no input that gives true: code of the vocabulary that asks nothing. -/
def anyRelation : Resolved :=
  .mk { vocabulary
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [], .bool, ⟨[], []⟩⟩
        body := .mk [.compute .bool (.boolean true)] 0 } 0 [] [] [] []

/-- The scheme of the description deployed with the tree provider for its kind of vectors
over the hash, with no coin source of its own. -/
def foldingScheme : CheckedScheme :=
  ⟨[linked], anyRelation, ⟨.transcript, [⟨key% "codeword", key% "tree", key% "hash"⟩]⟩, [], []⟩

-- The data gives the description's one kind a provider, and without it the kind has none.
example : foldingScheme.kindsProvided = true := by decide +kernel
example : { foldingScheme with deployment := .direct }.kindsProvided = false := by
  decide +kernel
-- The statement layer's readers read no provider: they give no verifier, and the scheme is not
-- admitted.
example : foldingScheme.verifier vocabulary .transcriptAndChannel = none := by decide +kernel
example : foldingScheme.admitted vocabulary .transcriptAndChannel = false := by decide +kernel

/-- A reader of a deployment whose proof is the transcript that serves the kinds of one key:
its verifier runs the decision on the transcript. -/
def servingReader (served : Key) : DeploymentReader where
  reads := fun deployment => deployment.coins == .transcript
  verifier := fun _ _ _ _ _ decision => some (Deployment.directVerifier decision)
  prover := fun _ _ _ _ _ _ => none
  decodes := fun _ _ _ => true
  serves := fun _ kind => kind.key == served

/-- The registry of that reader alone, with no primitive type ranked. -/
def serving (served : Key) : Deployments := { readers := [servingReader served] }

-- A registry whose reader serves the description's kind gives a verifier, and then the reader
-- serves every kind that the deployment gives a provider.
example : (foldingScheme.verifier vocabulary (serving (key% "codeword"))).isSome =
    true := by
  decide +kernel
example : foldingScheme.kindsServed vocabulary (serving (key% "codeword")) = true :=
  CheckedScheme.kindsServed_of_verifier vocabulary foldingScheme
    (Option.some_get (by decide +kernel :
      (foldingScheme.verifier vocabulary (serving (key% "codeword"))).isSome = true)).symm
-- Refused: a registry whose reader does not serve the description's kind gives no verifier,
-- does not serve the kind, and does not admit the scheme.
example : foldingScheme.verifier vocabulary (serving (key% "word")) = none := by
  decide +kernel
example : foldingScheme.kindsServed vocabulary (serving (key% "word")) = false := by
  decide +kernel
example : foldingScheme.admitted vocabulary (serving (key% "word")) = false := by
  decide +kernel

end DemonstrandumTests.Source.Folding
