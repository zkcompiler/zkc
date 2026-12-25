module

import Demonstrandum.Bridge.Line.Transport
import Demonstrandum.Statement.Scheme
import Demonstrandum.Source.Ties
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

/-! ## The join with the tree provider

The interaction at names of the description is compiled at the provider of a binary hash tree
at the labels that the kind `codeword` serves (`vectorServing`): its admitted labels, whose
payload is a vector of items of the label's answer type. A leaf is a universal value, which
holds an item of every type, so each label is served at its own type of item; the tree of a
label is as deep as its length needs, with no cap; a query reads the leaf at the natural of its
position, read back at the label's answer type. A label that is not served is not committed
to: the interaction at the served labels refuses a query there. The kind serves every label that
the vocabulary admits (`admitted_served`). An opening is heard as the tuple of its position, its
leaf and its siblings. -/

/-- The digests of the join. -/
abbrev JoinDigest : Type := Fin 16

/-- The leaves of the join: universal values, which hold an item of every type. -/
abbrev JoinLeaf : Type := Val I.carrier

/-- A leaf of the join, the empty tuple, where a tree has none. -/
local instance : Inhabited JoinLeaf := ⟨.tuple []⟩

/-- The serving of the kind `codeword` over universal leaves. -/
noncomputable abbrev joinServing :
    TreeServing OracleLabel (QueryPosition I) (AnswerOf I) (PayloadOf I) I.read JoinLeaf :=
  vectorServing I (LeafFormat.universal I) key% "codeword"

/-- The labels that the join serves. -/
abbrev JoinLabel : Type := joinServing.Labels

-- The served labels are the admitted labels of the kind, at every type of item: the vectors of
-- four and of two of the description, and a vector of three naturals.
example : joinServing.serves (labelOf 4) = true := rfl
example : joinServing.serves (labelOf 2) = true := rfl
example : joinServing.serves ⟨key% "codeword", [3], [.nat]⟩ = true := rfl
-- A label of the kind at static values that are not its own is not served, nor is a label of a
-- kind that the vocabulary does not have, whose payloads are none.
example : joinServing.serves ⟨key% "codeword", [], [.bool]⟩ = false := rfl
example : joinServing.serves ⟨key% "codeword", [4], []⟩ = false := rfl
example : joinServing.serves ⟨key% "word", [4], [.bool]⟩ = false := rfl

/-- The served label of a codeword of Booleans of a length. -/
abbrev servedOf (length : Nat) (served : joinServing.serves (labelOf length) = true := by rfl) :
    JoinLabel :=
  ⟨labelOf length, served⟩

-- The tree of a label is as deep as its length needs: two levels for the vector of four, one
-- for the vector of two, three for a codeword of five, and ten for one of a thousand.
example : joinServing.layout.depth (servedOf 4) = 2 := rfl
example : joinServing.layout.depth (servedOf 2) = 1 := rfl
example : vectorDepth vocabulary (labelOf 5) = 3 := rfl
example : vectorDepth vocabulary (labelOf 1000) = 10 := rfl

-- The vector of a payload holds the item that the kind reads at each position, and a query of
-- the tree reads the leaf at its position as the kind reads the item there.
example : joinServing.leaves (servedOf 4) first ⟨3, by decide⟩ = .bool true := by kernel_rfl
example (payload : Fin 4 → Bool) (index : Fin 4) :
    joinServing.layout.reply (servedOf 4) ⟨index, rfl⟩
        (joinServing.leaves (servedOf 4) payload
          (joinServing.layout.index (servedOf 4) ⟨index, rfl⟩)) =
      I.read (labelOf 4) payload ⟨index, rfl⟩ :=
  joinServing.answers (servedOf 4) payload ⟨index, rfl⟩

/-! ### Two types of item under one tree

The labels of the kind at two types of item are served by the one tree provider, each at its
own type: a vector of three naturals is committed to as leaves that hold naturals, and read
back as naturals. A serving whose leaves hold Booleans only does not serve that label at all:
no vector of Booleans is read as every vector of three naturals is, so no such provider is
deployed there (`booleanLeaves_refused`). -/

/-- The served label of a vector of three naturals. -/
abbrev servedNaturals : JoinLabel := ⟨⟨key% "codeword", [3], [.nat]⟩, rfl⟩

-- The read of the kind at that label is the item at the position.
example (payload : Fin 3 → Nat) (index : Fin 3) :
    I.read ⟨key% "codeword", [3], [.nat]⟩ payload ⟨index, rfl⟩ = payload index := by kernel_rfl

/-- A vector of three naturals. -/
abbrev naturals : Fin 3 → Nat := fun index => [5, 7, 9].getD index.val 0

-- Its vector of leaves holds its naturals, and a query reads the natural back.
example : joinServing.leaves servedNaturals naturals ⟨1, by decide⟩ = .nat 7 := by kernel_rfl
-- The tree has four leaves: the one past the vector holds the item at the last position, which
-- code computes from the payload.
example : joinServing.leaves servedNaturals naturals ⟨3, by decide⟩ = .nat 9 := by kernel_rfl
example : joinServing.layout.reply servedNaturals ⟨(1 : Fin 3), rfl⟩
    (joinServing.leaves servedNaturals naturals
      (joinServing.layout.index servedNaturals ⟨(1 : Fin 3), rfl⟩)) = (7 : Nat) :=
  (joinServing.answers servedNaturals naturals ⟨(1 : Fin 3), rfl⟩).trans (by kernel_rfl)

/-- **A serving over Boolean leaves serves no vector of naturals.** The vector of a payload is
read as the kind reads the payload; at one position the reply of a Boolean leaf takes two
values, and the read of a vector of three naturals takes every natural. -/
theorem booleanLeaves_refused
    (serving : TreeServing OracleLabel (QueryPosition I) (AnswerOf I) (PayloadOf I) I.read Bool) :
    serving.serves ⟨key% "codeword", [3], [.nat]⟩ = false := by
  cases served : serving.serves ⟨key% "codeword", [3], [.nat]⟩ with
  | false => rfl
  | true =>
    exfalso
    let label : serving.Labels := ⟨_, served⟩
    let position : QueryPosition I label.1 := ⟨(0 : Fin 3), rfl⟩
    have read : ∀ value : Nat, I.read label.1 (fun _ => value) position = value := fun value => by
      kernel_rfl
    let reply : Bool → Nat := serving.layout.reply label position
    have takes : ∀ value : Nat, ∃ leaf, reply leaf = value := fun value =>
      ⟨_, (serving.answers label (fun _ => value) position).trans (read value)⟩
    obtain ⟨leaf, hit⟩ := takes (reply true + reply false + 1)
    cases leaf <;> omega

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

/-- An opening as a universal value: the tuple of its position, its leaf and its siblings. -/
def joinFormat : OpeningFormat (Val I.carrier) JoinLeaf JoinDigest where
  write := fun opening => .tuple [.nat opening.position, opening.leaf,
    .tuple (opening.siblings.map fun digest => .nat digest.val)]
  read
    | .tuple [.nat position, leaf, .tuple siblings] =>
      (siblings.mapM digestOf).map fun siblings => ⟨position, leaf, siblings⟩
    | _ => none
  read_write := fun opening => by
    change ((opening.siblings.map fun digest => (Val.nat digest.val : Val I.carrier)).mapM
      digestOf).map (fun siblings => (⟨opening.position, opening.leaf, siblings⟩ :
        TreeOpening JoinLeaf JoinDigest)) = some opening
    rw [digestOf_mapM]
    rfl

/-- The tree provider of the join, at the served labels. -/
noncomputable abbrev joinProvider :
    Provider (TreeHash JoinLeaf JoinDigest) (Val I.carrier) JoinLabel
      (CoinTypeOf vocabulary) (CoinOf I) (fun label => QueryPosition I label.1)
      (fun label => AnswerOf I label.1) (fun _ => JoinDigest)
      (fun label => Fin (2 ^ joinServing.layout.depth label) → JoinLeaf) :=
  Provider.tree joinFormat joinServing.layout

-- The honest prover's vector of a payload is read by the tree provider as the description
-- reads the payload.
example (held : PayloadOf I (labelOf 4)) (position : QueryPosition I (labelOf 4)) :
    joinProvider.read (servedOf 4) (joinServing.leaves (servedOf 4) held) position =
      I.read (labelOf 4) held position :=
  joinServing.tree_read_leaves joinFormat (servedOf 4) held position

/-- The interaction at names of the description at the labels that the join serves. -/
noncomputable abbrev joinNamed :=
  named.served fun label => joinServing.serves label = true

/-- The join serves every label that the vocabulary admits: its one kind, `codeword`, is a
vector of items of its answer type, read by `sequence.item`, at every length and every type of
item. -/
theorem admitted_served (label : OracleLabel) (admitted : label.admitted vocabulary = true) :
    joinServing.serves label = true := by
  obtain ⟨kind, naturals, types⟩ := label
  by_cases same : kind = key% "codeword"
  · subst same
    have declared : vocabulary.kind? key% "codeword" = some QuodTests.Description.Thread.codeword :=
      rfl
    have query := admitted
    simp only [OracleLabel.admitted, declared, Option.any_some, admits, Bool.and_eq_true] at query
    obtain ⟨⟨⟨_, length⟩, typed⟩, _⟩ := query
    obtain ⟨size, rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp length)
    change admitsTypes vocabulary.coinType [.data] types = true at typed
    obtain _ | ⟨item, _ | _⟩ := types
    · simp [admitsTypes] at typed
    · simp only [joinServing, vectorServing, servesItems, OracleLabel.readsItems, admitted,
        declared, beq_self_eq_true, Bool.true_and, Option.any_some]
      have reads : (QuodTests.Description.Thread.codeword.read == Core.sequenceItem.key) = true :=
        rfl
      obtain ⟨length, payload⟩ : ∃ length, OracleLabel.payload vocabulary
          ⟨key% "codeword", [size], [item]⟩ = .sequence length fun _ => item := ⟨_, rfl⟩
      have answer : OracleLabel.answer vocabulary ⟨key% "codeword", [size], [item]⟩ = item := rfl
      rw [reads, payload, answer, Bool.true_and, everyPosition_eq_true]
      exact fun _ => beq_self_eq_true item
    · simp [admitsTypes] at typed
  · have undeclared : vocabulary.kind? kind = none := by
      change List.find? _ [QuodTests.Description.Thread.codeword] = none
      rw [List.find?_eq_none]
      intro declaration member
      rw [List.mem_singleton] at member
      subst member
      exact fun found => same (of_decide_eq_true found).symm
    simp [OracleLabel.admitted, undeclared] at admitted

/-- Two queries of the vector of four, one of the vector of two, and none of another label. -/
def joinMost (label : JoinLabel) : Nat :=
  if label.1 = labelOf 4 then 2 else if label.1 = labelOf 2 then 1 else 0

-- The provider and the interaction at names at the served labels meet with no translation.
noncomputable example :
    AskingInteraction (Heard (Val I.carrier) JoinLabel fun _ => JoinDigest)
      (CoinTypeOf vocabulary) (CoinOf I) (TreeHash JoinLeaf JoinDigest)
      (El I.carrier (claimType linked []))
      ((Val I.carrier × Handles JoinLabel fun _ => JoinDigest) × joinProvider.Opened)
      (Val I.carrier) :=
  joinProvider.compile joinMost joinNamed

/-- A hash of leaves and of two digests, with no collision on the trees of the tests. -/
def joinHash : QueryImpl (TreeHash JoinLeaf JoinDigest) Id := ⟨fun
  | .inl (.bool true) => (1 : JoinDigest)
  | .inl (.bool false) => 2
  | .inl _ => 0
  | .inr (left, right) => (3 * left + 5 * right + 7 : JoinDigest)⟩

/-- The leaves of the vector of four: the vector of its payload. -/
def firstLeaves : Fin (2 ^ joinServing.layout.depth (servedOf 4)) → JoinLeaf :=
  fun index => .bool (first ⟨index.val, index.isLt⟩)

/-- The leaves of the honest fold: the vector of its payload. -/
def secondLeaves : Fin (2 ^ joinServing.layout.depth (servedOf 2)) → JoinLeaf :=
  fun index => .bool (foldedWith true none ⟨index.val, index.isLt⟩)

-- They are the vectors that the serving gives the payloads.
example : joinServing.leaves (servedOf 4) first = firstLeaves := by
  funext index
  fin_cases index <;> kernel_rfl
example : joinServing.leaves (servedOf 2) (foldedWith true none) = secondLeaves := by
  funext index
  fin_cases index <;> kernel_rfl

/-- The tree of the vector of four. -/
def firstTree : DigestTree JoinDigest 2 := (simulateQ joinHash (buildTree 2 firstLeaves)).run

/-- The tree of the fold. -/
def secondTree : DigestTree JoinDigest 1 := (simulateQ joinHash (buildTree 1 secondLeaves)).run

/-- The commitments heard: the roots of the two trees. -/
def joinHandles : Handles JoinLabel fun _ => JoinDigest :=
  [⟨servedOf 4, firstTree.digest⟩, ⟨servedOf 2, secondTree.digest⟩]

/-- The honest opening at the position zero: the positions zero and two of the vector of four,
and zero of the fold. -/
def joinOpened : List (List (Val I.carrier)) :=
  [[joinFormat.write ⟨0, firstLeaves ⟨0, Nat.two_pow_pos _⟩, firstTree.siblings 0⟩,
      joinFormat.write ⟨2, firstLeaves ⟨2, by decide⟩, firstTree.siblings 2⟩],
    [joinFormat.write ⟨0, secondLeaves ⟨0, Nat.two_pow_pos _⟩, secondTree.siblings 0⟩]]

-- The compiled interaction accepts the honest fold, its queries answered from the table that
-- the tree provider's check verified.
example : ((joinProvider.compile joinMost joinNamed).answered joinHash).accepts ()
    ((transcriptOf true false 0, joinHandles), joinOpened) (.tuple []) := by
  show (simulateQ joinHash ((joinProvider.compile joinMost joinNamed).decision ()
    ((transcriptOf true false 0, joinHandles), joinOpened)).run).run = some (.tuple [])
  kernel_rfl

-- The opening of the position two of the vector of four is missing: the decision's query there
-- is a refusal.
example : ¬ ((joinProvider.compile joinMost joinNamed).answered joinHash).accepts ()
    ((transcriptOf true false 0, joinHandles), [[joinFormat.write ⟨0, firstLeaves ⟨0, Nat.two_pow_pos _⟩,
      firstTree.siblings 0⟩, joinFormat.write ⟨0, firstLeaves ⟨0, Nat.two_pow_pos _⟩, firstTree.siblings 0⟩],
      [joinFormat.write ⟨0, secondLeaves ⟨0, Nat.two_pow_pos _⟩, secondTree.siblings 0⟩]]) (.tuple []) := by
  intro accepted
  have refused : (simulateQ joinHash ((joinProvider.compile joinMost joinNamed).decision ()
      ((transcriptOf true false 0, joinHandles), [[joinFormat.write ⟨0, firstLeaves ⟨0, Nat.two_pow_pos _⟩,
        firstTree.siblings 0⟩, joinFormat.write ⟨0, firstLeaves ⟨0, Nat.two_pow_pos _⟩, firstTree.siblings 0⟩],
        [joinFormat.write ⟨0, secondLeaves ⟨0, Nat.two_pow_pos _⟩, secondTree.siblings 0⟩]])).run).run = none := by
    kernel_rfl
  have verdict : (simulateQ joinHash ((joinProvider.compile joinMost joinNamed).decision ()
      ((transcriptOf true false 0, joinHandles), [[joinFormat.write ⟨0, firstLeaves ⟨0, Nat.two_pow_pos _⟩,
        firstTree.siblings 0⟩, joinFormat.write ⟨0, firstLeaves ⟨0, Nat.two_pow_pos _⟩, firstTree.siblings 0⟩],
        [joinFormat.write ⟨0, secondLeaves ⟨0, Nat.two_pow_pos _⟩, secondTree.siblings 0⟩]])).run).run =
      some (.tuple []) := accepted
  rw [refused] at verdict
  cases verdict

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
  ⟨[linked], anyRelation, ⟨.transcript, [⟨key% "codeword", key% "tree", treeHashed⟩]⟩, [], []⟩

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
  verifier := fun _ _ _ _ decision => some (Deployment.directVerifier decision)
  prover := fun _ _ _ _ _ => none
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
