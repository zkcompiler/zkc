module

public import QuodLibrary.Tree.Wrapper
public import QuodLibrary.Provider.Runs
public import QuodLibrary.Tree.Spec
public import QuodLibrary.Tree.Compiled
public import QuodLibrary.Tree.Share
public import QuodLibrary.Tree.Goal
public import Quod.Bytes.Natural.Laws
public import QuodLibrary.Transport.Spec
public import Quod.Datum.Check.Code
public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Function
public import Demonstrandum.Semantics.Signature
public import Demonstrandum.Semantics.Checked.HandleOrigin
public import Demonstrandum.Bridge.World.Coins
public import Demonstrandum.Bridge.World.Safety
public import Demonstrandum.Semantics.Steps
public import DemonstrandumTests.Support.KernelRfl
public import DemonstrandumTests.Support.Unwritten

/-! The code of the tree provider at a kind of two naturals.

The kinds of fixed vectors: a vector of two naturals is one, at the item type and the length; a
vector whose length is a static parameter, a Boolean flag, and a vector read by another
function are not.

The two packages of the provider pass their checks; the receipt makes handles and the answers
make none. The reader of the tree provider reads a deployment over the line that chooses it for
the kind into a verifier that links in a vocabulary of the line's unit, the tree's unit and the
kind; the verifier, the hearing under the receipt and the decision under the answers are
checked code, and the hearing makes handles, so the law of a handle's origin does not reach the
verifier, and what the receipt owes does; the verifier reads the world's table rightly, since
its operations hold no query of the kind. The reader serves the kind; a registry of the reader
gives no verifier where the deployment chooses the tree for a kind whose length is a static
parameter, which the reader does not serve.

The unit's record with the reader, beside the line's unit, supplies it to the registry of a
library: the line's reader does not read the deployment and the tree's does, serving the kind.
In the theory, the label of the kind is a label of the serving of vectors by binary hash trees,
at the depth of its length, from the reader's serving and from the registry's; a label of the
kind at a static natural is not.

The answers run: of two handles with one root, the query through each answers from the openings
at its own name, as the theory's table at names does, the second's opening at the position 0
through the second and the first's through the first; a position that no opening at the name
holds is a rejection though the other handle of the same root holds it, and so is a name that
holds no opening.

What the receipt owes as a package that makes handles is proved of it at one handle: every name
that it makes is below the bound, at the states whose count is at most the bound. Its receipt at
the count 0 hears a root through `receive` and replies the handle 0, and past the bound it
hears a root and rejects; at two handles, its receipt at the count 1 keeps the first root and
replies the handle 1, and the hearing hears the openings of each handle in turn. The answers make
no handle, so the law of checked code reaches them as it is.

The law of the provider's code is stated at the verifier that the reader gives, at a model of the
line's hash and the tree's hash, where what the hearer hears at a place is fixed by the values
heard before it (the commitment of the kind, then nothing more), the hearer hears at most one
commitment, as many as the receipt keeps handles, the formats accept nothing but what they write
and the format of a natural reads back what it writes; and where the stage's hearer makes no
handle itself, whose control is in `QuodLibraryTests.Tree.Origin`. On a
root, a position drawn and two openings, the hearing of wire messages ends with a transcript of
the compiled interaction, and
the compiled hearing ends on the commitment of the root, the position and the chunks of the two
openings with the same handles and openings; at a receipt that names a handle by the count after
the handles made, the hearing of wire messages rejects there, since what the hearing gives names
a handle that was not made, and a rejection asks nothing of the compiled hearing. From a law
that the reader's verifier obeys, which gives the comparison that the entry takes, the entry at
the view carries the game of soundness of the verifier in hand to the non-interactive game over
the hearing of wire messages at tagged claims (`providerEntry`);
with the transfer of the tree provider and the bound of its game, the law at the stage and
the author's evidence at the ideal game give the deployed route. The law compares acceptance, so
it asks nothing of whether the verifier can stop, a stop being no acceptance; a hearer that
stops is in `QuodLibraryTests.Tree.Stops`. A run of the verifier in hand, evaluated, rejects a
proof that reads as no chunks before it asks anything. At a hearer that draws its position
before it hears, the law holds with the verifier that the reader gives for that hearer, and does
not hold of the verifier given for the stage's hearer, in `QuodLibraryTests.Tree.CoinFirst`. The
law at a format that reads real bytes is in `QuodLibraryTests.Tree.RealFormat`, and at a hearer
of a plain value and two commitments, at two handles, in `QuodLibraryTests.Tree.TwoHandles`. -/

namespace QuodLibraryTests.Tree.Provider

open Quod.Datum QuodLibrary.Tree Demonstrandum
open QuodLibrary.Provider

@[expose] public section

/-! ## The kinds of fixed vectors -/

/-- A kind of two naturals, asked at a position below two. -/
def pair : KindDecl where
  key := key% "pair"
  statics := ⟨0, []⟩
  payload := .sequence .nat (.literal 2)
  index := .bounded (.literal 2)
  answer := .nat
  read := Core.sequenceItem.key
  readArgs := ⟨[.literal 2], [.nat]⟩

example : vectorKind? pair = some (.nat, 2) := by decide

-- Refused: a vector whose length is a static parameter.
example : vectorKind? { pair with
    statics := ⟨1, []⟩
    payload := .sequence .nat (.parameter 0)
    index := .bounded (.parameter 0)
    readArgs := ⟨[.parameter 0], [.nat]⟩ } = none := by decide
-- Refused: one Boolean, read by a function of its own.
example : vectorKind? { pair with
    payload := .bool, index := .tuple [], answer := .bool, read := key% "flag.read"
    readArgs := ⟨[], []⟩ } = none := by decide
-- Refused: a vector of two read by another function.
example : vectorKind? { pair with read := key% "pair.first" } = none := by decide

example : depthOf 1 = 0 ∧ depthOf 2 = 1 ∧ depthOf 3 = 2 ∧ depthOf 4 = 2 ∧ depthOf 5 = 3 := by
  decide

/-- The tree's code at digests of one byte, at natural items and the length of the pair. -/
abbrev pairCode : CommitmentCode := treeCode 0 1 .nat 2

/-- The receipt of the provider at the tree's code and the pair. -/
abbrev pairReceipt (types : List TypeDecl) (handles openings : Nat) : Package :=
  receiptPackage types (vocabulary 1).functions (vocabulary 1).operations handles openings pair
    (digest 1) (openedType 1 .nat 1)

/-- The answers of the provider at the tree's code and the pair. -/
abbrev pairAnswers (handles openings : Nat) : Package :=
  answerPackage [] (vocabulary 1).functions (vocabulary 1).operations handles openings pair
    (digest 1) (openedType 1 .nat 1) .nat 2

/-- The state of the provider at the tree's code. -/
abbrev pairState (handles openings : Nat) : Ty :=
  providerState (digest 1) (openedType 1 .nat 1) handles openings

/-! ## The packages -/

example : (pairReceipt [] 2 2).check = .ok () := by decide +kernel
example : (pairAnswers 2 2).check = .ok () := by decide +kernel
example : (pairReceipt [] 2 2).makesNoHandle = false := by decide +kernel
example : (pairAnswers 2 2).makesNoHandle = true := by decide +kernel

/-! ## The verifier that the reader gives -/

/-- The declarations of the line's unit and of the tree's unit at one byte, and the kind. -/
def joint : Vocabulary :=
  ⟨[], [QuodLibrary.Transport.slot, QuodLibrary.Transport.chunked],
    [QuodLibrary.Transport.hash 1 1, leafHash 1, nodeHash 1], [pair]⟩

example : joint.check = .ok () := by decide +kernel

/-- A handle of the kind. -/
def pairHandle : Ty := .handle pair.key [] []

/-- The transcript of the stage: the handle and a position drawn. -/
def transcript : Ty := .tuple [pairHandle, .bounded (.literal 2)]

/-- A hearer that hears the handle of a vector and draws a position. -/
def hearer : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit], transcript,
          ⟨[Core.coin.key, .ofKind pair.key .receive], []⟩⟩
        body := .mk [
          .op pairHandle (.ofKind pair.key .receive) ⟨[], []⟩ [],
          .op (.bounded (.literal 2)) Core.coin.key ⟨[], [.bounded (.literal 2)]⟩ [],
          .compute transcript (.tuple [1, 0])] 0 } 0 [] [] [] []

/-- A decision that asks the vector at the position drawn. -/
def decision : Resolved :=
  .mk { vocabulary := joint
        families := []
        interfaces := []
        slots := []
        packages := []
        signature := ⟨0, [Core.unit, transcript], Core.unit, ⟨[.ofKind pair.key .query], []⟩⟩
        body := .mk [
          .compute pairHandle (.project 0 0),
          .compute (.bounded (.literal 2)) (.project 1 1),
          .op .nat (.ofKind pair.key .query) ⟨[], []⟩ [1, 0],
          .compute Core.unit (.tuple [])] 0 } 0 [] [] [] []

/-- The signature of the stage. -/
def stage : DescriptionSignature :=
  ⟨0, [], Core.unit, Core.unit, transcript, ⟨[.ofKind pair.key .query], []⟩⟩

/-- The reader at a slot of one byte, one slot, digests of one byte, at most one handle and two
openings of it. -/
def reader : DeploymentReader := providerReader 1 1 1 1 2

/-- The deployment over the line with the tree provider for the kind. -/
def deployment : Deployment := providerDeployment [] 0 1 1 pair.key

/-- The verifier that the reader gives. -/
def verify : Option Resolved := reader.verifier deployment [] stage hearer decision

example : reader.reads deployment = true := by decide
example : verify.isSome = true := by decide +kernel
example : verify.any (·.linked joint) = true := by decide +kernel
-- The verifier is checked code; it holds the receipt, which makes handles.
example : verify.any (·.checked joint) = true := by decide +kernel
example : verify.any (·.makesNoHandle) = false := by decide +kernel
-- Its operations hold no query of the kind, which the receipt and the answers serve, so it
-- reads the world's table rightly and the laws of safety and totality reach it.
example : verify.any Demonstrandum.Execution.readsRightly = true := by decide +kernel

/-- The hearing and the decision under the provider, as the line's wrapper holds them. -/
def fillers : List Resolved :=
  match verify with
  | some (.mk _ _ _ _ [(.mk _ _ _ _ slots _, _), _] _) => slots.map (·.1)
  | _ => []

-- The hearing under the receipt and the decision under the answers are checked code; the
-- hearing makes handles, and the decision makes none.
example : (fillers[0]?).any (·.checked joint) = true := by decide +kernel
example : (fillers[1]?).any (·.checked joint) = true := by decide +kernel
example : (fillers[0]?).any (·.makesNoHandle) = false := by decide +kernel
example : (fillers[1]?).any (·.makesNoHandle) = true := by decide +kernel

-- The reader serves the kind, and not a kind whose length is a static parameter.
example : reader.serves deployment pair = true := by decide
example : reader.serves deployment { pair with
    statics := ⟨1, []⟩
    payload := .sequence .nat (.parameter 0)
    index := .bounded (.parameter 0)
    readArgs := ⟨[.parameter 0], [.nat]⟩ } = false := by decide

/-- The registry of the reader. -/
def registry : Deployments := .ofReaders [reader]

example : (registry.verifier deployment [] stage hearer decision).isSome = true := by
  decide +kernel
-- Refused: the registry gives no verifier where the kind of the decision's vocabulary is not
-- served.
example : (registry.verifier deployment [] stage hearer
    (.mk { (match decision with | .mk code .. => code) with
      vocabulary := { joint with kinds := [{ pair with read := key% "pair.first" }] } }
      0 [] [] [] [])).isSome = false := by
  decide +kernel

/-! ## The reader in the unit's record

The record of the tree's unit with its reader, beside the line's unit, supplies the registry of a
library: the line's reader does not read a deployment that chooses a provider, and the tree's
does. -/

/-- The library of the line's unit and of the tree's unit with its reader, at the kind. -/
def withReaders : Library joint where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entry _ 1 1, entryWithReader _ 1 1 1 1 2]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

example : (QuodLibrary.Transport.lineReader 1 1).reads deployment = false := by decide
example : ((Deployments.ofReaders withReaders.deploymentReaders).reader? deployment).any
    (·.serves deployment pair) = true := by decide
example : ((Deployments.ofReaders withReaders.deploymentReaders).verifier deployment [] stage
    hearer decision).isSome = true := by decide +kernel

/-! ## What the reader serves, in the theory

Every label of the kind that the vocabulary admits is a label of the serving of the kind's
vectors, at the depth of the kind's length, which is the least depth whose tree holds it; a
label of the kind at a static natural is not admitted, and not served. -/

example : servesItems joint pair.key ⟨pair.key, [], []⟩ = true := by decide +kernel
example : vectorDepth joint ⟨pair.key, [], []⟩ = depthOf 2 :=
  vectorDepth_of_vectorKind (item := .nat) (by decide) (by decide +kernel)
example : depthOf 5 = Nat.clog 2 5 := depthOf_eq_clog 5
-- Refused: a label of the kind at a static natural.
example : servesItems joint pair.key ⟨pair.key, [3], []⟩ = false := by decide +kernel

/-! ## The answers, run -/

/-- The vocabulary of the packages. -/
abbrev packaged : Vocabulary := providerVocabulary [] (QuodLibrary.Tree.vocabulary 1).functions
    (QuodLibrary.Tree.vocabulary 1).operations pair

/-- An interpretation of the vocabulary of the packages, with the tree's functions. -/
def interpretation : Interpretation packaged where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := (QuodLibrary.Tree.entry (fun _ => Unit) 1).functions
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)

/-- The state of the provider at two handles of two openings each. -/
def state : Ty := pairState 2 2

/-- Code that asks the query through a handle at a position, under the answers from a state. -/
def asking : Resolved :=
  .mk { vocabulary := packaged
        families := []
        interfaces := []
        slots := []
        packages := [(pairAnswers 2 2).signature]
        signature := ⟨0, [pairHandle, .bounded (.literal 2), state], .tuple [.nat, state],
          ⟨[], []⟩⟩
        body := .mk [
          .run (.tuple [.nat, state])
            (.mk [.op .nat (.ofKind pair.key .query) ⟨[], []⟩ [2, 1]] 0) 0 [] [] 0] 0 }
    0 [] [] [] [(.mk (pairAnswers 2 2) 0 [] [] [] [], [])]

example : (match asking with | .mk code .. => code).check = .ok () := by decide +kernel

/-- A digest of one byte. -/
def digestValue (byte : Nat) : Val (fun _ => Unit) := .sequence #[.nat byte]

/-- An opening of a position with a leaf, and one sibling. -/
def openingValue (position leaf : Nat) : Val (fun _ => Unit) :=
  .tuple [.nat position, .nat leaf, .sequence #[digestValue 0]]

/-- Two handles of the root 7: the first opened at the position 0 twice, the second at 1 and
at 0. -/
def twoHandles : Val (fun _ => Unit) :=
  .tuple [.nat 2,
    .sequence #[.inject 1 (digestValue 7), .inject 1 (digestValue 7)],
    .sequence #[.inject 1 (.sequence #[openingValue 0 10, openingValue 0 11]),
      .inject 1 (.sequence #[openingValue 1 21, openingValue 0 20])]]

/-- One handle of the root 7, opened at the position 0 twice, and no second handle. -/
def oneHandle : Val (fun _ => Unit) :=
  .tuple [.nat 1,
    .sequence #[.inject 1 (digestValue 7), .inject 0 (.tuple [])],
    .sequence #[.inject 1 (.sequence #[openingValue 0 10, openingValue 0 11]),
      .inject 0 (.tuple [])]]

/-- The handle of the kind that a natural names. -/
def named (name : Nat) : Val (fun _ => Unit) := .handle pair.key [] [] name

-- Through the second handle at the position 0: its own opening there answers, though the first
-- handle, of the same root, holds the position first with another item.
example : meaning interpretation asking [] [named 1, .nat 0, twoHandles] =
    pure (.tuple [.nat 20, twoHandles]) := by
  kernel_rfl
-- Through the first handle at the position 0: the first of its two openings there.
example : meaning interpretation asking [] [named 0, .nat 0, twoHandles] =
    pure (.tuple [.nat 10, twoHandles]) := by
  kernel_rfl
-- At the position 1, the second handle's openings hold it.
example : meaning interpretation asking [] [named 1, .nat 1, twoHandles] =
    pure (.tuple [.nat 21, twoHandles]) := by
  kernel_rfl
-- Refused: no opening at the first name holds the position 1, though the second handle, of
-- the same root, holds it.
example : meaning interpretation asking [] [named 0, .nat 1, twoHandles] = exit .reject :=
  eq_exit_of_exitAt (by kernel_rfl)
-- Refused: no opening at the name holds the position 1.
example : meaning interpretation asking [] [named 0, .nat 1, oneHandle] = exit .reject :=
  eq_exit_of_exitAt (by kernel_rfl)
-- Refused: the name 1 holds no opening.
example : meaning interpretation asking [] [named 1, .nat 0, oneHandle] = exit .reject :=
  eq_exit_of_exitAt (by kernel_rfl)

/-! ## What the receipt owes -/

/-- The receipt at one handle. -/
def receiptInHand : ResolvedPackage := .mk (pairReceipt [] 1 1) 0 [] [] [] []

/-- The core's update of the commitments at a bound with the root heard, at the count: what the
receipt's put gives, a fault where the commitments or the root are not values of their types. -/
abbrev updated (env : Environment interpretation) (handles count : Nat)
    (roots root : Val interpretation.carrier) : Except Ending (Val interpretation.carrier) :=
  interpretation.apply Core.sequenceUpdate.key
    ⟨[handles], [Ty.family [] env.families [] (commitmentSlot (digest 1))]⟩
    [roots, .nat count, .inject 1 root]

/-- The receipt at the count 0: it hears a root through `receive` and replies the handle 0,
with the count 1 and the commitments with the root heard at the position 0, by the core's
update. -/
theorem receive_atZero (env : Environment interpretation) (naturals : List Nat)
    (counted : naturals = []) (roots table : Val interpretation.carrier)
    (values : List (Val interpretation.carrier))
    (held : values = [.tuple [.nat 0, roots, table]]) :
    evalBody interpretation env naturals (receiveBody (digest 1) (openedType 1 .nat 1) 1 1 pair) []
        values =
      evalOperation interpretation env [] []
          [table, roots, .nat 0, .tuple [.nat 0, roots, table]]
          Core.receive.key ⟨[], [digest 1]⟩ [] >>= fun root =>
        orEnd (updated env 1 0 roots root) >>= fun stored =>
        pure (.tuple [.tuple [.nat 1, stored, table], .handle pair.key [] [] 0]) := by
  subst counted held
  kernel_rfl

/-- What follows the commitment heard in the receipt's body: the statements after the three
reads of the state and the hearing, and the position of the result. -/
def afterHeard : List Statement × Nat :=
  match receiveBody (digest 1) (openedType 1 .nat 1) 1 1 pair with
  | .mk statements result => (statements.drop 4, result)

/-- The receipt past the bound hears a root and then goes on at what follows it. -/
theorem receive_pastBound (env : Environment interpretation) (naturals : List Nat)
    (counted : naturals = []) (roots table : Val interpretation.carrier)
    (values : List (Val interpretation.carrier))
    (held : values = [.tuple [.nat 1, roots, table]]) :
    evalBody interpretation env naturals (receiveBody (digest 1) (openedType 1 .nat 1) 1 1 pair) []
        values =
      evalOperation interpretation env [] [] [table, roots, .nat 1, .tuple [.nat 1, roots, table]]
          Core.receive.key ⟨[], [digest 1]⟩ [] >>= fun root =>
        evalStatements interpretation env [] afterHeard.1 afterHeard.2 []
          [root, table, roots, .nat 1, .tuple [.nat 1, roots, table]] := by
  subst counted held
  kernel_rfl

/-- What follows the root past the bound is a rejection: the put at the count 1 of one slot. -/
theorem past_rejects (env : Environment interpretation)
    (root roots table : Val interpretation.carrier) :
    evalStatements interpretation env [] afterHeard.1 afterHeard.2 []
        [root, table, roots, .nat 1, .tuple [.nat 1, roots, table]] =
      exit .reject :=
  eq_exit_of_exitAt (by kernel_rfl)

-- The run of the receipt's code at the count 0, at the state as a value: what the interpreter
-- at the receipt's body gives there.
example (env : Environment interpretation) (roots table : Val interpretation.carrier) :
    (receiveCode (digest 1) (openedType 1 .nat 1) 1 1 pair
        (.tuple [.nat 0, roots, table])).run interpretation env [] [] =
      evalOperation interpretation env [] []
          [table, roots, .nat 0, .tuple [.nat 0, roots, table]]
          Core.receive.key ⟨[], [digest 1]⟩ [] >>= fun root =>
        orEnd (updated env 1 0 roots root) >>= fun stored =>
        pure (.tuple [.tuple [.nat 1, stored, table], .handle pair.key [] [] 0]) :=
  (receiveBody_run interpretation env [] [] _ _ 1 1 pair _).symm.trans
    (receive_atZero env [] rfl roots table _ rfl)

/-- Two handles' commitments: the root 7 at the first, none at the second. -/
def firstMade : Val interpretation.carrier :=
  .sequence #[.inject 1 (digestValue 7), .inject 0 (.tuple [])]

-- At two handles, the receipt at the count 1 puts the root heard at 1 by the core's update, and
-- replies the handle 1; the update at a root heard keeps the root at 0 and puts that root at 1.
-- The control: commitments that are not of their type are a fault.
example (env : Environment interpretation) (table : Val interpretation.carrier) :
    evalBody interpretation env [] (receiveBody (digest 1) (openedType 1 .nat 1) 2 2 pair) []
        [.tuple [.nat 1, firstMade, table]] =
      evalOperation interpretation env [] []
          [table, firstMade, .nat 1, .tuple [.nat 1, firstMade, table]]
          Core.receive.key ⟨[], [digest 1]⟩ [] >>= fun root =>
        orEnd (updated env 2 1 firstMade root) >>= fun stored =>
        pure (.tuple [.tuple [.nat 2, stored, table], .handle pair.key [] [] 1]) := by
  kernel_rfl
example (env : Environment interpretation) :
    updated env 2 1 firstMade (digestValue 9) =
      .ok (.sequence #[.inject 1 (digestValue 7), .inject 1 (digestValue 9)]) := by
  kernel_rfl
example (env : Environment interpretation) :
    updated env 2 1 (.sequence #[.nat 7, .inject 0 (.tuple [])]) (digestValue 9) =
      .error .fault := by
  kernel_rfl

-- At two handles of two openings each, the openings heard after the hearer are the first
-- handle's two, then the second's, in the order heard.
example (env : Environment interpretation) (values : List (Val interpretation.carrier)) :
    evalBody interpretation env []
        ((openingsArm (openedType 1 .nat 1) 2 2 2 (V := Nat)).body 0) [] values =
      evalOperation interpretation env [] [] values Core.receive.key
          ⟨[], [openedType 1 .nat 1]⟩ [] >>= fun first =>
        evalOperation interpretation env [] [] values Core.receive.key
          ⟨[], [openedType 1 .nat 1]⟩ [] >>= fun second =>
        evalOperation interpretation env [] [] values Core.receive.key
          ⟨[], [openedType 1 .nat 1]⟩ [] >>= fun third =>
        evalOperation interpretation env [] [] values Core.receive.key
          ⟨[], [openedType 1 .nat 1]⟩ [] >>= fun fourth =>
        pure (.sequence #[.inject 1 (.sequence #[first, second]),
          .inject 1 (.sequence #[third, fourth])]) := by
  kernel_rfl

/-- The names that are permitted: those of the kind below the bound of one handle. -/
def permitted (label : OracleLabel) (name : Nat) : Prop :=
  label = ⟨pair.key, [], []⟩ ∧ name < 1

/-- A state of the provider whose count is at most the bound. -/
def countsWithin (state : Val interpretation.carrier) : Prop :=
  ∃ count roots table, state = .tuple [.nat count, roots, table] ∧ count ≤ 1

/-- **What the receipt owes**, at the names of the kind below the bound and the states whose
count is at most the bound: its receipt hears a root, keeps it with the openings held, makes the
handle that the count names, which is permitted, and counts on; past the bound it rejects; it
passes every other operation on. -/
theorem receipt_owes (sizes : List Nat) (values : List (Val interpretation.carrier))
    (handler : PackageHandler interpretation)
    (installed : packageMeaning interpretation receiptInHand sizes values = .ok handler) :
    Provenance.Owes permitted countsWithin handler := by
  simp only [receiptInHand, packageMeaning, evalPackage, Nat.zero_le, ↓reduceIte] at installed
  split at installed
  case isFalse => cases installed
  rename_i condition
  simp only [Bool.and_eq_true, beq_iff_eq, List.length_drop] at condition
  obtain rfl : sizes = [] := List.eq_nil_of_length_eq_zero condition.1.2
  obtain rfl : values = [] := List.eq_nil_of_length_eq_zero condition.2
  injection installed with installed
  subst installed
  rintro ⟨declaration, naturals, types, admitted, arguments⟩ known state stateKnown
    ⟨count, roots, table, rfl, atMost⟩
  dsimp only [StateT.run_mk]
  split
  · exact Provenance.Complies.map (Provenance.Complies.request known)
      fun reply replyKnown => ⟨replyKnown, stateKnown, count, roots, table, rfl, atMost⟩
  · rename_i body found
    simp only [Package.body?, Option.map_eq_some_iff] at found
    obtain ⟨entry, foundEntry, rfl⟩ := found
    have keyIs : entry.1 = declaration.key := by simpa using List.find?_some foundEntry
    have member := List.mem_of_find?_eq_some foundEntry
    simp only [pairReceipt, receiptPackage, List.mem_cons, List.not_mem_nil, or_false] at member
    have kindIs : packaged.kind? pair.key = some pair := by decide +kernel
    subst member
    obtain ⟨kind, kindFound, declared⟩ := Operation.declared_kind (I := interpretation)
      ⟨declaration, naturals, types, admitted, arguments⟩ keyIs.symm
    cases kindFound.symm.trans kindIs
    change declaration = pair.operation .receive at declared
    subst declared
    simp only [admits, Bool.and_eq_true, beq_iff_eq] at admitted
    obtain rfl : naturals = [] := List.eq_nil_of_length_eq_zero admitted.1.1.2
    obtain rfl : types = [] := List.eq_nil_of_length_eq_zero
      (length_of_admitsTypes _ _ admitted.1.2)
    have rootsKnown : Provenance.Known permitted roots := stateKnown.2.1
    have tableKnown : Provenance.Known permitted table := stateKnown.2.2.1
    change Provenance.Complies _ _ (evalBody interpretation _ _ _ _ _ >>= _)
    dsimp only
    obtain _ | _ | count := count
    · rw [receive_atZero _ _ (by rfl) roots table _ (by rfl), bind_assoc]
      refine Provenance.Complies.bind (Provenance.operation
        ⟨tableKnown, rootsKnown, trivial, stateKnown, trivial⟩) fun root rootKnown => ?_
      rw [bind_assoc]
      refine Provenance.Complies.bind (Provenance.Complies.orEnd fun stored ran =>
        Provenance.applied (I := interpretation) (d := Core.sequenceUpdate)
          (xs := [roots, .nat 0, .inject 1 root]) (by decide +kernel)
          (fun position data => by
            cases position <;> simp [Provenance.requiresData, Core.sequenceUpdate,
              Core.anyItem, TypeClass.isData] at data)
          ⟨rootsKnown, trivial, rootKnown, trivial⟩ ran)
        fun stored storedKnown => ?_
      simp only [pure_bind]
      refine Provenance.Complies.map (Provenance.Complies.orEnd fun reply decoded => ?_)
        fun reply known => ⟨known, ⟨trivial, storedKnown, tableKnown, trivial⟩,
          1, stored, table, rfl, Nat.le_refl 1⟩
      rw [Provenance.reencode _ _ reply (some_of_inScope decoded)]
      exact ⟨rfl, Nat.zero_lt_one⟩
    · rw [receive_pastBound _ _ (by rfl) roots table _ (by rfl), bind_assoc]
      refine Provenance.Complies.bind (Provenance.operation
        ⟨tableKnown, rootsKnown, trivial, stateKnown, trivial⟩) fun _ _ => ?_
      rw [past_rejects, exit_bind]
      exact Provenance.Complies.exit
    · omega

/-! ## The law of the provider's code at the tree

The law at the verifier that the reader gives, at the view of a model of the line's hash and the
tree's hash over the line's unit, the tree's unit and the kind; and a control: a receipt that
names a handle by the count after it, at which the law fails, since the hearing over chunks ends,
on a root, a coin and two openings, with a transcript whose handle names no handle made. -/

/-- A unit that owns the kind. -/
def pairUnit : UnitSpec (fun _ => Unit) where
  declarations := ⟨⟨key% "pair", 1⟩, ⟨[], [], [], [pair]⟩, ⟨[], [], [], [pair]⟩⟩
  functions := ()

/-- The library of the line's unit, the tree's unit and the kind's. -/
def installedLibrary : Library joint where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [QuodLibrary.Transport.entry _ 1 1, QuodLibrary.Tree.entry _ 1, pairUnit]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)
  supplied := by decide +kernel

abbrev L := installedLibrary.interpretation

theorem lawPlain (key : Key) : joint.coinType key = false := by
  simp [Vocabulary.coinType, Vocabulary.type?, joint]

theorem lawHash : joint.operationInScope? (QuodLibrary.Transport.hash 1 1).key =
    some (QuodLibrary.Transport.hash 1 1) := by
  decide +kernel

theorem lawLeaf : joint.operationInScope? (leafHash 1).key = some (leafHash 1) := by
  decide +kernel

theorem lawNode : joint.operationInScope? (nodeHash 1).key = some (nodeHash 1) := by
  decide +kernel

/-- The model of the line's hash and the tree's hash, as a table of two services. -/
noncomputable def lawTable :
    ProviderTable joint ByteArray (QuodLibrary.Transport.Seed 1 1) (Asked 1) (Digest 1) where
  library := installedLibrary
  sampling := ⟨fun key declared => absurd declared (by simp [lawPlain])⟩
  lineName := key% "line"
  lineCharge := key% "line"
  linePorts := [QuodLibrary.Transport.port 1 1]
  linePort := QuodLibrary.Transport.linePort L lawHash
  hashName := key% "tree"
  hashCharge := key% "tree"
  hashPorts := [leafPort 1, nodePort 1]
  hashPort := treePort L lawLeaf lawNode

theorem lawTableValid : lawTable.assembly.valid = true := by decide +kernel

/-- The installation of the tree's unit at the library. -/
theorem lawInstalled : TreeInstallation L 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The verifier in hand at the kind, as the reader gives it. -/
def inHand : Resolved :=
  (providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 1 2 stage hearer decision pair .nat 2).get (by
      decide +kernel)

theorem inHand_some : providerInHand (treeCode 0 1 .nat 2) [] 0 1 1 1 2 stage hearer decision pair
    .nat 2 =
    some inHand :=
  (Option.some_get _).symm

/-- The hearing of an operation performed. -/
theorem hearingOfBy_perform {Message β : Type} (read : Reader L Message) (operation : Operation L)
    (change : El L.carrier operation.reply → β) :
    hearingOfBy L read (change <$> perform operation) =
      hearingAtBy L read operation fun reply => .done (change reply) := rfl

/-- The label of the kind. -/
def pairLabel : OracleLabel := ⟨pair.key, [], []⟩

/-- The openings of each handle: two at the label of the pair. -/
abbrev lawMost : OracleLabel → Nat := openingsAt pairLabel 2

/-- The tree provider at chunks at the law's table. -/
noncomputable abbrev lawProvider := treeProvider lawTable.library.interpretation 0 1

/-- The tree's read-back at the label of the pair. -/
noncomputable abbrev lawBack := heardBack lawTable.library.interpretation 0 (Ty.eval [] [] [] .nat)
    1 pairLabel 1

/-- What the hearer hears at a place: the commitment of the kind first, and then nothing more. -/
def hearerKinds (_ : El L.carrier (stage.claim.eval [] [] []))
    (before : List (Heard (List UInt8) OracleLabel (Name OracleLabel))) :
    Option (Option OracleLabel) :=
  match before with
  | [] => some (some pairLabel)
  | _ => none

/-- **The hearer's kinds are fixed by place**: it hears the commitment of the kind, then draws
its coin and ends. -/
theorem hearer_kinds :
    (namesOf L 0 hearer decision [] (stage.claim.eval [] [] [])).KindsByPlace hearerKinds := by
  intro stated
  simp only [namesOf]
  unfold hearer
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  simp only [List.length_cons, List.length_nil]
  rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
  simp only [evalBody_mk, evalStatements_cons, evalStatement_op, evalStatements_nil]
  rw [hearingOfBy_bind]
  unfold evalOperation
  split
  · rename_i operation built
    cases built
    rw [hearingOfBy_perform, hearingAtBy_bind]
    unfold hearingAtBy
    rw [ite_eq_left_of_eq_true _ _ (by decide)]
    refine ⟨some pairLabel, rfl, fun message => ⟨fun other => ?_, ?_⟩⟩
    · dsimp only
      split
      · rename_i value found
        exact absurd ((heardChunk_handle L 0 pairLabel message other).symm.trans found)
          (by simp)
      · rfl
    · dsimp only
      split
      · simp only [Hearing.bind]
        rw [hearingOfBy_bind]
        split
        · rename_i operation built
          cases built
          rw [hearingOfBy_perform, hearingAtBy_bind]
          exact fun _ => rfl
        · trivial
      · trivial
  · trivial

/-- The hearer hears at most one commitment, as many as the receipt keeps handles. -/
theorem hearer_handlesAtMost (stated : El L.carrier (stage.claim.eval [] [] [])) :
    ((namesOf L 0 hearer decision [] _).hearing stated).HandlesAtMost 1 := by
  simp only [namesOf]
  unfold hearer
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  simp only [List.length_cons, List.length_nil]
  rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
  simp only [evalBody_mk, evalStatements_cons, evalStatement_op, evalStatements_nil]
  rw [hearingOfBy_bind]
  unfold evalOperation
  split
  · rename_i operation built
    cases built
    rw [hearingOfBy_perform, hearingAtBy_bind]
    unfold hearingAtBy
    rw [ite_eq_left_of_eq_true _ _ (by decide)]
    refine ⟨fun chunk => ?_, fun label name => ⟨fun zero => absurd zero (by decide), ?_⟩⟩ <;>
    · dsimp only
      split
      · simp only [Hearing.bind]
        rw [hearingOfBy_bind]
        split
        · rename_i operation built
          cases built
          rw [hearingOfBy_perform, hearingAtBy_bind]
          exact fun _ => trivial
        · trivial
      · trivial
  · trivial

/-- The formats of the test read nothing, so they accept nothing but what they write. -/
theorem unwritten_canonical : L.formats.canonical 0 := by
  intro key bytes value rest found
  cases found

/-- The format of a natural reads back what it writes. -/
theorem nat_readsBack (value : El L.carrier ((Ty.nat).eval [] [] [])) :
    readValue L.formats 0 ((Ty.nat).eval [] [] [])
        (writeValue L.formats 0 ((Ty.nat).eval [] [] []) value) = some (value, []) := by
  change readValue L.formats 0 .nat (writeValue L.formats 0 .nat value) = some (value, [])
  have read := Quod.Datum.Bytes.readNatural_writeNatural value []
  rw [List.append_nil] at read
  exact read

/-- The coins of the model are drawn by the uniform sampler of every coin type. -/
@[instance_reducible]
noncomputable def lawCoins (type : CoinTypeOf joint) :
    SampleableType (CoinOf lawTable.library.interpretation type) :=
  lawTable.sampling.uniform type

/-- The claim of the stage. -/
abbrev stated : GroundTy := stage.claim.eval [] [] []

/-- Two claims of the stage are equal: the claim is the unit. -/
@[instance_reducible]
def statedEquality : DecidableEq (El lawTable.library.interpretation.carrier stated) :=
  fun _ _ => isTrue rfl

attribute [local instance] lawCoins statedEquality

/-- A claim of the stage is written one to one: it is the unit. -/
theorem stated_written : Function.Injective (writeValue L.formats 0 stated) :=
  fun _ _ _ => rfl

/-- The line of tagged claims and chunks at the root of the verifier in hand. -/
noncomputable def lawLine : Line (List UInt8 × El L.carrier stated) (List UInt8) ByteArray :=
  Line.ofInjective (taggedLine L (providerRoot (treeCode 0 1 .nat 2) [] 0 1 1 1 2 stage hearer
      decision pair .nat 2)
    0 [] stated) (taggedLine_injective L _ 0 [] stated stated_written)

/-- **The law at the verifier that the reader gives.** -/
noncomputable def lawInstance : ProviderCodeLaw lawTable lawProvider lawBack lawMost 0
    hearer decision
    (hearingUnder pairCode joint stage hearer (receiptOf pairCode joint 1 2 pair) 1 2)
    inHand [] stated lawLine :=
  treeCodeLaw lawTable lawTableValid lawHash rfl (List.Mem.head _) lawInstalled lawLeaf lawNode
    rfl [] 0 1 2 stage hearer decision pair .nat 2 (by decide) inHand inHand_some
    (by decide +kernel) [] rfl _ rfl
    (by decide +kernel) (by decide +kernel)
    lawLine rfl hearerKinds hearer_kinds hearer_handlesAtMost unwritten_canonical nat_readsBack

-- The entry at the tree, from the law that the reader's verifier obeys: the game of soundness
-- of the verifier in hand routes to the non-interactive game over the hearing of wire messages
-- at tagged claims, at the view of the two services.
noncomputable example (ratio : ENNReal) (within : SlotsWithin lawTable ratio)
    (relation : Resolved) (witness : GroundTy) :
    Route (lawTable.model.sound inHand relation [] stated .bytes witness)
      [lawProvider.nonInteractiveOver lawMost (taggedNames lawTable 0 hearer decision [] stated)
        (taggedWire lawTable lawProvider lawBack 0
          (hearingUnder pairCode joint stage hearer (receiptOf pairCode joint 1 2 pair) 1 2) []
          stated) lawLine
        (lineSlots lawTable ratio within) (Asked 1 →ₒ Digest 1).randomOracle ∅
        [(treeHashed, fun _ => true)]
        (taggedValid lawTable.library.interpretation relation [] stated witness)] :=
  providerEntry lawTableValid lawInstance treeHashed (by decide) ratio within relation witness

/-- A chunk of a value at a type, where the value reads at it. -/
def chunkOf (type : GroundTy) (value : Val L.carrier) : List UInt8 :=
  match decode L.carrier type value with
  | some typed => writeValue L.formats 0 type typed
  | none => []

/-- The coin type of a position below two. -/
def positionCoin : CoinTypeOf joint := ⟨.bounded 2, by decide⟩

/-- A root, the position 0 drawn, and two openings of the position 0. -/
def rootCoinOpenings : Path (List UInt8) (CoinTypeOf joint) (CoinOf L) :=
  [.heard (chunkOf (digestType 1) (.sequence #[.nat 7])),
    .coin positionCoin (0 : Fin 2),
    .heard (chunkOf ((openedType 1 .nat 1).eval [] [] [])
      (.tuple [.nat 0, .nat 10, .sequence #[.sequence #[.nat 0]]])),
    .heard (chunkOf ((openedType 1 .nat 1).eval [] [] [])
      (.tuple [.nat 0, .nat 11, .sequence #[.sequence #[.nat 0]]]))]

-- The hearing of wire messages of the reader's receipt, on a root, a position drawn and two
-- openings, ends with a transcript of the compiled interaction.
example :
    (match (wireHearing lawTable lawProvider lawBack 0
        (hearingUnder pairCode joint stage hearer (receiptOf pairCode joint 1 2 pair) 1 2)
        [] (stage.claim.eval [] [] []) ()).advance rootCoinOpenings with
      | some (.done _) => true
      | _ => false) = true := by
  decide +kernel

/-- The chunk of the opening that the code's value of an opening reads as. -/
def openingOf (value : Val L.carrier) : List UInt8 :=
  ((decode L.carrier (.tuple [.nat, Ty.eval [] [] [] .nat, .sequence 1 fun _ => digestType 1])
    value).map (treeOpened L 0 (Ty.eval [] [] [] .nat) 1)).getD []

/-- What the compiled hearing hears where the hearing of wire messages hears `rootCoinOpenings`:
the commitment of the root at the kind's label, the position drawn, and the chunks of the two
openings. -/
def compiledPath : Path (Heard (List UInt8) OracleLabel fun _ => Digest 1) (CoinTypeOf joint)
    (CoinOf L) :=
  [.heard (.oracle pairLabel fun _ => 7),
    .coin positionCoin (0 : Fin 2),
    .heard (.plain (openingOf (.tuple [.nat 0, .nat 10, .sequence #[.sequence #[.nat 0]]]))),
    .heard (.plain (openingOf (.tuple [.nat 0, .nat 11, .sequence #[.sequence #[.nat 0]]])))]


/-- A handle as its label and the bytes of its digest. -/
def handleBytes (handle : (_ : OracleLabel) × Digest 1) : OracleLabel × List Nat :=
  (handle.1, List.ofFn fun index => (handle.2 index).val)

-- The compiled hearing ends on that path, with the handles and the openings that the hearing of
-- wire messages gives on `rootCoinOpenings`.
example :
    (match (wireHearing lawTable lawProvider lawBack 0
        (hearingUnder pairCode joint stage hearer (receiptOf pairCode joint 1 2 pair) 1 2)
        [] stated ()).advance rootCoinOpenings,
      (compiledHearing lawTable lawProvider lawMost 0 hearer decision [] stated ()).advance
        compiledPath with
      | some (.done wired), some (.done compiled) =>
        decide (wired.1.2.map handleBytes = compiled.1.2.map handleBytes ∧ wired.2 = compiled.2)
      | _, _ => false) = true := by
  decide +kernel

/-- The code of a receipt that names a handle by the count after, over the state: the receipt's
code with the handle named by the natural that the put gives. -/
def nextCode {V : Type} (held : V) : Binders.Code V :=
  .compute .nat (.project held 0) fun count =>
  .compute (commitmentsType (digest 1) 1) (.project held 1) fun commitments =>
  .compute (tableType (openedType 1 .nat 1) 1 2) (.project held 2) fun table =>
  .op (digest 1) Core.receive.key ⟨[], [digest 1]⟩ [] fun heard =>
  .compute (commitmentSlot (digest 1)) (.inject 1 heard) fun slot =>
  putCode (commitmentSlot (digest 1)) (.literal 1) commitments count slot fun put =>
  .compute .nat (.project put 0) fun next =>
  .compute (commitmentsType (digest 1) 1) (.project put 1) fun stored =>
  .compute pair.handle (.namedHandle pair.key ⟨[], []⟩ next) fun handle =>
  .compute (pairState 1 2) (.tuple [next, stored, table]) fun after =>
  .compute (.tuple [pairState 1 2, pair.handle]) (.tuple [after, handle]) .ret

/-- The receipt that names by the count after. -/
def nextReceipt : ResolvedPackage :=
  .mk { pairReceipt joint.types 1 2 with
    operations := [(.ofKind pair.key .receive, (nextCode (V := Nat) 0).body 1)] }
    0 [] [] [] []

-- At the receipt that names by the count after, the same path is a rejection: what the hearing
-- gives names a handle that was not made, so it reads back as nothing. A rejection asks nothing
-- of the compiled hearing.
example :
    (match (wireHearing lawTable lawProvider lawBack 0
        (hearingUnder pairCode joint stage hearer nextReceipt 1 2) []
        (stage.claim.eval [] [] []) ()).advance rootCoinOpenings with
      | some .reject => true
      | _ => false) = true := by
  decide +kernel

/-- The kind of node at the root of a hearing. -/
def rootNode {Message CoinType : Type} {Coin : CoinType → Type} {Transcript : Type} :
    Hearing Message CoinType Coin Transcript → Nat
  | .done _ => 0
  | .reject => 1
  | .hear _ => 2
  | .coin _ _ => 3

/-- A hearing read through another has the same kind of node at its root. -/
theorem rootNode_reads {Other Message CoinType : Type} {Coin : CoinType → Type}
    {Transcript : Type} {other : Hearing Other CoinType Coin Transcript}
    {hearing : Hearing Message CoinType Coin Transcript} (reads : Hearing.Reads other hearing) :
    rootNode other = rootNode hearing := by
  cases reads <;> rfl

/-- The stage's hearer hears one value: the commitment of the kind. -/
theorem hearer_heardAtMost (stated : El L.carrier (stage.claim.eval [] [] [])) :
    ((namesOf L 0 hearer decision [] _).hearing stated).heardAtMost 1 := by
  simp only [namesOf]
  unfold hearer
  rw [meaning_mk]
  simp only [Nat.zero_le, ↓reduceIte, List.take_zero, List.drop_zero, meanings_nil,
    packageMeanings_nil, List.map_nil]
  unfold eval
  simp only [List.length_cons, List.length_nil]
  rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
  simp only [evalBody_mk, evalStatements_cons, evalStatement_op, evalStatements_nil]
  rw [hearingOfBy_bind]
  unfold evalOperation
  split
  · rename_i operation built
    cases built
    rw [hearingOfBy_perform, hearingAtBy_bind]
    unfold hearingAtBy
    rw [ite_eq_left_of_eq_true _ _ (by decide)]
    intro message
    dsimp only
    split
    · simp only [Hearing.bind]
      rw [hearingOfBy_bind]
      split
      · rename_i operation built
        cases built
        rw [hearingOfBy_perform, hearingAtBy_bind]
        exact fun _ => trivial
      · trivial
    · trivial
  · trivial

/-- The compiled hearing at tagged claims hears at most three values: the commitment and its two
openings. -/
theorem tagged_heardAtMost
    (tagged : List UInt8 × El lawTable.library.interpretation.carrier stated) :
    (((treeProvider lawTable.library.interpretation 0 1).compile lawMost
      (taggedNames lawTable 0 hearer decision [] stated)).hearing tagged).heardAtMost 3 :=
  Provider.tree_compile_heardAtMost _ _ _ _ 1 2 (fun tagged => hearer_heardAtMost tagged.2)
    (fun label => by unfold lawMost openingsAt; split <;> omega) tagged

/-- At most two openings of each label. -/
theorem lawNarrow (label : OracleLabel) : openingsAt pairLabel 2 label ≤ 2 := by
  unfold openingsAt; split <;> omega

/-- A label that is opened is the kind's, whose tree has depth one. -/
theorem lawShallow (label : OracleLabel) (opened : 0 < openingsAt pairLabel 2 label) :
    (treeLayout lawTable.library.interpretation 0).depth label ≤ 1 := by
  unfold openingsAt at opened
  split at opened
  · rename_i same
    subst same
    decide +kernel
  · omega

-- The deployed route at the stage, from the law alone and the author's evidence at the ideal
-- game of the tree provider at tagged claims: the entry, the transfer of the tree provider and
-- the bound of its game at one opening.
noncomputable example (ratio : ENNReal) (within : SlotsWithin lawTable ratio)
    (relation : Resolved) (witness : GroundTy)
    (evidence : Route ((treeProvider lawTable.library.interpretation 0 1).ideal
      (taggedNames lawTable 0 hearer decision [] stated) (lineSlots lawTable ratio within)
      (taggedValid lawTable.library.interpretation relation [] stated witness)) []) :
    Route (lawTable.model.sound inHand relation [] stated .bytes witness) [] :=
  (treeProvider lawTable.library.interpretation 0 1).deployedFrom lawMost
    (taggedNames lawTable 0 hearer decision [] stated) lawLine (lineSlots lawTable ratio within)
    (TreeHash ByteArray (Digest 1)).randomOracle ∅ (treeClasses ByteArray (Digest 1))
    (taggedValid lawTable.library.interpretation relation [] stated witness)
    (TreeContext lawTable.library.interpretation 1 stated) 3 1
    (providerEntry lawTableValid lawInstance treeHashed (by decide) ratio within relation
      witness)
    (treeTransfer lawInstance ratio within relation witness 3 tagged_heardAtMost) evidence
    (Provider.treeTheorem (chunkOpenings 1) (treeLayout lawTable.library.interpretation 0)
      (TreeContext lawTable.library.interpretation 1 stated) lawMost 3
      (lineSlots lawTable ratio within) 2 1 lawNarrow lawShallow).route

/-- The end of a run of code where it asks nothing: none where it asks the world. -/
def endOf {α : Type} : Process L α → Option (Except Ending α) :=
  OracleComp.construct (C := fun _ => Option (Except Ending α)) (fun value => some (.ok value))
    fun node _ _ =>
      match node with
      | .inl _ => none
      | .inr which => some (.error which)

-- A run of the verifier in hand, evaluated: on the empty tag, the claim and a proof whose one
-- frame announces five bytes and holds none, the verifier rejects before it asks anything. The
-- proof reads as no chunks, so the hearing of wire messages rejects it too.
example : (match endOf (meaning L inHand [] [.bytes ⟨#[]⟩, .tuple [], .bytes ⟨#[5]⟩]) with
    | some (.error .reject) => true
    | _ => false) = true := by
  decide +kernel

end

end QuodLibraryTests.Tree.Provider
