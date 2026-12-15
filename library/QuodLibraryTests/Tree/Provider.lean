module

import QuodLibrary.Tree.Wrapper
import QuodLibrary.Tree.Spec
import QuodLibrary.Tree.Serving
import QuodLibrary.Transport.Spec
import Quod.Datum.Check.Code
import Demonstrandum.Semantics.Spec.Eval
import Demonstrandum.Semantics.Function
import Demonstrandum.Semantics.Signature
import Demonstrandum.Semantics.Checked.HandleOrigin
import Demonstrandum.Bridge.Safety
import Demonstrandum.Semantics.Steps
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten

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

The answers run: of two handles with one root, the query through the second answers from the
first's openings where they hold the position, as the theory's table does, and from the second's
where only they do; a position that no opening of that root holds is a rejection, and so is a
name that holds no root.

What the receipt owes as a package that makes handles is proved of it at one handle: every name
that it makes is below the bound, at the states whose count is at most the bound. Its receipt at
the count 0 hears a root through `receive` and replies the handle 0, and past the bound it
rejects; at two handles, its receipt at the count 1 keeps the first root and replies the handle
1, and the hearing hears the openings of each handle in turn. The answers make no handle, so the
law of checked code reaches them as it is. -/

namespace QuodLibraryTests.Tree.Provider

open Quod.Datum QuodLibrary.Tree Demonstrandum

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

/-! ## The packages -/

example : (receiptPackage [] 1 2 2 pair .nat 1).check = .ok () := by decide +kernel
example : (answerPackage [] 1 2 2 pair .nat 2 1).check = .ok () := by decide +kernel
example : (receiptPackage [] 1 2 2 pair .nat 1).makesNoHandle = false := by decide +kernel
example : (answerPackage [] 1 2 2 pair .nat 2 1).makesNoHandle = true := by decide +kernel

/-! ## The verifier that the reader gives -/

/-- The declarations of the line's unit and of the tree's unit at one byte, and the kind. -/
def joint : Vocabulary :=
  ⟨[], [QuodLibrary.Transport.same, bit, same 1, QuodLibrary.Transport.slot, inside, opened,
      QuodLibrary.Transport.concat, QuodLibrary.Transport.chunked],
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

example : servesItems joint pair.key ⟨pair.key, [], []⟩ = true :=
  providerReader_servesItems (by decide : reader.serves deployment pair = true) (by decide)
    rfl (by decide +kernel)
example : servesItems joint pair.key ⟨pair.key, [], []⟩ = true :=
  servesItems_of_serves (deployments := registry) (vocabulary := joint)
    (deployment := deployment) (lineWidth := 1) (lineCapacity := 1) (width := 1) (handles := 1)
    (openings := 2) (choice := ⟨pair.key, providerKey, hashKey⟩)
    (label := ⟨pair.key, [], []⟩) (by decide +kernel) rfl (by decide) rfl (by decide +kernel)
example : vectorDepth joint ⟨pair.key, [], []⟩ = depthOf 2 :=
  (servesItems_of_vectorKind (item := .nat) (by decide) (by decide) rfl (by decide +kernel)).2
example : depthOf 5 = Nat.clog 2 5 := depthOf_eq_clog 5
-- Refused: a label of the kind at a static natural.
example : servesItems joint pair.key ⟨pair.key, [3], []⟩ = false := by decide +kernel

/-! ## The answers, run -/

/-- The vocabulary of the packages. -/
abbrev packaged : Vocabulary := providerVocabulary [] 1 pair

/-- An interpretation of the vocabulary of the packages, with the tree's functions. -/
def interpretation : Interpretation packaged where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := (QuodLibrary.Tree.entry (fun _ => Unit) 1).functions
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check (by decide +kernel)

/-- The state of the provider at two handles of two openings each. -/
def state : Ty := providerState 1 .nat 1 2 2

/-- Code that asks the query through a handle at a position, under the answers from a state. -/
def asking : Resolved :=
  .mk { vocabulary := packaged
        families := []
        interfaces := []
        slots := []
        packages := [(answerPackage [] 1 2 2 pair .nat 2 1).signature]
        signature := ⟨0, [pairHandle, .bounded (.literal 2), state], .tuple [.nat, state],
          ⟨[], []⟩⟩
        body := .mk [
          .run (.tuple [.nat, state])
            (.mk [.op .nat (.ofKind pair.key .query) ⟨[], []⟩ [2, 1]] 0) 0 [] [] 0] 0 }
    0 [] [] [] [(.mk (answerPackage [] 1 2 2 pair .nat 2 1) 0 [] [] [] [], [])]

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

-- Through the second handle at the position 0: the first handle with its root holds the
-- position, and its first opening there answers.
example : meaning interpretation asking [] [named 1, .nat 0, twoHandles] =
    pure (.tuple [.nat 10, twoHandles]) := by
  kernel_rfl
-- At the position 1, only the second handle's openings hold it.
example : meaning interpretation asking [] [named 1, .nat 1, twoHandles] =
    pure (.tuple [.nat 21, twoHandles]) := by
  kernel_rfl
-- Refused: no opening of the root holds the position 1.
example : meaning interpretation asking [] [named 0, .nat 1, oneHandle] = exit .reject :=
  eq_exit_of_exitAt (by kernel_rfl)
-- Refused: the name 1 holds no root.
example : meaning interpretation asking [] [named 1, .nat 0, oneHandle] = exit .reject :=
  eq_exit_of_exitAt (by kernel_rfl)

/-! ## What the receipt owes -/

/-- The receipt at one handle. -/
def receiptInHand : ResolvedPackage := .mk (receiptPackage [] 1 1 1 pair .nat 1) 0 [] [] [] []

/-- The receipt at the count 0: it hears a root through `receive` and replies the handle 0, with
the count 1 and the root heard. -/
theorem receive_atZero (env : Environment interpretation) (naturals : List Nat)
    (counted : naturals = []) (roots table : Val interpretation.carrier)
    (values : List (Val interpretation.carrier))
    (held : values = [.tuple [.nat 0, roots, table]]) :
    evalBody interpretation env naturals (receiveBody 1 .nat 1 1 1 pair) [] values =
      evalOperation interpretation env [] [] [table, roots, .nat 0, .tuple [.nat 0, roots, table]]
          Core.receive.key ⟨[], [digest 1]⟩ [] >>= fun root =>
        pure (.tuple [.tuple [.nat 1, .sequence #[.inject 1 root], table],
          .handle pair.key [] [] 0]) := by
  subst counted held
  kernel_rfl

/-- The receipt past the bound rejects. -/
theorem receive_pastBound (env : Environment interpretation) (naturals : List Nat)
    (counted : naturals = []) (roots table : Val interpretation.carrier)
    (values : List (Val interpretation.carrier))
    (held : values = [.tuple [.nat 1, roots, table]]) :
    evalBody interpretation env naturals (receiveBody 1 .nat 1 1 1 pair) [] values =
      exit .reject := by
  subst counted held
  exact eq_exit_of_exitAt (by kernel_rfl)

-- At two handles, the receipt at the count 1 keeps the root at 0 and puts the root heard at 1,
-- and replies the handle 1.
example (env : Environment interpretation) (table : Val interpretation.carrier) :
    evalBody interpretation env [] (receiveBody 1 .nat 1 2 2 pair) []
        [.tuple [.nat 1, .sequence #[.inject 1 (digestValue 7), .inject 0 (.tuple [])], table]] =
      evalOperation interpretation env [] []
          [table, .sequence #[.inject 1 (digestValue 7), .inject 0 (.tuple [])], .nat 1,
            .tuple [.nat 1, .sequence #[.inject 1 (digestValue 7), .inject 0 (.tuple [])],
              table]]
          Core.receive.key ⟨[], [digest 1]⟩ [] >>= fun root =>
        pure (.tuple [.tuple [.nat 2, .sequence #[.inject 1 (digestValue 7), .inject 1 root],
          table], .handle pair.key [] [] 1]) := by
  kernel_rfl

-- At two handles of two openings each, the openings heard after the hearer are the first
-- handle's two, then the second's, in the order heard.
example (env : Environment interpretation) (values : List (Val interpretation.carrier)) :
    evalBody interpretation env [] (openingsArm 1 .nat 1 2 2 2) [] values =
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
    simp only [receiptPackage, List.mem_cons, List.not_mem_nil, or_false] at member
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
      simp only [pure_bind]
      refine Provenance.Complies.map (Provenance.Complies.orEnd fun reply decoded => ?_)
        fun reply known => ⟨known, ⟨trivial, ⟨⟨rootKnown, trivial⟩, tableKnown, trivial⟩⟩,
          1, _, table, rfl, Nat.le_refl 1⟩
      rw [Provenance.reencode _ _ reply (some_of_inScope decoded)]
      exact ⟨rfl, Nat.zero_lt_one⟩
    · rw [receive_pastBound _ _ (by rfl) roots table _ (by rfl), exit_bind]
      exact Provenance.Complies.exit
    · omega

end QuodLibraryTests.Tree.Provider
