module

import Demonstrandum.Publication.Installed
import Demonstrandum.Statement.Published.Scheme
import DemonstrandumTests.Support.KernelRfl
import QuodLibrary.Provers
import QuodLibrary.Transport.Installed
import QuodSchemes.OpenedEntry.Instance
meta import QuodSchemes.OpenedEntry.Instance

/-!
# The deployment of the opened entry, closed

The deployment is the library's line at the scheme's purpose with blocks of three coins, and the
library's tree, over a hash of its own, as the commitment to the kind of the entries, which it
holds. The two pins that closing writes out are here in full (`pinned`). **The scheme's code and
these choices are all that the instance is made of** (`made`): the deployment makes the scheme's
verifier and prover, with the check of the commitment that it names.

A deployment is refused where a kind is served twice, where the kind says another answer than its
reader gives, where the tree stands in another part, where its hash has no name, where a digest or a
slot has no bytes, and at a catalogue that has not its units.

**A meaning does not say that a deployment is closed.** With no name for the tree's hash the
deployment has a meaning, and closing refuses it (`unnamed_means`).

**Closing does not say that a deployment carries a verifier.** With the library's flat hash, the
payload in the clear or a tree of other digests in the place of the tree the deployment closes and
means something. The scheme has another verifier there, and this one is not carried. With no
commitment, or with one to another kind under the key, it closes, and the scheme has no instance:
the stage that asks the kind is not admitted there, though the keys are the same
(`asked_of_kinds`). At blocks of fewer coins than the scheme draws in one it closes, and the scheme
is not admitted.

**One rule for the kinds of messages** (`closed_and_admitted`): those of a deployment are the ones
that its commitments hold, and a scheme is admitted where they are the ones that its stages ask. So
closing asks no commitment for a kind that a text has and its deployment does not use, and admission
refuses a commitment that the scheme does not use.

**What the units of the deployment are to a theorem.** Each is installed in what the catalogue means
(`installed`). The services are a table of the line's hash and the tree's (`table_means`), and the
classes that they charge are the two names that closing keeps apart (`charged`). The scheme's
soundness is proved at a table of its own, which counts the queries of the tree under another class
(`QuodSchemes.OpenedEntry.table`), and the assembly of the two is one (`table_assembly`).

Compiled code prints the digests in the pins and that of the instance. This module imports nothing
that names one, so where a program, a declaration or a meaning changes, its build says the new
digests. The kernel computes them again where a theorem names them
(`QuodSchemes.OpenedEntry.Published`).
-/

namespace QuodSchemesTests.OpenedEntry.Instance

open Quod.Datum Demonstrandum QuodSchemes.OpenedEntry
open QuodLibrary (catalogue provers)

/-! ## Closing -/

/-- The pins of the line and of the tree. -/
def pins : List Pin := [
  ⟨0x5e704103431135df15549e5c157535158dd6ba26d37982520fbad32af9cdcf85,
    QuodLibrary.Transport.record.meaning⟩,
  ⟨0x6db4b251913918bd228e1fb9b4460a44613171bc123884b672c2f9222a1e70a6,
    QuodLibrary.HashTree.record.meaning⟩]

theorem pinned : deployment = ⟨choices, 3, pins⟩ := by decide +kernel

/-- Whether choices close at the catalogue, at blocks of three coins. -/
def closable (choices : DeploymentChoices) : Bool := (choices.close catalogue.records 3).isSome

/-- The deployment with the given commitments and units of the protocol beside the line. -/
def beside (commitments : List CommitmentUse) (uses : List UnitUse := []) : DeploymentChoices :=
  { choices with commitments, uses }

/-- The tree at a kind that differs from that of the entries. -/
def toKind (change : KindDecl → KindDecl) : CommitmentUse :=
  { treeUse with kind := change treeUse.kind }

/-- The tree at a second kind, which the scheme does not ask. -/
def secondUse : CommitmentUse := toKind ({ · with key := key% "entries_second" })

-- Two kinds, each with a tree, and one kind with two.
example : closable (beside [treeUse, secondUse]) = true ∧
    closable (beside [treeUse, treeUse]) = false := by decide +kernel
-- A kind that says another answer than its reader gives. It has no meaning.
example : [beside [toKind ({ · with answer := .bytes })]].map (fun choices =>
    (closable choices, (catalogue.assembly choices 3).isSome)) = [(false, false)] := by
  decide +kernel
-- Digests of no bytes, and slots of no bytes. Neither has a meaning.
example : [beside [{ treeUse with arguments := [0] }],
    { choices with carrier := .line purpose { lineUse with arguments := [0] } }].map (fun choices =>
      (closable choices, (catalogue.assembly choices 3).isSome)) =
        [(false, false), (false, false)] := by decide +kernel
-- The tree among the units of the protocol, and as the transport of a line.
example : closable (beside [] [treeUse.use]) = false ∧
    closable { choices with carrier := .line purpose { treeUse.use with key := lineUse.key } } =
      false := by decide +kernel
-- The catalogue without the line, without the tree, and whole.
example : [catalogue.filter (·.record.name != QuodLibrary.Transport.record.name),
    catalogue.filter (·.record.name != QuodLibrary.HashTree.record.name), catalogue].map
      (fun units : Demonstrandum.Catalogue => (choices.close units.records 3).isSome) =
        [false, false, true] := by decide +kernel
-- The pins in another order.
example : ({ deployment with pins := deployment.pins.reverse } : ClosedDeployment).closed
    catalogue.records = false := by decide +kernel

/-- The deployment with no name for the hash that the tree leaves open. -/
def unnamed : DeploymentChoices := beside [{ treeUse with implementations := [] }]

theorem unnamed_means :
    (catalogue.assembly unnamed 3).isSome = true ∧ closable unnamed = false := by decide +kernel

/-! ## The instance -/

-- The goals of the scheme are stated at what the catalogue makes of the choices of the text, at
-- blocks of three coins. With a tree of other digests, and at another purpose, it makes another
-- verifier of the scheme.
example : catalogue.deployment provers choices 3 library.interpretation.ranks.sizes = overLine :=
  overLine_chosen
example : [choices, beside [{ treeUse with arguments := [16] }],
    { choices with carrier := .line [4] lineUse }].map (fun choices =>
      (scheme.verifier vocabulary (catalogue.deployment provers choices 3
        library.interpretation.ranks.sizes)).map (· == verifierCode)) =
    [some true, some false, some false] := by decide +kernel

/-- **The instance is what the catalogue makes of the scheme**, with its prover. -/
theorem made : scheme.deployed catalogue provers choices = some (deployed, proverCode) := by
  kernel_rfl

/-- The prover is what the deployment makes of the scheme's decision and of its program that
speaks. -/
theorem prover_made : catalogue.prover provers choices 3 Opening.description.signature decision
    speaker = some proverCode := by decide +kernel

/-- What the services of the deployment answer. -/
def served : List OperationKey := assembly.model.ideals.flatMap (·.provides)

/-- **The prover asks** these services, and beside them what the program that speaks asks. -/
theorem prover_asks : ∀ key ∈ proverCode.signature.interface.keys, key ∈ served ∨
    key ∈ speaker.signature.interface.keys :=
  Catalogue.asks_of_prover QuodLibrary.provers_beside meant prover_made

-- Here the services answer all of it, the hash of the line and the two of the tree. They do not
-- answer what the program that speaks says and hears, which the prover asks nobody.
example : proverCode.signature.interface.keys.all served.contains = true ∧
    speaker.signature.interface.keys.any served.contains = false := by decide +kernel

/-! ## The digests -/

/--
info: declared 0x5e704103431135df15549e5c157535158dd6ba26d37982520fbad32af9cdcf85
declared 0x6db4b251913918bd228e1fb9b4460a44613171bc123884b672c2f9222a1e70a6
instance 0xcc236de053537bc15963f28beb063c2450858656fc7a863b2cd30410aadc3694
-/
#guard_msgs in
#eval show IO Unit from do
  let shown (digest : DigestNumber) := "0x" ++ Bytes.hex ⟨digest.write.toArray⟩
  for pin in deployment.pins do IO.println s!"declared {shown pin.declarations}"
  IO.println s!"instance {shown deployed.digest}"

/-! ## Deployments that close and carry another verifier, or none -/

-- Another purpose, and the format in which no deployment closes.
example : [choices, { choices with carrier := .line [4] lineUse }, { choices with format := 1 }].map
    (catalogue.carries · 3 verifierCode) = [true, false, false] := by decide +kernel

/-- Another commitment to the kind: the library's flat hash of 32 bytes, the payload in the clear,
and the tree with digests of 16 bytes. -/
def flatUse : CommitmentUse := { treeUse with unit := QuodLibrary.Flat.record.name }
def clearUse : CommitmentUse := ⟨treeUse.kind, QuodLibrary.Clear.record.name, [], []⟩
def shortUse : CommitmentUse := { treeUse with arguments := [16] }

/-- Whether the deployment with some commitments closes, whether the scheme has an instance there
and that has the verifier of the tree, and whether the deployment carries the verifier of the
tree. -/
def seen (commitments : List CommitmentUse) : Bool × Option Bool × Bool :=
  let choices := beside commitments
  (closable choices,
    (scheme.deployed catalogue provers choices).map (·.1.verifier == verifierCode),
    catalogue.carries choices 3 verifierCode)

example : [[treeUse], [flatUse], [clearUse], [shortUse]].map seen =
    (true, some true, true) :: List.replicate 3 (true, some false, false) := by decide +kernel

/-- The tree at a vector of five naturals under the key of the entries. -/
def longer : CommitmentUse := toKind fun kind => { kind with
  payload := .sequence .nat (.literal 5), index := .bounded (.literal 5)
  readArgs := ⟨[.literal 5], [.nat]⟩ }

-- No commitment, and one to another kind under the key: the scheme has no instance.
example : [[], [longer]].map seen = List.replicate 2 (true, none, false) := by decide +kernel

/-- The tree at the kind of the entries with one natural of its own more, which nothing uses. -/
def counted : CommitmentUse := toKind fun kind => { kind with statics := ⟨1, []⟩ }

/-- Whether the deployment with some commitments closes, and what it means asks of the scheme:
whether the keys of its kinds are those that the stages ask, and whether the stages are admitted
in its vocabulary. -/
def asked (commitments : List CommitmentUse) : Bool × Option (Bool × Bool) :=
  let choices := beside commitments
  (closable choices, (catalogue.assembly choices 3).map fun meant =>
    (scheme.kindsProvided (catalogue.deployment provers choices 3
        meant.2.library.interpretation.ranks.sizes),
      scheme.stages.all (CheckedScheme.stageAdmitted meant.1)))

/-- **Another kind under the key of a stage's is refused with the stage**, where the keys are the
same: one of a longer vector, and one that differs in its own numbers alone. A kind that no stage
asks is refused by the keys alone, and where nothing commits to the kind of a stage both refuse. -/
theorem asked_of_kinds : [[treeUse], [longer], [counted], [treeUse, secondUse], []].map asked =
    [(true, some (true, true)), (true, some (true, false)), (true, some (true, false)),
      (true, some (false, true)), (true, some (false, false))] := by decide +kernel

/-- Whether choices close at a capacity, and whether the scheme is admitted at what they mean there;
none where they mean nothing. -/
def closedAdmits (choices : DeploymentChoices) (capacity : Nat) : Bool × Option Bool :=
  ((choices.close catalogue.records capacity).isSome,
    (catalogue.assembly choices capacity).map fun meant => scheme.admitted meant.1
      (catalogue.deployment provers choices capacity meant.2.library.interpretation.ranks.sizes))

-- A capacity below the widest block.
example : [0, 1, 2, 3].map (closedAdmits choices) =
    [(true, some false), (true, some false), (true, some false), (true, some true)] := by
  decide +kernel

/-- **The kinds of a deployment are those that its commitments hold, and the scheme is admitted
where they are the ones that it asks**: with a commitment to its kind alone, and not with one more,
with another in its place or with none. Each of these deployments closes. -/
theorem closed_and_admitted : [[treeUse], [treeUse, secondUse], [secondUse], []].map
    (fun commitments => closedAdmits (beside commitments) 3) =
      [(true, some true), (true, some false), (true, some false), (true, some false)] := by
  decide +kernel

/-! ## What the units of the deployment are to a theorem over the line -/

/-- **Each unit that the deployment uses is installed in what it means.** -/
theorem installed : ∀ use ∈ choices.all, ∃ unit, catalogue.place 3 use = some unit ∧
    unit.Installed assembly :=
  fun _ => Catalogue.installed_of_assembly meant

/-- The flat hash, which the deployment does not use, is not installed there: its hash is declared
nowhere. -/
theorem flat_absent : ¬ ((QuodLibrary.Flat.placed 32 entries.key).Installed assembly) :=
  fun stands => Bool.false_ne_true ((by decide +kernel :
    vocabulary.holds (QuodLibrary.Flat.placed 32 entries.key).declarations.fragment =
      false).symm.trans stands.holds)

/-- **The classes that the services charge are the names that closing keeps apart**: the queries of
the line and those of the tree. -/
theorem charged : assembly.model.ideals.map (·.service.charge) = [lineCharge, hashCharge] :=
  (Catalogue.charges_of_assembly meant (Option.some_get (by decide +kernel :
    (choices.found catalogue.records 3).isSome = true)).symm).trans (by decide +kernel)

/-- **What the deployment means is a table of the line's hash and the tree's**, which is counted
under the class at which it is charged. -/
theorem table_means : ∃ (lineFound : _) (hash : Opening.HashService
      assembly.library.interpretation),
    hash.charge = hashCharge ∧ hash.counted = hash.charge ∧
    (Opening.ServiceTable.mk (X := ByteArray) (Seed := QuodLibrary.Transport.Seed slot 3)
      assembly.library assembly.sampling key% "line" lineCharge
      [QuodLibrary.Transport.port slot 3] (QuodLibrary.Transport.linePort _ lineFound)
      [hash]).assembly = assembly := by
  obtain ⟨lineFound, hashes, counted, is, -⟩ :=
    QuodLibrary.Transport.table_of_means (catalogue := catalogue) rfl (choices := choices) rfl meant
  have one : hashes.length = 1 := by
    have both : (hashes.map Opening.HashService.service).length + 1 = 2 :=
      congrArg (fun a : Assembly vocabulary => a.services.length) is
    exact (List.length_map _).symm.trans (Nat.succ.inj both)
  obtain ⟨hash, rfl⟩ := List.length_eq_one_iff.mp one
  have same := congrArg (fun a : Assembly vocabulary => a.model.ideals.map (·.service.charge)) is
  have both : [lineCharge, hash.charge] = [lineCharge, hashCharge] := same.trans charged
  exact ⟨lineFound, hash, (List.cons.inj (List.cons.inj both).2).1,
    counted hash List.mem_cons_self, is⟩

end QuodSchemesTests.OpenedEntry.Instance
