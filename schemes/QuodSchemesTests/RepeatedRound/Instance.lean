module

import Demonstrandum.Statement.Published.Scheme
import DemonstrandumTests.Support.KernelRfl
import QuodLibraryTests.Provers
import QuodSchemes.RepeatedRound.Instance
meta import QuodSchemes.RepeatedRound.Instance

/-!
# The deployment of the repeated round, closed

The pin that closing writes out for the transport is here in full (`pinned`): the digest of what the
unit declares at slots of one byte and blocks of one coin, and the digest of the unit's meaning.

A deployment that a catalogue does not close is refused: another pin, another capacity with the
same pin, an argument too many, nothing named for the hash of the line, a version of the transport
that is not there, a second use under the key of the transport, and the transport as a use beside
the line.

Compiled code prints the digest in the pin and those of the scheme's instances. This module imports
nothing that names one, so where a program, a declaration or a meaning changes, its build says the
new digests. The kernel computes them again where a theorem names them
(`QuodSchemes.RepeatedRound.Published`, `QuodSchemesTests.RepeatedRound.Published`).
-/

namespace QuodSchemesTests.RepeatedRound.Instance

open Quod.Datum Demonstrandum QuodSchemes.RepeatedRound

/-- The pin of the transport at slots of one byte and blocks of one coin. -/
def pin : Pin where
  declarations := 0xff1201ced24af9591bf3acb4afc6d40f79885ebb4f73a6171dd450da427d096c
  meaning := QuodLibrary.Transport.record.meaning

theorem pinned : deployment = ⟨Rounds.choices, 1, [pin]⟩ := by decide +kernel

-- The bytes are read back, and nothing is left.
example : (ClosedDeployment.read.run deployment.write).toOption = some (deployment, []) := by
  have := ClosedDeployment.read_write deployment []
  rw [List.append_nil] at this
  rw [this]
  rfl

/-- Whether a deployment is closed at the library's catalogue. -/
def taken (deployment : ClosedDeployment) : Bool :=
  deployment.closed QuodLibrary.catalogue.records

example : taken deployment = true := by decide +kernel
-- Another digest of the declarations, another of the meaning, no pin and a pin too many.
example : taken { deployment with pins := [{ pin with declarations := 0 }] } = false := by
  decide +kernel
example : taken { deployment with pins := [{ pin with meaning := pin.meaning + 1 }] } = false := by
  decide +kernel
example : taken { deployment with pins := [] } = false := by decide +kernel
example : taken { deployment with pins := [pin, pin] } = false := by decide +kernel
-- Another capacity is another pin: the unit declares other blocks there.
example : taken { deployment with capacity := 2 } = false := by decide +kernel
example : (Rounds.choices.close QuodLibrary.catalogue.records 2).isSome = true := by decide +kernel

/-- The scheme's deployment over a line drawn by another transport. -/
def over (transport : UnitUse) : DeploymentChoices :=
  { Rounds.choices with carrier := .line purpose transport }

/-- Whether choices close at the library's catalogue, at blocks of one coin. -/
def closable (choices : DeploymentChoices) : Bool :=
  (choices.close QuodLibrary.catalogue.records 1).isSome

example : closable (over lineUse) = true := by decide +kernel
-- An argument more, nothing named for the hash, and a version that is not in the catalogue.
example : closable (over { lineUse with arguments := [1, 1] }) = false := by decide +kernel
example : closable (over { lineUse with implementations := [] }) = false := by decide +kernel
example : closable (over { lineUse with unit := ⟨key% "transport", 2⟩ }) = false := by
  decide +kernel
-- The transport as a use beside the line, under its key and under another.
example : closable { Rounds.choices with uses := [lineUse] } = false := by decide +kernel
example : closable { Rounds.choices with uses := [{ lineUse with key := key% "second" }] } =
    false := by decide +kernel

/-! ## The instance of the scheme -/

-- The goals of the scheme are stated at what the library's catalogue makes of the choices of the
-- text, at blocks of one coin. At another purpose it makes another verifier of the scheme.
example : QuodLibrary.catalogue.deployment QuodLibrary.provers Rounds.choices 1
    library.interpretation.ranks.sizes = overLine := overLine_chosen
example : ((scheme 2 255).verifier vocabulary (QuodLibrary.catalogue.deployment QuodLibrary.provers
    { Rounds.choices with carrier := .line [3] lineUse } 1
      library.interpretation.ranks.sizes)).any (decide <| · ≠ verifierCode) = true := by
  decide +kernel

/-- What the scheme's code and its choices give is the instance and the prover that the published
statements are about: the capacity is the one coin of a round. -/
theorem deployed_two : (scheme 2 255).deployed QuodLibrary.catalogue QuodLibrary.provers
    Rounds.choices = some (deployed 2 255, proverCode) := by kernel_rfl

-- So a statement can be about the instance, and it is at the choices of the text.
example : (deployed 2 255).wellFormed QuodLibrary.catalogue = true ∧
    (deployed 2 255).deployment.choices = Rounds.choices :=
  CheckedScheme.deployed_formed deployed_two

/-- Whether the scheme has an instance at choices of its deployment, at one round and challenges
below four. -/
def made (choices : DeploymentChoices) : Bool :=
  ((scheme 1 3).deployed QuodLibrary.catalogue QuodLibrary.provers choices).isSome

example : made Rounds.choices = true := by decide +kernel
-- At another purpose and at slots of two bytes the scheme has another instance: the deployment that
-- the catalogue makes of the choices makes its verifier.
example : [Rounds.choices, { Rounds.choices with carrier := .line [3] lineUse },
      over { lineUse with arguments := [2] }].map (fun choices =>
        ((scheme 1 3).deployed QuodLibrary.catalogue QuodLibrary.provers choices).map
          (·.1.verifier == verifierCode)) = [some true, some false, some false] := by
  decide +kernel
-- Choices that close and at which no verifier is made: a transcript.
example : closable { Rounds.choices with carrier := .transcript } = true ∧
    made { Rounds.choices with carrier := .transcript } = false := by decide +kernel
-- A hundred challenges, to which a slot of one byte does not reduce and one of two bytes does.
example : [1, 2].map (fun width =>
    ((scheme 1 99).deployed QuodLibrary.catalogue QuodLibrary.provers
      (over { lineUse with arguments := [width] })).isSome) = [false, true] := by decide +kernel
-- Choices that name a function that is not known, and close.
example : closable (over { lineUse with implementations := [.named key% "sha3"] }) = true ∧
    made (over { lineUse with implementations := [.named key% "sha3"] }) = false := by
  decide +kernel
-- Choices that do not close.
example : made { Rounds.choices with format := 1 } = false := by decide +kernel

-- **Where nothing makes the provers of its transport a scheme has no instance**, though the choices
-- close and the verifier is made: with no list of provers, and with one that has another version of
-- the transport.
example : [[], [QuodLibraryTests.Provers.second], QuodLibrary.provers].map (fun provers =>
    ((scheme 1 3).deployed QuodLibrary.catalogue provers Rounds.choices).isSome) =
      [false, false, true] := by decide +kernel
example : closable Rounds.choices = true ∧ (QuodLibrary.catalogue.verifier Rounds.choices 1
    (.ofStage Repeated.description.signature hearer decision)).isSome = true := by decide +kernel

-- **The instance and the prover are of the unit that the choices name.** With the transport alone,
-- and what a prover runs of it alone, the scheme has the same two. Without it, and with every other
-- unit of the library, it has none.
example : (scheme 2 255).deployed [QuodLibrary.Transport.unit] [QuodLibrary.Transport.proving]
    Rounds.choices = some (deployed 2 255, proverCode) := by
  refine (CheckedScheme.deployed_at_units _ ?_ ?_).symm.trans deployed_two <;> intro use inside <;>
    (obtain rfl := List.mem_singleton.mp (show use ∈ [_] from inside); rfl)
example : (scheme 2 255).deployed
    (QuodLibrary.catalogue.filter (·.record.name != lineUse.unit)) QuodLibrary.provers
      Rounds.choices = none := by kernel_rfl

/-- The scheme with the decision of its verifier in the place of its relation. -/
def unrelated : CheckedScheme := { scheme 1 3 with relation := decision }

-- Both programs are generated from it, and it is not admitted: its relation gives no Boolean.
example : unrelated.verifier vocabulary overLine = some verifierCode ∧
    unrelated.prover vocabulary overLine = some proverCode ∧
    unrelated.deployed QuodLibrary.catalogue QuodLibrary.provers Rounds.choices = none :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-! ## The digests -/

/--
info: declared 0xff1201ced24af9591bf3acb4afc6d40f79885ebb4f73a6171dd450da427d096c
1 2 0xe8a6481d62c020ad7cb01244d37a1e97876cd122d6780cb311ccfba5951315d6
1 3 0x534450754cf646eace3c28cf5de28dd3b63dffa1fcea268ffee29ad0a041b230
2 3 0x567c8e7b7495bc54b2626db395bdbe81966c9862d128c56c8445beeeab052774
2 255 0x49b1570c034feb052b2028318ff247d07d24b68e4302c2b2936d878ea96ba4d3
-/
#guard_msgs in
#eval show IO Unit from do
  let shown (digest : DigestNumber) := "0x" ++ Bytes.hex ⟨digest.write.toArray⟩
  for pin in deployment.pins do IO.println s!"declared {shown pin.declarations}"
  for (count, top) in [(1, 2), (1, 3), (2, 3), (2, 255)] do
    IO.println s!"{count} {top} {shown (deployed count top).digest}"

end QuodSchemesTests.RepeatedRound.Instance
