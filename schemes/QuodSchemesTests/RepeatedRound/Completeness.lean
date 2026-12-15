module

import QuodSchemes.RepeatedRound.Completeness
import Demonstrandum.Bridge.Assembly
import Demonstrandum.Bridge.Coins
import Demonstrandum.Semantics.Signature
import VCVio.OracleComp.Constructions.SampleableType.Measure
import DemonstrandumTests.Support.KernelRfl

/-! The controls of the completeness of the repeated round. The statement of its goal of
completeness at its assembly, at every count of rounds, is the scheme's
(`QuodSchemes.RepeatedRound.Completeness.complete_holds`): the honest run of the generated
prover and verifier accepts every true claim, with no error. It rests on the tie of the speaking
group's program to the record's prover at every count, which is owed
(`QuodSchemes.RepeatedRound.Completeness.speaker_ties`); here the kernel computes the program at
one round and proves the tie there, and refuses it for a prover that says the other bit.

The line's reader gives the scheme a prover at every count: the sender at the root of its
verifier, around the speaking group's program, checked code that takes a tag, the claim and the
prover's witness, a bit, which is the relation's witness. The calling convention of the prover
holds and the goal of completeness is covered at every count (the installation's `proverInputs`
and `covered_complete`); here the kernel decides them at a count that is a number. The reader of
the transcript, which needs no coin source, admits no hearer that draws a coin.

The verifier rejects a proof with no bytes at once, at every count of rounds but none
(`empty_rejected`, through the hearer's tie to the fold of its hearer): the hearer hears the
first round's bit before anything else, and the reader of the line finds no chunk; at one round
and at three the kernel computes it, through no hole. A sender at another root, whose coins are other than
the verifier's, is not rejected here: a round's chunk is the prover's bit, which does not depend
on the coin, and the decision accepts a true claim at every coin. That control is at a scheme
whose chunks depend on the coin, in `QuodLibraryTests.Transport.Run`.
-/

namespace QuodSchemesTests.RepeatedRound.Completeness

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol
open QuodSchemes.RepeatedRound.Generated (hearer decision speaker)
open QuodSchemes.RepeatedRound.Completeness (holds_of_relates)

/- What projection gives is read through its equations and decided by the kernel, as in the
scheme's modules; the elaborator does not compute it. -/
attribute [local irreducible] QuodSchemes.RepeatedRound.Generated.hearerCode
  QuodSchemes.RepeatedRound.Generated.decisionCode

/-- The interpretation of the scheme's assembly. -/
abbrev L := model.interpretation

/-- The coins are drawn by the uniform sampler of every coin type. -/
instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  sampling.uniform type

-- The statement at every count, and at two rounds.
example (count : Nat) : statement request count ⟨1, Nat.one_lt_two⟩ :=
  Completeness.complete_holds count
example : statement request 2 ⟨1, Nat.one_lt_two⟩ := Completeness.complete_holds 2

/-! ## The tie at one round -/

/-- At one round, the hearing with the record's prover, against a chooser of coins, follows the
prover's bit and the coin that the chooser gives after it. -/
theorem heard_one (known : Bool)
    (choose : ValuePath L → (type : CoinTypeOf vocabulary) → CoinOf L type) :
    Option.map Prod.fst (((valueInteraction L hearer decision [1] .bool).hearing true).spokenPath
      ((loopComplete noAnswers 1).speak (encode L.carrier .bool true) known) choose []) =
      some [.heard (.bool known), .coin boolCoin (choose [.heard (.bool known)] boolCoin)] := by
  cases known <;> kernel_rfl

/-- At one round, the speaking group's program, against a chooser of coins, says the prover's bit
and hears the coin that the chooser gives after it. -/
theorem said_one (known : Bool)
    (choose : ValuePath L → (type : CoinTypeOf vocabulary) → CoinOf L type) :
    (simulateQ (chooserSpeaker L choose)
        (meaning L speaker [1, 0, 1] [.bool true, .bool known])).run [] =
      pure (.tuple [.tuple [.sequence #[.tuple [.tuple [.bool known,
          .bool (choose [.heard (.bool known)] boolCoin)]]]], .tuple [], .tuple [.tuple []]],
        [.heard (.bool known), .coin boolCoin (choose [.heard (.bool known)] boolCoin)]) := by
  cases known <;> kernel_rfl

/-- **The tie at one round**: the statement of `speaker_ties` at the count one, proved. -/
theorem ties_one (stated known : Bool)
    (related : relates L relationR [1]
      [encode L.carrier .bool stated, encode L.carrier .bool known]) :
    SpeaksAs L (meaning L speaker [1, 0, 1]
        [encode L.carrier .bool stated, encode L.carrier .bool known])
      ((valueInteraction L hearer decision [1] .bool).hearing stated)
      ((loopComplete noAnswers 1).speak (encode L.carrier .bool stated) known) := by
  have held : stated = true := Val.bool.inj (holds_of_relates related)
  subst held
  intro choose path transcript spoken
  have along := heard_one known choose
  rw [spoken, Option.map_some, Option.some.injEq] at along
  subst along
  exact ⟨_, said_one known choose⟩

/-- The control: at one round, the program is not tied to a prover that says the other bit. -/
example (known : Bool) :
    ¬ SpeaksAs L (meaning L speaker [1, 0, 1] [.bool true, .bool known])
      ((valueInteraction L hearer decision [1] .bool).hearing true)
      (fun _ => some (.bool !known)) := by
  intro tie
  let choose : ValuePath L → (type : CoinTypeOf vocabulary) → CoinOf L type :=
    fun _ _ => Classical.ofNonempty
  have heard : Option.map Prod.fst
      (((valueInteraction L hearer decision [1] .bool).hearing true).spokenPath
        (fun _ => some (.bool !known)) choose []) =
      some [.heard (.bool !known), .coin boolCoin (choose [.heard (.bool !known)] boolCoin)] := by
    cases known <;> kernel_rfl
  rcases found : ((valueInteraction L hearer decision [1] .bool).hearing true).spokenPath
      (fun _ => some (.bool !known)) choose [] with _ | ⟨path, transcript⟩
  · rw [found] at heard
    cases heard
  · rw [found, Option.map_some, Option.some.injEq] at heard
    subst heard
    obtain ⟨_, said⟩ := tie choose _ _ found
    rw [said_one, OracleComp.pure_inj] at said
    cases known <;> simp at said

/-! ## A proof with no bytes -/

/-- A hearing of a value read off universal values, at the interaction of two programs: the
hearing of the first program. -/
theorem value_hearing {hearing deciding : Resolved} {naturals : List Nat}
    (stated : El L.carrier .bool) :
    (valueInteraction L hearing deciding naturals .bool).hearing stated =
      hearingOf L (meaning L hearing naturals [encode L.carrier .bool stated]) := rfl

/-- At every count of rounds but none, the hearer hears a value first: the first round's bit. -/
theorem hearer_hears (count : Nat) (stated : El L.carrier .bool) :
    ∃ next, (valueInteraction L hearer decision [count + 1] .bool).hearing stated = .hear next := by
  rw [Generated.hearing_same]
  show ∃ next, Hearing.map _ (Hearing.bind
    ((roundInteraction noAnswers).hearing (encode L.carrier .bool stated)) _) = .hear next
  rw [roundInteraction_hearing]
  exact ⟨_, rfl⟩

/-- A process that asks only `receive` and `coin`, whose hearing hears a value first, performs a
`receive` first. -/
theorem receives_first {α : Type} {process : Process L α}
    (only : Effects.Only [Core.coin.key, Core.receive.key] process)
    {next : Val L.carrier → Hearing (Val L.carrier) (CoinTypeOf vocabulary) (CoinOf L) α}
    (hears : hearingOf L process = .hear next) :
    ∃ (operation : Operation L) (rest : El L.carrier operation.reply → Process L α),
      operation.declaration.key = Core.receive.key ∧
        process = liftM ((signature L).query (.inl operation)) >>= rest := by
  induction process using OracleComp.inductionOn with
  | pure value => cases hears
  | query_bind node rest _ =>
    cases node with
    | inr which => cases hears
    | inl operation =>
      obtain ⟨member, -⟩ := only
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with draws | receives
      · obtain ⟨_, drawn⟩ := hearingAtBy_coin (decode L.carrier) operation
          (fun reply => hearingOf L (rest reply)) draws
        change hearingAtBy L (decode L.carrier) operation (fun reply => hearingOf L (rest reply)) =
          _ at hears
        rw [drawn] at hears
        cases hears
      · exact ⟨operation, rest, receives, rfl⟩

/-- **A prover that gives no bytes is rejected**: at every count of rounds but none, the
generated verifier rejects a proof with no bytes at once, at every tag and claim. The hearer
hears the first round's bit before anything else, and the reader of the line finds no chunk. -/
theorem empty_rejected (count : Nat) (tag : ByteArray) (stated : El L.carrier .bool) :
    meaning L verifierCode [count + 1] [.bytes tag, .bool stated, .bytes ⟨#[]⟩] =
      exit .reject := by
  have install : LineInstallation L 1 1 := (lineTable_installs table found rfl assembly_valid
    (List.mem_singleton_self _)).installation
  have process := lineInstance_process install Generated.root 0 hearer decision [count + 1]
    repeated.signature.claim repeated.signature.transcript repeated.signature.output [] .bool rfl
    (tag, stated, ⟨#[]⟩, ())
  erw [process]
  unfold lineProcess
  split
  swap
  · rename_i chunked
    exact absurd rfl chunked
  obtain ⟨next, hears⟩ := hearer_hears count stated
  rw [value_hearing] at hears
  obtain ⟨operation, rest, receives, first⟩ :=
    receives_first (Generated.only (I := L) (count + 1) stated) hears
  erw [first, simulateQ_run_query_bind, lineReader_receive _ _ _ operation receives]
  have empty : chunkFrames.next ([] : List UInt8) = none := rfl
  simp only [empty, exit_bind]

-- At one round and at three the kernel computes it, through no hole: the verifier stands at the
-- rejection.
example (stated : Bool) :
    exitAt (meaning L verifierCode [1] [.bytes ⟨#[7]⟩, .bool stated, .bytes ⟨#[]⟩]) =
      some .reject := by
  cases stated <;> kernel_rfl
example (stated : Bool) :
    exitAt (meaning L verifierCode [3] [.bytes ⟨#[7]⟩, .bool stated, .bytes ⟨#[]⟩]) =
      some .reject := by
  cases stated <;> kernel_rfl

/-! ## The prover and the coverage -/

-- The sender is generated and checked at two rounds, and takes the claim and a bit.
example : ((scheme 2).prover vocabulary assembly.deployments).any
    (·.checked vocabulary false) = true := by decide +kernel
example : ((scheme 2).prover vocabulary assembly.deployments).map (parametersAt · [2]) =
    some [.bytes, .bool, .bool] := by decide +kernel
example : (scheme 2).proverInputs vocabulary assembly.deployments =
    some ⟨.bool, .bytes, .bool⟩ := by decide +kernel
example : model.covers assembly.deployments (scheme 2) ⟨1, Nat.one_lt_two⟩ = true := by
  decide +kernel

-- The control: the relation of the empty tuple as the witness, which the prover cannot be given,
-- leaves the prover with no calling convention, and the goal of completeness uncovered.
example : ({ scheme 2 with relation := .mk { relation with
      signature := ⟨1, [.bool, .tuple []], .bool, ⟨[], []⟩⟩ } 0 [] [] [] [] } : CheckedScheme).proverInputs
    vocabulary assembly.deployments = none := by decide +kernel

-- Nor does the deployment with no coin serve: the reader of the transcript admits no hearer that
-- draws a coin, and the round draws one, so the scheme deployed with no coin generates no
-- verifier at any count.
example (count : Nat) :
    ({ scheme count with deployment := Deployment.direct } : CheckedScheme).verifier vocabulary
      .transcriptAndChannel = none := by
  kernel_rfl

end QuodSchemesTests.RepeatedRound.Completeness
