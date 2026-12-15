module

import QuodSchemes.RepeatedRound.Completeness
import Demonstrandum.Bridge.Assembly
import Demonstrandum.Bridge.Coins
import Demonstrandum.Semantics.Signature
import VCVio.OracleComp.Constructions.SampleableType.Measure
import DemonstrandumTests.Support.KernelRfl

/-! The controls of the completeness of the repeated round. The statement of its goal of
completeness at its assembly, at every count of rounds and every top value whose bits fit a slot
of one byte, is the scheme's (`QuodSchemes.RepeatedRound.Completeness.complete_holds`): the honest
run of the generated prover and verifier rejects a true claim only where a slot misses a
challenge. It rests on the tie of the speaking group's program to the record's prover at every
count and top value, which is owed (`QuodSchemes.RepeatedRound.Completeness.speaker_ties`); here
the kernel computes the program at one round and the size four and proves the tie there, proves
it at two rounds at the value two, where the record's prover carries its value from the first
round to the second, and refuses it for a prover that says another value.

A slot misses a challenge below the size three, where its byte cut to two bits is three, and
misses none below the size four, a power of two; the stated error is at the share of a miss at
each query and round, one quarter below the size three and none below the size four. It has a
value at every top value, also at one that no slot holds, which admission refuses.

The line's reader gives the scheme a prover at every count and top value: the sender at the root
of its verifier, around the speaking group's program, checked code that takes a tag, the claim
and the prover's witness, a value below the size, which is the relation's witness. The calling
convention of the prover holds and the goal of completeness is covered at every count and top
value (the installation's `proverInputs` and `covered_complete`); here the
kernel decides them at naturals that are numbers. The reader of the transcript, which needs no
coin source, admits no hearer that draws a coin.

The verifier rejects a proof with no bytes at once, at every count of rounds but none and every
top value (`empty_rejected`, through the hearer's tie to the fold of its hearer and the
protocol's agreement with the rounds of the round): the hearer hears the first round's value
before anything else, and the reader of the line finds no chunk;
at one round and at three the kernel computes it, through no hole. A sender at another root,
whose coins are other than the verifier's, is not rejected here: a round's chunk is the prover's
value, which does not depend on the coin, and the decision accepts a true claim at every coin.
That control is at a scheme whose chunks depend on the coin, in
`QuodLibraryTests.Transport.Run`.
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

-- The statement at every count and every top value that fits a slot, and at two rounds and the
-- size four.
example (count : Nat) {top : Nat} (fits : (bitLength top + 7) / 8 ≤ 1) :
    statement request count top ⟨1, Nat.one_lt_two⟩ :=
  Completeness.complete_holds count fits
example : statement request 2 3 ⟨1, Nat.one_lt_two⟩ := Completeness.complete_holds 2 (by decide)

/-! ## The tie at one round -/

/-- The size four, at the top value three. -/
abbrev four := challengeCoin 3

/-- At one round and the size four, the hearing with the record's prover, against a chooser of
coins, follows the prover's value and the coin that the chooser gives after it. -/
theorem heard_one (known : Fin (challengeSize 3))
    (choose : ValuePath L → (type : CoinTypeOf vocabulary) → CoinOf L type) :
    Option.map Prod.fst
      (((valueInteraction L hearer decision [1, 3] .bool).hearing true).spokenPath
        ((Loop.repeatedComplete noAnswers 1 3).speak (encode L.carrier .bool true) known) choose
          []) =
      some [.heard (.nat known.val), .coin four (choose [.heard (.nat known.val)] four)] := by
  obtain ⟨value, below⟩ := known
  rcases value with _ | _ | _ | _ | value
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact absurd below (by rw [challengeSize_eq]; omega)

/-- The value two, below the size four. -/
def two : Fin (challengeSize 3) := ⟨2, by rw [challengeSize_eq]; omega⟩

/-- At two rounds and the size four, the hearing with the record's prover follows the prover's
value at each round and the coin that the chooser gives after it: the record's prover carries
its value from the first round to the second. -/
theorem heard_two (choose : ValuePath L → (type : CoinTypeOf vocabulary) → CoinOf L type) :
    Option.map Prod.fst
      (((valueInteraction L hearer decision [2, 3] .bool).hearing true).spokenPath
        ((Loop.repeatedComplete noAnswers 2 3).speak (encode L.carrier .bool true) two) choose
          []) =
      some [.heard (.nat 2), .coin four (choose [.heard (.nat 2)] four), .heard (.nat 2),
        .coin four (choose [.heard (.nat 2), .coin four (choose [.heard (.nat 2)] four),
          .heard (.nat 2)] four)] := by
  kernel_rfl

/-- At one round and the size four, the speaking group's program, against a chooser of coins,
says the prover's value and hears the coin that the chooser gives after it. -/
theorem said_one (known : Fin (challengeSize 3))
    (choose : ValuePath L → (type : CoinTypeOf vocabulary) → CoinOf L type) :
    (simulateQ (chooserSpeaker L choose)
        (meaning L speaker [1, 3, 0, 1] [.bool true, .nat known.val])).run [] =
      pure (.tuple [.tuple [.sequence #[.tuple [.tuple [.nat known.val,
          .nat (choose [.heard (.nat known.val)] four).val]]]], .tuple [], .tuple [.tuple []]],
        [.heard (.nat known.val), .coin four (choose [.heard (.nat known.val)] four)]) := by
  obtain ⟨value, below⟩ := known
  rcases value with _ | _ | _ | _ | value
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact absurd below (by rw [challengeSize_eq]; omega)

/-- **The tie at one round**: the statement of `speaker_ties` at the count one and the size four,
proved. -/
theorem ties_one (stated : Bool) (known : Fin (challengeSize 3))
    (related : relates L relationR [1, 3]
      [encode L.carrier .bool stated, encode L.carrier (.bounded (challengeSize 3)) known]) :
    SpeaksAs L (meaning L speaker [1, 3, 0, 1]
        [encode L.carrier .bool stated, encode L.carrier (.bounded (challengeSize 3)) known])
      ((valueInteraction L hearer decision [1, 3] .bool).hearing stated)
      ((Loop.repeatedComplete noAnswers 1 3).speak (encode L.carrier .bool stated) known) := by
  have held : stated = true := Val.bool.inj (holds_of_relates related)
  subst held
  intro choose path transcript spoken
  have along := heard_one known choose
  rw [spoken, Option.map_some, Option.some.injEq] at along
  subst along
  exact ⟨_, said_one known choose⟩

/-- **The tie at two rounds**: the statement of `speaker_ties` at the count two and the size
four, at the true claim and the value two, proved: the program says the value at each round and
hears the coin that the chooser gives after it, as the record's prover does. -/
theorem ties_two :
    SpeaksAs L (meaning L speaker [2, 3, 0, 1]
        [encode L.carrier .bool true, encode L.carrier (.bounded (challengeSize 3)) two])
      ((valueInteraction L hearer decision [2, 3] .bool).hearing true)
      ((Loop.repeatedComplete noAnswers 2 3).speak (encode L.carrier .bool true) two) := by
  intro choose path transcript spoken
  have along := heard_two choose
  rw [spoken, Option.map_some, Option.some.injEq] at along
  subst along
  refine ⟨.tuple [.tuple [.sequence #[.tuple [.tuple [.nat 2, .nat (choose [.heard (.nat 2)]
      four).val]], .tuple [.tuple [.nat 2, .nat (choose [.heard (.nat 2), .coin four
      (choose [.heard (.nat 2)] four), .heard (.nat 2)] four).val]]]], .tuple [],
    .tuple [.tuple []]], ?_⟩
  kernel_rfl

/-- The control: at one round and the size four, the program is not tied to a prover that says
another value than its witness. -/
example :
    ¬ SpeaksAs L (meaning L speaker [1, 3, 0, 1] [.bool true, .nat 0])
      ((valueInteraction L hearer decision [1, 3] .bool).hearing true)
      (fun _ => some (.nat 1)) := by
  intro tie
  let choose : ValuePath L → (type : CoinTypeOf vocabulary) → CoinOf L type :=
    fun _ _ => Classical.ofNonempty
  have heard : Option.map Prod.fst
      (((valueInteraction L hearer decision [1, 3] .bool).hearing true).spokenPath
        (fun _ => some (.nat 1)) choose []) =
      some [.heard (.nat 1), .coin four (choose [.heard (.nat 1)] four)] := by
    kernel_rfl
  rcases found : ((valueInteraction L hearer decision [1, 3] .bool).hearing true).spokenPath
      (fun _ => some (.nat 1)) choose [] with _ | ⟨path, transcript⟩
  · rw [found] at heard
    cases heard
  · rw [found, Option.map_some, Option.some.injEq] at heard
    subst heard
    obtain ⟨_, said⟩ := tie choose _ _ found
    rw [said_one ⟨0, challengeSize_pos 3⟩, OracleComp.pure_inj] at said
    simp at said

/-! ## A proof with no bytes -/

/-- A hearing of a value read off universal values, at the interaction of two programs: the
hearing of the first program. -/
theorem value_hearing {hearing deciding : Resolved} {naturals : List Nat}
    (stated : El L.carrier .bool) :
    (valueInteraction L hearing deciding naturals .bool).hearing stated =
      hearingOf L (meaning L hearing naturals [encode L.carrier .bool stated]) := rfl

/-- At every count of rounds but none and every top value, the hearer hears a value first: the
first round's value. The protocol is in step with the rounds of the round, whose first round
hears the value said. -/
theorem hearer_hears (count top : Nat) (stated : El L.carrier .bool) :
    ∃ next, (valueInteraction L hearer decision [count + 1, top] .bool).hearing stated =
      .hear next := by
  rw [Generated.hearing_same]
  have inStep := (Loop.whole_agree_framed noAnswers (count + 1) top).1
    (encode L.carrier .bool stated)
  have framedHears : ∃ next, (Loop.framed noAnswers (count + 1) top).hearing
      (encode L.carrier .bool stated) = .hear next := by
    simp only [Loop.framed, Interaction.seq, Block.enter, Interaction.inFrame, Block.roundsOf,
      Interaction.iterate, Block.roundOf, roundInteraction_hearing, roundHearing, Hearing.bind,
      Hearing.map]
    exact ⟨_, rfl⟩
  obtain ⟨next, hears⟩ := framedHears
  unfold Interaction.InsideAt at inStep
  rw [hears] at inStep
  generalize (repeatedExport.interaction L (decode L.carrier) noAnswers [count + 1, top]).hearing
    (encode L.carrier .bool stated) = hearing at inStep ⊢
  cases inStep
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

/-- **A prover that gives no bytes is rejected**: at every count of rounds but none and every top
value, the generated verifier rejects a proof with no bytes at once, at every tag and claim. The
hearer hears the first round's value before anything else, and the reader of the line finds no
chunk. -/
theorem empty_rejected (count top : Nat) (tag : ByteArray) (stated : El L.carrier .bool) :
    meaning L verifierCode [count + 1, top] [.bytes tag, .bool stated, .bytes ⟨#[]⟩] =
      exit .reject := by
  have install : LineInstallation L 1 1 := (lineTable_installs table found rfl assembly_valid
    (List.mem_singleton_self _)).installation
  have process := lineInstance_process install Generated.root 0 hearer decision [count + 1, top]
    repeated.signature.claim repeated.signature.transcript repeated.signature.output [] .bool rfl
    (tag, stated, ⟨#[]⟩, ())
  erw [process]
  unfold lineProcess
  split
  swap
  · rename_i chunked
    exact absurd rfl chunked
  obtain ⟨next, hears⟩ := hearer_hears count top stated
  rw [value_hearing] at hears
  obtain ⟨operation, rest, receives, first⟩ :=
    receives_first (Generated.only (I := L) (count + 1) top stated) hears
  erw [first, simulateQ_run_query_bind, lineReader_receive _ _ _ operation receives]
  have empty : chunkFrames.next ([] : List UInt8) = none := rfl
  simp only [empty, exit_bind]

-- At one round and at three, at the size four, the kernel computes it, through no hole: the
-- verifier stands at the rejection.
example (stated : Bool) :
    exitAt (meaning L verifierCode [1, 3] [.bytes ⟨#[7]⟩, .bool stated, .bytes ⟨#[]⟩]) =
      some .reject := by
  cases stated <;> kernel_rfl
example (stated : Bool) :
    exitAt (meaning L verifierCode [3, 3] [.bytes ⟨#[7]⟩, .bool stated, .bytes ⟨#[]⟩]) =
      some .reject := by
  cases stated <;> kernel_rfl

/-! ## The misses of a slot -/

-- Below the size four, a power of two, a slot's byte cut to two bits is always below the size:
-- a slot misses no challenge.
example : (lineDraw L 1 1 0 (challengeCoin 3) fun _ _ => 255).isSome = true := by decide +kernel
example : (lineDraw L 1 1 0 (challengeCoin 3) fun _ _ => 6).isSome = true := by decide +kernel

-- Below the size three, a slot misses where its byte cut to two bits is three, as at the bytes
-- three and 255, and holds the challenge elsewhere.
example : lineDraw L 1 1 0 (challengeCoin 2) (fun _ _ => 3) = none := by decide +kernel
example : lineDraw L 1 1 0 (challengeCoin 2) (fun _ _ => 255) = none := by decide +kernel
example : (lineDraw L 1 1 0 (challengeCoin 2) fun _ _ => 6).isSome = true := by decide +kernel

-- A uniform seed misses below the size three with one quarter, the share of the values of two
-- bits not below three, and below the size four never.
example : Pr{let seed ← $ᵗ (Seed 1 1)}[Completeness.missing L 2 seed] = 1 / 4 := by
  rw [Completeness.rare L (by decide), Completeness.miss, show bitLength 2 = 2 by decide,
    challengeSize_eq]
  norm_num
example : Pr{let seed ← $ᵗ (Seed 1 1)}[Completeness.missing L 3 seed] = 0 := by
  rw [Completeness.rare L (by decide), Completeness.miss, show bitLength 3 = 2 by decide,
    challengeSize_eq]
  norm_num

-- The stated error at one round and no query is that share: one quarter below the size three,
-- none below the size four.
example : errorAt [1, 2] (fun _ => 0) [] complete.error = some (1 / 4) := by
  rw [Completeness.errorAt_complete 1 2, Completeness.miss,
    show bitLength 2 = 2 by decide, challengeSize_eq]
  norm_num
example : errorAt [1, 3] (fun _ => 0) [] complete.error = some 0 := by
  rw [Completeness.errorAt_complete 1 3, Completeness.miss,
    show bitLength 3 = 2 by decide, challengeSize_eq]
  norm_num
-- At the top value 255 a slot misses no challenge, and at two rounds and one query the stated
-- error is zero, where the error of soundness is `3 / 256`.
example : errorAt [2, 255] (fun _ => 1) [] complete.error = some 0 := by
  rw [Completeness.errorAt_complete 2 255, Completeness.miss,
    show bitLength 255 = 8 by decide, challengeSize_eq]
  norm_num
-- At the top value 256, which no slot holds, the error still has a value: its bit length is
-- nine, and the share of the values of nine bits not below the size 257 is `255 / 512`. The kernel
-- computes the bit length in the error; the theorem gives it at every top value.
example : errorAt [1, 256] (fun _ => 0) [] complete.error = some (255 / 512) := by
  rw [Completeness.errorAt_complete 1 256, Completeness.miss,
    show bitLength 256 = 9 by decide, challengeSize_eq]
  norm_num
example (count top : Nat) (budget : Budget) :
    (errorAt [count, top] budget [] complete.error).isSome = true := by
  simp [Completeness.errorAt_complete]

/-! ## The prover and the coverage -/

-- The sender is generated and checked at two rounds and the size four, and takes the claim and a
-- value below the size.
example : ((scheme 2 3).prover vocabulary assembly.deployments).any
    (·.checked vocabulary false) = true := by decide +kernel
example : ((scheme 2 3).prover vocabulary assembly.deployments).map (parametersAt · [2, 3]) =
    some [.bytes, .bool, .bounded 4] := by decide +kernel
example : (scheme 2 3).proverInputs vocabulary assembly.deployments =
    some ⟨.bool, .bytes, .bounded 4⟩ := by decide +kernel
example : model.covers assembly.deployments (scheme 2 3) ⟨1, Nat.one_lt_two⟩ = true := by
  decide +kernel
example : model.covers assembly.deployments (scheme 2 2) ⟨1, Nat.one_lt_two⟩ = true := by
  decide +kernel

-- At the top value 256, which no slot holds, the goal is still covered: its error has a value,
-- and it is admission that refuses the scheme there (`QuodSchemesTests.RepeatedRound.Soundness`).
example : model.covers assembly.deployments (scheme 2 256) ⟨1, Nat.one_lt_two⟩ = true := by
  decide +kernel

-- The control: the relation of the empty tuple as the witness, which the prover cannot be given,
-- leaves the prover with no calling convention, and the goal of completeness uncovered.
example : ({ scheme 2 3 with relation := .mk { relation with
      signature := ⟨2, [.bool, .tuple []], .bool, ⟨[], []⟩⟩ } 0 [] [] [] [] } :
        CheckedScheme).proverInputs vocabulary assembly.deployments = none := by decide +kernel

-- Nor does the deployment with no coin serve: the reader of the transcript admits no hearer that
-- draws a coin, and the round draws one, so the scheme deployed with no coin generates no
-- verifier at any count and top value.
example (count top : Nat) :
    ({ scheme count top with deployment := Deployment.direct } : CheckedScheme).verifier
      vocabulary .transcriptAndChannel = none := by
  kernel_rfl

end QuodSchemesTests.RepeatedRound.Completeness
