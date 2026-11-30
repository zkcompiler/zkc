import Zkc.Tests.Core.Deployment.Lines

/-!
The samples of a scheme that derives them, under its lines and under the deployment's layers.

The two derive a sample from different operands: the layers give the declared definition the
bytes of the coin's site and a count that they keep across attempts, the line gives it the
bytes of the coin's place and `0`. So a row here does not ask for one proof: in a world that
gives no coin each prover returns the proof written out, each verifier accepts both proofs, and
both verifiers refuse each of eight changes of each. Beside the rows: the sampler is what
answers the coin; and the occurrences at which it is asked along a run, with the operands that
they give the declared definition, are written out for a loop, an application made twice and a
retried attempt.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

unseal Zkc.Core.fnMeaning Zkc.Core.roleMeaning Zkc.Core.protocolMeaning

set_option maxRecDepth 16000

/-- A world that gives no coin. -/
def noCoins : Source deployModel := fun _ _ => none

/-- The lines of a declaration over the fixtures' program, where it has lines. -/
def linesOf (declaration : Declaration) : Option (Lines deployVocab) :=
  (Declaration.lines deployEncoder admittedSuite declaration).toOption.join

/-- **One row where the samples are derived**, in a world that gives no coin: the prover under
its lines gives `mine` and the deployed prover `theirs`; each of the two verifiers accepts
both; and both refuse every one of the eight changes of each (`changedProofs`). -/
def sampledRow (declaration : Declaration) (d : Deployed deployVocab) (witness statement : Nat)
    (mine theirs : List Nat) : Bool :=
  match linesOf declaration with
  | some L =>
      linedProve deployModel 512 schnorrInputs noCoins L witness statement == some mine &&
      layeredProve deployModel 512 schnorrInputs noCoins d witness statement == some theirs &&
      [mine, theirs].all fun proof =>
        linedVerify deployModel 512 schnorrInputs noCoins L statement proof &&
        layeredVerify deployModel 512 schnorrInputs noCoins d statement proof &&
        (changedProofs statement proof).all fun c =>
          !linedVerify deployModel 512 schnorrInputs noCoins L c.1 c.2 &&
          !layeredVerify deployModel 512 schnorrInputs noCoins d c.1 c.2
  | none => false

/-- The five fixtures that derive their samples, at the witness `7` and its statement `13`.
With no frame on the coin's path the bytes of its place are those of its site, and the two
provers give one proof; under an application, in a loop and in a second attempt they differ. -/
theorem lines_sampled :
    sampledRow schnorrSamplesDecl schnorrSamplesDeployed 7 13 [4, 5] [4, 5] = true ∧
    sampledRow schnorrSamplesAppDecl schnorrSamplesAppDeployed 7 13 [2, 1] [2, 1] = true ∧
    sampledRow doubleApplySamplesDecl doubleApplySamplesDeployed 7 13 [18, 2, 1, 2]
      [16, 5, 9, 9] = true ∧
    sampledRow loopSchnorrSamplesDecl loopSchnorrSamplesDeployed 7 13 [4, 7, 8, 6]
      [2, 1, 4, 6] = true ∧
    sampledRow retrySchnorrDecl retrySchnorrDeployed 7 13 [13, 2] [3, 4] = true := by
  decide +kernel

/-- The row is a comparison that can fail: the lines of one declaration against the deployment
of another, whose application bytes differ, are no row, each side with its own proof. -/
theorem lines_sampled_fails :
    sampledRow schnorrSamplesDecl schnorrSamplesAppDeployed 7 13 [4, 5] [2, 1] = false ∧
    sampledRow schnorrSamplesAppDecl schnorrSamplesDeployed 7 13 [2, 1] [4, 5] = false := by
  decide +kernel

/-- **The sampler is what answers the prover's coin.** In a world that gives no coin the
prover of the scheme that derives its samples returns its proof, and the prover of the same
scheme without samples, which has lines, does not return. -/
theorem lines_sampler_answers :
    (linesOf schnorrSamplesDecl).map
      (fun L => linedProve deployModel 512 schnorrInputs noCoins L 7 13) = some (some [4, 5]) ∧
    (linesOf schnorrDecl).map
      (fun L => linedProve deployModel 512 schnorrInputs noCoins L 7 13) = some none := by
  decide +kernel

/-- The sampler with a record: it answers a coin that nobody hears as `Samples.onRole` does,
and keeps the occurrences at which it was asked. -/
def recordingSampler (sample : Samples deployModel) :
    Channel (RSig deployModel) (RSig deployModel) Stop (List Occurrence) where
  clause
    | .own (.coin _) [] at_ _ _ τ, seen =>
        match sample at_ τ with
        | .ok v => .done (v, seen ++ [at_])
        | .error why => .halt why
    | op, seen => .call op fun reply => .done (reply, seen)

/-- The occurrences at which the sample of a scheme is asked along the prover's run in a world
that gives no coin, with the proof: the scheme's own sample under the recording sampler, around
the prover under the other lines. -/
def sampledAt (declaration : Declaration) (witness statement : Nat) :
    Option (List Occurrence × Option (List Nat)) :=
  (linesOf declaration).bind fun L =>
    match L.derived, schnorrInputs L.entry.ins witness statement with
    | some d, some ins =>
        d.samples.bind fun key =>
          let others : Lines deployVocab := { L with derived := some { d with samples := none } }
          match (runProcess deployModel noCoins L.prover
              ((recordingSampler (d.sample deployModel L key (hideAll deployModel L.prover ins))).run
                (others.proves deployModel (hideAll deployModel L.prover ins)) []) 512).1 with
          | .ended (.returned out) => some (out.2, unitsOf deployModel L out.1.2)
          | _ => none
    | _, _ => none

/-- The two operands of the declared definition that an occurrence gives. -/
def sampleOperands (at_ : Occurrence) : List Nat × Nat := (encodePlace at_, at_.attempt)

/-- **Where the sampler is asked, and from what.** In a loop the coin is asked once an
iteration, and the bytes of the two places differ in the iteration's number; the bytes of the
site, which the deployment's layers give with a count, are the same for both. Under an
application made twice the places differ in the application's key. In a retried attempt the
place is one and the number of the attempt differs. Each run gives the proof of its row. -/
theorem lines_sample_operands :
    sampledAt loopSchnorrSamplesDecl 7 13 =
      some ([⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩, ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩], some [4, 7, 8, 6]) ∧
    [(⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence), ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩].map
        sampleOperands = [([1, 1, 169, 6, 0, 170, 6], 0), ([1, 1, 169, 6, 1, 170, 6], 0)] ∧
    [(⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence), ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩].map
        (fun at_ => encodeSite at_.site) = [[0, 170, 6], [0, 170, 6]] ∧
    sampledAt doubleApplySamplesDecl 7 13 =
      some ([⟨[.application ⟨740⟩], ⟨710⟩⟩, ⟨[.application ⟨741⟩], ⟨710⟩⟩],
        some [18, 2, 1, 2]) ∧
    [(⟨[.application ⟨740⟩], ⟨710⟩⟩ : Occurrence), ⟨[.application ⟨741⟩], ⟨710⟩⟩].map
        sampleOperands = [([1, 0, 228, 5, 198, 5], 0), ([1, 0, 229, 5, 198, 5], 0)] ∧
    sampledAt retrySchnorrDecl 7 13 =
      some ([⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩, ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩], some [13, 2]) ∧
    [(⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩ : Occurrence), ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩].map
        sampleOperands = [([0, 154, 3], 0), ([0, 154, 3], 1)] := by
  decide +kernel

/-- **By the theorem, and not by comparing bytes**: the two occurrences at which the looped
scheme's sampler is asked (`lines_sample_operands`) have two places. `encodePlace_injective`
at them. -/
theorem places_of_two_iterations :
    encodePlace (⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence) ≠
      encodePlace (⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩ : Occurrence) :=
  fun same => absurd (encodePlace_injective same).1 (by decide)

/-- The same two occurrences under the frame of an attempt of any key and number, where no
fixture puts them (none retries a loop): `encodePlace_under_attempt` at two occurrences of a
program, which meet its hypotheses. -/
theorem places_of_two_iterations_retried (key : Key) (number : Nat) :
    encodePlace ((⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence).under (.attempt key number)) ≠
      encodePlace ((⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩ : Occurrence).under (.attempt key number)) :=
  fun same =>
    absurd (Occurrence.under_inj
      (encodePlace_under_attempt (a := ⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩)
        (b := ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩)
        (fun _ mem => by cases List.mem_singleton.mp mem; rfl)
        (fun _ mem => by cases List.mem_singleton.mp mem; rfl) key same rfl)).2 (by decide)

end Zkc.Core.Tests.Deployment
