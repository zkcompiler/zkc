import Zkc.Tests.Core.Deployment.LineHelpers

/-!
The samples of a scheme that derives them, under its lines and under the deployment's layers.

The two derive a sample from different operands: the layers give the declared definition the
bytes of the coin's site and a count that they keep across attempts, the line gives it the
bytes of the coin's place, which begin with a tag of their own and hold every frame of its
path, and `0`. So a row here does not ask for one proof: in a world that
gives no coin each prover returns the proof written out, each verifier accepts both proofs, and
both verifiers refuse each of eight changes of each. Beside the rows: the sampler is what
answers the coin; and the occurrences at which it is asked along a run, with the operands that
they give the declared definition, are written out for a loop, an application made twice and a
retried attempt.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

/-- Plain Schnorr with derived samples, at witness `7` and statement `13`. The two provers give
distinct proofs because the line hashes the coin's place whereas the layers hash its site. -/
theorem lines_sampled_schnorr_proves :
    sampledRowProves schnorrSamplesDecl schnorrSamplesDeployed 7 13 [8, 10] [4, 5] = true := by
  decide +kernel

theorem lines_sampled_schnorr_verifies_lined :
    sampledRowVerifies schnorrSamplesDecl schnorrSamplesDeployed 13 [8, 10] = true := by
  decide +kernel

theorem lines_sampled_schnorr_verifies_layered :
    sampledRowVerifies schnorrSamplesDecl schnorrSamplesDeployed 13 [4, 5] = true := by
  decide +kernel

/-- Schnorr with derived samples and application context bytes. -/
theorem lines_sampled_schnorr_app_proves :
    sampledRowProves schnorrSamplesAppDecl schnorrSamplesAppDeployed 7 13 [18, 2] [2, 1] = true := by
  decide +kernel

theorem lines_sampled_schnorr_app_verifies_lined :
    sampledRowVerifies schnorrSamplesAppDecl schnorrSamplesAppDeployed 13 [18, 2] = true := by
  decide +kernel

theorem lines_sampled_schnorr_app_verifies_layered :
    sampledRowVerifies schnorrSamplesAppDecl schnorrSamplesAppDeployed 13 [2, 1] = true := by
  decide +kernel

/-- Double subprotocol application with derived samples. -/
theorem lines_sampled_doubleApply_proves :
    sampledRowProves doubleApplySamplesDecl doubleApplySamplesDeployed 7 13 [3, 0, 4, 7]
      [16, 5, 9, 9] = true := by
  decide +kernel

theorem lines_sampled_doubleApply_verifies_lined :
    sampledRowVerifies doubleApplySamplesDecl doubleApplySamplesDeployed 13 [3, 0, 4, 7] = true := by
  decide +kernel

theorem lines_sampled_doubleApply_verifies_layered :
    sampledRowVerifies doubleApplySamplesDecl doubleApplySamplesDeployed 13 [16, 5, 9, 9] = true := by
  decide +kernel

/-- Looped Schnorr with derived samples. -/
theorem lines_sampled_loopSchnorr_proves :
    sampledRowProves loopSchnorrSamplesDecl loopSchnorrSamplesDeployed 7 13 [6, 8, 12, 5]
      [2, 1, 4, 6] = true := by
  decide +kernel

theorem lines_sampled_loopSchnorr_verifies_lined :
    sampledRowVerifies loopSchnorrSamplesDecl loopSchnorrSamplesDeployed 13 [6, 8, 12, 5] = true := by
  decide +kernel

theorem lines_sampled_loopSchnorr_verifies_layered :
    sampledRowVerifies loopSchnorrSamplesDecl loopSchnorrSamplesDeployed 13 [2, 1, 4, 6] = true := by
  decide +kernel

/-- Retried Schnorr with derived samples. -/
theorem lines_sampled_retrySchnorr_proves :
    sampledRowProves retrySchnorrDecl retrySchnorrDeployed 7 13 [9, 3] [3, 4] = true := by
  decide +kernel

theorem lines_sampled_retrySchnorr_verifies_lined :
    sampledRowVerifies retrySchnorrDecl retrySchnorrDeployed 13 [9, 3] = true := by
  decide +kernel

theorem lines_sampled_retrySchnorr_verifies_layered :
    sampledRowVerifies retrySchnorrDecl retrySchnorrDeployed 13 [3, 4] = true := by
  decide +kernel

/-- The row is a comparison that can fail: the lines of one declaration against the deployment
of another, whose application bytes differ, are no row, each side with its own proof. -/
theorem lines_sampled_fails :
    sampledRow schnorrSamplesDecl schnorrSamplesAppDeployed 7 13 [8, 10] [2, 1] = false ∧
    sampledRow schnorrSamplesAppDecl schnorrSamplesDeployed 7 13 [18, 2] [4, 5] = false := by
  decide +kernel

/-- **The sampler is what answers the prover's coin.** In a world that gives no coin the
prover of the scheme that derives its samples returns its proof, and the prover of the same
scheme without samples, which has lines, does not return. -/
theorem lines_sampler_answers :
    (linesOf schnorrSamplesDecl).map
      (fun L => linedProve deployModel 512 schnorrInputs noCoins L 7 13) = some (some [8, 10]) ∧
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
the prover under its lines and its retry (`Lines.provesUnder` on the scheme's own lines). -/
noncomputable def sampledAt (declaration : Declaration) (witness statement : Nat) :
    Option (List Occurrence × Option (List Nat)) :=
  (linesOf declaration).bind fun L =>
    match L.derived, schnorrInputs L.entry.ins witness statement with
    | some d, some ins =>
        match (runProcess deployModel noCoins L.prover
            ((recordingSampler (d.sample deployModel L (hideAll deployModel L.prover ins))).run
              (L.provesUnder deployModel (hideAll deployModel L.prover ins)
                (L.proverLines deployModel .derived (hideAll deployModel L.prover ins))) [])
            512).1 with
        | .ended (.returned out) => some (out.2, unitsOf deployModel L out.1.2)
        | _ => none
    | _, _ => none

/-- The two operands of the declared definition that an occurrence gives. -/
def sampleOperands (at_ : Occurrence) : List Nat × Nat := (encodePlace at_, at_.attempt)

/-- **Where the sampler is asked, and from what.** In a loop the coin is asked once an
iteration, and the bytes of the two places differ in the iteration's number; the bytes of the
site, which the deployment's layers give with a count, are the same for both. Under an
application made twice the places differ in the application's key. In a retried attempt the
places differ in the attempt's number, which is also the number given beside them. Every
place's bytes begin with the tag of a sample. Each run gives the proof of its row. -/
theorem lines_sample_operands :
    sampledAt loopSchnorrSamplesDecl 7 13 =
      some ([⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩, ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩], some [6, 8, 12, 5]) ∧
    [(⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence), ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩].map
        sampleOperands =
      [(sampleDomainTag ++ [1, 1, 169, 6, 0, 170, 6], 0),
        (sampleDomainTag ++ [1, 1, 169, 6, 1, 170, 6], 0)] ∧
    [(⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence), ⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩].map
        (fun at_ => encodeSite at_.site) = [[0, 170, 6], [0, 170, 6]] ∧
    sampledAt doubleApplySamplesDecl 7 13 =
      some ([⟨[.application ⟨740⟩], ⟨710⟩⟩, ⟨[.application ⟨741⟩], ⟨710⟩⟩],
        some [3, 0, 4, 7]) ∧
    [(⟨[.application ⟨740⟩], ⟨710⟩⟩ : Occurrence), ⟨[.application ⟨741⟩], ⟨710⟩⟩].map
        sampleOperands =
      [(sampleDomainTag ++ [1, 0, 228, 5, 198, 5], 0),
        (sampleDomainTag ++ [1, 0, 229, 5, 198, 5], 0)] ∧
    sampledAt retrySchnorrDecl 7 13 =
      some ([⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩, ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩], some [9, 3]) ∧
    [(⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩ : Occurrence), ⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩].map
        sampleOperands =
      [(sampleDomainTag ++ [1, 2, 153, 3, 0, 154, 3], 0),
        (sampleDomainTag ++ [1, 2, 153, 3, 1, 154, 3], 1)] := by
  decide +kernel

/-- **By the theorem, and not by comparing bytes**: the two occurrences at which the looped
scheme's sampler is asked, and the two at which the retried scheme's is
(`lines_sample_operands`), have two places each. `encodePlace_injective` at them. -/
theorem places_of_two_iterations_and_of_two_attempts :
    encodePlace (⟨[.iteration ⟨809⟩ 0], ⟨810⟩⟩ : Occurrence) ≠
        encodePlace (⟨[.iteration ⟨809⟩ 1], ⟨810⟩⟩ : Occurrence) ∧
      encodePlace (⟨[.attempt ⟨409⟩ 0], ⟨410⟩⟩ : Occurrence) ≠
        encodePlace (⟨[.attempt ⟨409⟩ 1], ⟨410⟩⟩ : Occurrence) :=
  ⟨fun same => absurd (encodePlace_injective same) (by decide),
    fun same => absurd (encodePlace_injective same) (by decide)⟩

end Zkc.Core.Tests.Deployment
