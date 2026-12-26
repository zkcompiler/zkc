module

public import Demonstrandum.Publication.Verdict
public import QuodSchemesTests.RepeatedRound.Published
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Semantics.Signature
import DemonstrandumTests.Support.KernelRfl
import QuodSchemes.Verdict

/-!
# The verdicts of the repeated round

**The kernel decides a verdict** at the published instance, on the bytes of a claim and of a proof
(`accepted`, `rejected`). So a theorem of Lean can say what the verifier of a digest gives of the
bytes that somebody holds.

**A run in the game ends with the verdict** where the hash answers as the named function
(`run_verdict`), at every count of rounds and every top value, and there is such a run from the
first state. One in which it answers as another function ends with another verdict
(`other_verdict`). Of a run that begins after such an answer the law says nothing, whatever claim
and proof the verifier is given (`silent_after_other`), since the hash holds that answer to the end.

**Every claim and every proof has a verdict** (`exists_verdict`), at every count and top value: the
library's law at this instance.

**What has no verdict**: an instance that is not well formed, one whose deployment means nothing and
one whose verifier is no program of its model; bytes that are no claim; and those at which a
verifier stops or draws. That a stop is no acceptance is held by the tests of `stopping` and
`halting`, and by the law of a run, which reaches a verifier that stops (`stopping_verdict`). No law
speaks of a verifier that draws, so the test of `drawn` alone holds that there is no verdict where
no function answers an operation.
-/

namespace QuodSchemesTests.RepeatedRound.Verdict

open Quod.Datum Demonstrandum OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Published
open QuodSchemesTests.RepeatedRound.Published

public section

/-! ## Decided verdicts -/

/-- The proof of the true claim that says 255 at each of two rounds is accepted. -/
theorem accepted :
    (deployed 2 255).verdict QuodLibrary.catalogue [1] [2, 255, 1, 2, 255, 1] = some true := by
  decide +kernel

/-- The proof of the false claim that says zero at each round is rejected. -/
theorem rejected :
    (deployed 2 255).verdict QuodLibrary.catalogue [0] [1, 0, 1, 0] = some false := by
  decide +kernel

-- The false claim at one round, with each value that the proof may say, at challenges below three
-- and below five. A verdict rests on the coin, and so on every byte that is hashed: the tag of the
-- instance, the claim and the value.
example : ([0, 1, 2].map fun said =>
    (deployed 1 2).verdict QuodLibrary.catalogue [0] [1, said]) =
      [some false, some false, some true] := by
  decide +kernel
example : ([0, 1, 2, 3, 4].map fun said =>
    (deployed 1 4).verdict QuodLibrary.catalogue [0] [1, said]) =
      [some false, some false, some true, some false, some false] := by
  decide +kernel

/-! ## The run in the game -/

/-- The bytes of a claim. -/
def written (claim : Bool) : List UInt8 := if claim then [1] else [0]

/-- What a statement asks of an instance holds at every count of rounds and every top value. -/
theorem runsAt (count top : Nat) :
    (deployed count top).RunsAt QuodLibrary.catalogue .bool assembly where
  formed := formed count top
  meant := meant
  verifies := ⟨verifier_runs count top, (publishes count top).alone, rfl, rfl⟩
  total := assembly.model.total_of_stopFree verifierCode [count, top] .bool .bytes
    (by decide +kernel) (publishes count top).rightly (by decide +kernel) rfl rfl rfl
    (by decide +kernel)

/-- What the verifier is given: the tag of the instance, a claim and a proof. -/
def given (count top : Nat) (claim : Bool) (proof : List UInt8) :
    List (Val assembly.model.interpretation.carrier) :=
  encodeAll assembly.model.interpretation.carrier _
    ((deployed count top).given (claim := .bool) claim proof)

/-- The run of the verifier in the game, from the first state. -/
noncomputable def played (count top : Nat) (claim : Bool) (proof : List UInt8) :
    ProbComp (Except Ending (Val assembly.model.interpretation.carrier) ×
      assembly.model.world.State) :=
  (assembly.model.runs verifierCode [count, top] (given count top claim proof)).run
    assembly.model.world.initial

/-- The function that the deployment names. -/
def named (count top : Nat) : AnswerFunction assembly.model.interpretation :=
  QuodLibrary.catalogue.answers (deployed count top).deployment assembly.model.interpretation

/-- **A run of the verifier in the game may end with the verdict of the instance, and does where the
hash answered as the named function.** -/
theorem run_verdict (count top : Nat) (claim : Bool) (proof : List UInt8) :
    (∃ ended last, (ended, last) ∈ support (played count top claim proof) ∧
      assembly.Agrees (named count top) last) ∧
    ∀ {ended last}, (ended, last) ∈ support (played count top claim proof) →
      assembly.Agrees (named count top) last →
        (deployed count top).verdict QuodLibrary.catalogue (written claim) proof = verdict ended :=
  have runs := runsAt count top
  ⟨QuodSchemes.exists_run runs.formed runs.meant runs.verifies.1
      (Assembly.agrees_initial assembly_valid _) _,
    QuodSchemes.verdict_of_run runs.formed runs.meant runs.verifies (by cases claim <;> rfl)⟩

/-- **Every claim and every proof has a verdict.** -/
theorem exists_verdict (count top : Nat) (claim : Bool) (proof : List UInt8) :
    ((deployed count top).verdict QuodLibrary.catalogue (written claim) proof).isSome :=
  (QuodSchemes.verdict_isSome_iff (runsAt count top) (written claim) proof).mpr
    ⟨claim, by cases claim <;> rfl⟩

/-! ## Another function -/

/-- The function that answers every line with a coin of zero. -/
def zeros : AnswerFunction assembly.model.interpretation := fun operation =>
  HashRule.reply assembly.model.interpretation.carrier operation.reply [0]

theorem zeros_accept : ((meaning assembly.model.interpretation verifierCode [2, 255]
    (given 2 255 false [1, 0, 1, 0])).answered zeros).bind verdict = some true := by
  decide +kernel

/-- The verifier asks the hash alone. -/
theorem asks_hash (count top : Nat) (claim : Bool) (proof : List UInt8) :
    Effects.Only (assembly.model.ideals.flatMap (·.provides))
      (meaning assembly.model.interpretation verifierCode [count, top]
        (given count top claim proof)) :=
  have runs := runsAt count top
  asks_alone runs.verifies.1
    (QuodSchemes.asks_services runs.formed runs.meant runs.verifies.1) _ _

/-- From the first state there is a run in which the hash answers as a function that answers all it
may be asked, and that run ends as the verifier does at the function. -/
theorem exists_played (count top : Nat) (claim : Bool) (proof : List UInt8)
    {answer : AnswerFunction assembly.model.interpretation}
    (answers : ∀ operation : Operation assembly.model.interpretation,
      operation.declaration.key ∈ assembly.model.ideals.flatMap (·.provides) →
      (answer operation).isSome) :
    ∃ ended last, (ended, last) ∈ support (played count top claim proof) ∧
      assembly.Agrees answer last ∧
      (meaning assembly.model.interpretation verifierCode [count, top]
        (given count top claim proof)).answered answer = some ended := by
  have only := asks_hash count top claim proof
  obtain ⟨ended, last, possible, agrees⟩ := Assembly.exists_run assembly_valid
    (Catalogue.followsAny_of_assembly QuodSchemes.catalogue_followsAny meant) answers only
    (Assembly.agrees_initial assembly_valid answer)
  exact ⟨ended, last, possible, agrees,
    (Assembly.run_answered assembly_valid only possible agrees).2⟩

theorem zeros_answers (operation : Operation assembly.model.interpretation)
    (inside : operation.declaration.key ∈ assembly.model.ideals.flatMap (·.provides)) :
    (zeros operation).isSome := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  obtain rfl := declaration_of_key (QuodLibrary.Transport.hash 1 1) declaration naturals types
    admitted rfl (List.contains_iff_mem.mpr inside)
  exact Option.isSome_iff_exists.mpr ((HashRule.exists_reply_iff (count := 1) rfl [0]).mpr rfl)

/-- **A run in which the hash answers as another function ends with another verdict**: where every
coin is zero, the verifier accepts the false claim and the proof that says zero at each round, which
it rejects at the named function (`rejected`). So by the law of a run the hash did not answer there
as the named function. -/
theorem other_verdict : ∃ ended last,
    (ended, last) ∈ support (played 2 255 false [1, 0, 1, 0]) ∧ assembly.Agrees zeros last ∧
      verdict ended = some true ∧ ¬ assembly.Agrees (named 2 255) last := by
  obtain ⟨ended, last, possible, agrees, ends⟩ :=
    exists_played 2 255 false [1, 0, 1, 0] zeros_answers
  have accepts : verdict ended = some true :=
    (congrArg (Option.bind · verdict) ends).symm.trans zeros_accept
  refine ⟨ended, last, possible, agrees, accepts, fun agrees => ?_⟩
  have rejects := (run_verdict 2 255 false [1, 0, 1, 0]).2 possible agrees
  rw [accepts] at rejects
  cases rejected.symm.trans rejects

/-- **Of a run after another answer the law says nothing.** A player that asks what the verifier
asks may leave the state of `other_verdict`. From there no run of the verifier ends in a state that
agrees with the named function, whatever claim and proof it is given. -/
theorem silent_after_other : ∃ first,
    (∃ ended, (ended, first) ∈ support (played 2 255 false [1, 0, 1, 0])) ∧
      ∀ (claim : Bool) (proof : List UInt8) {ended last},
        (ended, last) ∈ support ((assembly.model.runs verifierCode [2, 255]
          (given 2 255 claim proof)).run first) → ¬ assembly.Agrees (named 2 255) last := by
  obtain ⟨ended, first, possible, -, -, other⟩ := other_verdict
  exact ⟨first, ⟨ended, possible⟩, fun claim proof {_ _} possible agrees =>
    other (Assembly.run_answered assembly_valid (asks_hash 2 255 claim proof) possible agrees).1⟩

/-! ## A verifier that stops -/

/-- What the verifier that stops is given of the false claim and no byte of a proof. -/
def stopped : List (Val assembly.model.interpretation.carrier) :=
  encodeAll assembly.model.interpretation.carrier _
    ((running stopping).given (claim := .bool) false [])

/-- **A verifier that stops has no verdict there, by the law of a run**: there is a run of it in the
game in which the hash answers as the named function, and that run stops. No statement is about its
instance, since a statement asks that every run ends with an acceptance or a rejection. -/
theorem stopping_verdict :
    (running stopping).verdict QuodLibrary.catalogue (written false) [] = none := by
  have formed : (running stopping).wellFormed QuodLibrary.catalogue = true := by decide +kernel
  have verifies : assembly.model.IsProgram stopping [2, 255] [.bytes, .bool, .bytes]
      (.tuple []) := ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩
  obtain ⟨ended, last, possible, agrees⟩ := QuodSchemes.exists_run formed meant verifies.1
    (Assembly.agrees_initial assembly_valid _) stopped
  have stops : assembly.model.runs stopping [2, 255] stopped = pure (.error .stop) := by
    rw [Model.runs, show meaning assembly.model.interpretation stopping [2, 255] stopped =
      exit .stop from eq_exit_of_exitAt (by kernel_rfl)]
    exact Execution.run_exit _ _
  have ends : (ended, last) = (.error .stop, assembly.model.world.initial) :=
    (Set.ext_iff.mp (support_pure _) _).mp
      ((congrArg (fun run => (ended, last) ∈ support (run.run assembly.model.world.initial))
        stops).mp possible)
  cases ends
  exact QuodSchemes.verdict_of_run formed meant verifies rfl possible agrees

/-! ## What has no verdict -/

-- The published instance with a word changed that its deployment or its record has: another
-- language, and a name of the function that is not known. No claim and no proof has a verdict.
example (claim proof : List UInt8) : ({ deployed 2 255 with language := languageVersion + 1 } :
    Quod.Datum.Instance).verdict QuodLibrary.catalogue claim proof = none :=
  Instance.verdict_of_not_wellFormed (by decide +kernel) claim proof
example (claim proof : List UInt8) :
    (under (naming key% "sha2-256")).verdict QuodLibrary.catalogue claim proof = none :=
  Instance.verdict_of_not_wellFormed (by decide +kernel) claim proof

-- A deployment that does not carry the verifier: the line has another purpose than the one that the
-- verifier hashes, or the verifier hashes nothing and accepts.
example (claim proof : List UInt8) :
    (under elsewhere).verdict QuodLibrary.catalogue claim proof = none :=
  Instance.verdict_of_not_wellFormed (by decide +kernel) claim proof
example (claim proof : List UInt8) :
    (running (plain [.bytes, .bool, .bytes] Core.unit [] accept)).verdict QuodLibrary.catalogue
      claim proof = none :=
  Instance.verdict_of_not_wellFormed (by decide +kernel) claim proof

-- A deployment that means nothing, since two services answer one operation, at the catalogue at
-- which it is well formed. The published instance has a verdict at that catalogue too.
example : ((deployed 2 255).verdict doubled [1] [2, 255, 1, 2, 255, 1],
    answeredTwice.verdict doubled [1] [2, 255, 1, 2, 255, 1]) = (some true, none) := by
  decide +kernel

-- Verifiers in the scheme's line, of the true claim and no proof. The decision of the first
-- accepts. That of the others gives a Boolean, gives one where its type is that of the empty tuple,
-- and stops. All four instances are well formed.
example : [deciding Core.unit [] accept, answering, unchecked, stopping].map (fun verifier =>
    ((running verifier).wellFormed QuodLibrary.catalogue,
      (running verifier).verdict QuodLibrary.catalogue [1] [])) =
    [(true, some true), (true, none), (true, none), (true, none)] := by
  decide +kernel

/-- The transport of the library, where it makes every verifier. In the line of the library no
verifier draws. -/
def carrying : CatalogueUnit where
  record := QuodLibrary.Transport.record
  meaning use capacity :=
    (QuodLibrary.Transport.meaning use capacity).map ({ · with carries := fun _ _ _ => true })
  declared use capacity _ means := by
    obtain ⟨placed, supplied, rfl⟩ := Option.map_eq_some_iff.mp means
    exact QuodLibrary.Transport.unit.declared use capacity placed supplied
  counted use capacity _ means := by
    obtain ⟨placed, supplied, rfl⟩ := Option.map_eq_some_iff.mp means
    exact QuodLibrary.Transport.unit.counted use capacity placed supplied

/-- A verifier in the line that stops at the false claim and accepts the true one. -/
def halting : Resolved := deciding Core.unit []
  [.branch Core.unit .boolean 1 [.mk (.exit .stop :: accept) 0, .mk accept 0]]

-- A statement asks that every run ends with an acceptance or a rejection, so none is about its
-- instance, and the true claim has a verdict there.
example : ([[1], [0]].map fun claim =>
    (running halting).verdict QuodLibrary.catalogue claim []) = [some true, none] := by
  decide +kernel

/-- A verifier with no line that draws bytes and accepts. -/
def drawn (count : Nat) : Resolved :=
  let byte : Ty := .bounded (.literal 256)
  plain [.bytes, .bool, .bytes] Core.unit [Core.sample.key]
    (List.replicate count (.op byte Core.sample.key ⟨[], [byte]⟩ []) ++ accept)

-- No function answers a draw. Two verifiers whose interface has the draw, each a program of an
-- instance that is well formed: the one that draws nothing has a verdict, and the one that draws a
-- byte has none.
example : [drawn 0, drawn 1].map (fun verifier =>
    (assembly.model.runsCode false [2, 255] verifier, (running verifier).wellFormed [carrying],
      (running verifier).verdict [carrying] [1] [])) =
    [(true, true, some true), (true, true, none)] := by
  decide +kernel

/-- A verifier with no line that may ask the coin of an interaction, asks nothing and accepts. -/
def hearing : Resolved := plain [.bytes, .bool, .bytes] Core.unit [Core.coin.key] accept

-- The model runs it, and it does not run alone, so it has no verdict.
example : (assembly.model.runsCode false [2, 255] hearing, hearing.alone,
    (running hearing).wellFormed [carrying], (running hearing).verdict [carrying] [1] []) =
      (true, false, true, none) := by
  decide +kernel

-- The scheme's verifier at one natural in place of two.
example : ({ deployed 2 255 with naturals := [2] } : Quod.Datum.Instance).verdict
    QuodLibrary.catalogue [1] [2, 255, 1, 2, 255, 1] = none := by
  decide +kernel

-- Bytes that are no claim, with a proof that the verifier accepts of the true one: none, a byte
-- that is no Boolean, the true claim with a byte more, and in a longer form.
example : [[], [2], [1, 0], [129, 0]].all fun claim =>
    ((deployed 2 255).verdict QuodLibrary.catalogue claim [2, 255, 1, 2, 255, 1]).isNone := by
  decide +kernel

end

end QuodSchemesTests.RepeatedRound.Verdict
