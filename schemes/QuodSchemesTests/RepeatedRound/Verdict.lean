module

public import Demonstrandum.Publication.Verdict
public import QuodSchemesTests.RepeatedRound.Published
import Demonstrandum.Bridge.World.Total
import QuodSchemes.Verdict

/-!
# The verdicts of the repeated round

**The kernel decides a verdict** at the published instance, on the bytes of a claim and of a proof
(`accepted`, `rejected`). So a theorem of Lean can say what the verifier of a digest gives of the
bytes that somebody holds.

**The run in the game ends with the verdict** (`run_verdict`), at every count of rounds and every
top value, from a state that holds the values of the named function. From one that holds the values
of another function it ends with another verdict (`other_verdict`).

**Every claim and every proof has a verdict** (`exists_verdict`), at every count and top value: the
library's law at this instance.

**What has no verdict**: an instance that is not well formed, one whose deployment means nothing and
one whose verifier is no program of its model; bytes that are no claim; and those at which a
verifier stops or draws. The laws of the library say nothing of a verifier that does either. So the
tests of `stopping` and `halting` alone hold that a stop is no acceptance, and the test of `drawn`
alone that a run is none where no function answers an operation.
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

/-- **The run of the verifier in the game ends with the verdict of the instance**, from a state that
it leaves. -/
theorem run_verdict (count top : Nat) (claim : Bool) (proof : List UInt8) :
    ∃ held : assembly.model.world.State,
      (fun ended => (verdict ended.1, ended.2)) <$>
          (assembly.model.runs verifierCode [count, top]
            (encodeAll assembly.model.interpretation.carrier _
              ((deployed count top).given (claim := .bool) claim proof))).run held =
        pure ((deployed count top).verdict QuodLibrary.catalogue (written claim) proof, held) := by
  obtain ⟨held, gives⟩ :=
    (runsAt count top).exists_gives QuodSchemes.catalogue_holdsAny
      (QuodSchemes.asks_of_runsAt (runsAt count top))
  exact ⟨held, (runsAt count top).runs_eq gives (by cases claim <;> rfl) proof⟩

/-- **Every claim and every proof has a verdict.** -/
theorem exists_verdict (count top : Nat) (claim : Bool) (proof : List UInt8) :
    ((deployed count top).verdict QuodLibrary.catalogue (written claim) proof).isSome :=
  (QuodSchemes.verdict_isSome_iff (runsAt count top) (written claim) proof).mpr
    ⟨claim, by cases claim <;> rfl⟩

/-! ## Another function -/

/-- The function that answers every line with a coin of zero. -/
def zeros : AnswerFunction assembly.model.interpretation := fun operation =>
  HashRule.reply assembly.model.interpretation.carrier operation.reply [0]

/-- What the verifier is given of the false claim and the proof that says zero at each round. -/
def zero : ElAll assembly.model.interpretation.carrier [.bytes, .bool, .bytes] :=
  (deployed 2 255).given (claim := .bool) false [1, 0, 1, 0]

theorem zeros_accept : ((meaning assembly.model.interpretation verifierCode [2, 255]
    (encodeAll assembly.model.interpretation.carrier _ zero)).answered zeros).bind verdict =
      some true := by
  decide +kernel

/-- **From a state that holds the values of another function the run ends with another verdict**:
where every coin is zero, the verifier accepts the claim and the proof that it rejects at the named
function (`rejected`). -/
theorem other_verdict : ∃ held : assembly.model.world.State,
    (fun ended => (verdict ended.1, ended.2)) <$>
        (assembly.model.runs verifierCode [2, 255] (encodeAll _ _ zero)).run held =
      pure (some true, held) := by
  have checked : verifierCode.checked vocabulary false = true := by
    have runs := verifier_runs 2 255
    simp only [Model.runsCode, Bool.and_eq_true] at runs
    exact runs.1.1
  obtain ⟨held, gives⟩ := Assembly.exists_gives assembly_valid
    (Catalogue.holdsAny_of_assembly QuodSchemes.catalogue_holdsAny meant) zeros (by
      intro operation inside
      obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
      obtain rfl := declaration_of_key (QuodLibrary.Transport.hash 1 1) declaration naturals types
        admitted rfl (List.contains_iff_mem.mpr inside)
      exact Option.isSome_iff_exists.mpr
        ((HashRule.exists_reply_iff (count := 1) rfl [0]).mpr rfl))
  have asks := QuodSchemes.asks_of_runsAt (runsAt 2 255)
  obtain ⟨ended, ends, ran⟩ := Model.runs_answered checked (fun operation asked =>
    gives operation (asks _ asked)) [2, 255] (encodeAll _ _ zero)
  have accepts := zeros_accept
  rw [ends] at accepts
  exact ⟨held, by rw [ran, map_pure, show verdict ended = some true from accepts]⟩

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
