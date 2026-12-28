module

import DemonstrandumTests.Support.KernelRfl
import QuodLibrary.Provers
import QuodSchemes.Record.OverLine
import QuodSchemes.RepeatedRound.Installation
import QuodSchemes.RepeatedRound.Instance
import QuodSchemesTests.RepeatedRound.Record

/-!
# A record whose slot has no room for its coins

Whether a deployment can draw the coins of a record is the word of what makes provers, and nothing
asks that the word is true (`Demonstrandum.PlacedProver.Lawful`). The library's says of the line
what the line does, so the repeated round at a top value that a slot of one byte does not reduce to
makes no instance beside it. Beside a unit that says that the line draws every coin (`lax`), the
same record makes one (`made_lax`).

**The theorem of soundness holds of that instance too** (`sound_lax`), since it asks nothing of what
makes provers. What it says there is little: **the verifier accepts no proof** (`accepts_none`), of
a true claim either. It hears the value of the first round, and then the slot gives no coin.

The theorem of completeness asks that what makes provers has the line's unit under its name. This
one has another (`not_listed`).
-/

namespace QuodSchemesTests.RepeatedRound.NoRoom

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.OverLine (overLine plainGoal blocks slotOf queriesOf sound_of_record)
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol

set_option maxRecDepth 100000

/-! ## The instance -/

/-- What makes provers of the line, as the library has it, but saying that a coin of every type is
drawn. -/
def lax : ProvingUnit where
  record := QuodLibrary.Transport.record
  runs use capacity := (proving.runs use capacity).map fun placed =>
    { placed with proves := placed.proves.map ({ · with decodes := fun _ _ => true }) }
  lawful use capacity placed runs := by
    obtain ⟨own, given, rfl⟩ := Option.map_eq_some_iff.mp runs
    have lawful := proving.lawful use capacity own given
    exact
      { commits := lawful.commits
        alone := fun proves here => by
          obtain ⟨said, is, rfl⟩ := Option.map_eq_some_iff.mp here
          exact lawful.alone said is
        asks := fun proves here => by
          obtain ⟨said, is, rfl⟩ := Option.map_eq_some_iff.mp here
          exact lawful.asks said is }

/-- **The record makes an instance beside that unit and none beside the library's**, at two rounds
and challenges below 251. -/
theorem made_lax :
    Rounds.scheme.made [2, 250] QuodLibrary.catalogue [lax] = some (deployed 2 250, proverCode) ∧
      Rounds.scheme.made [2, 250] QuodLibrary.catalogue QuodLibrary.provers = none := by
  decide +kernel

/-- What makes provers there has another unit than the line's under the line's name: the two say
different things of a coin below 251. -/
theorem not_listed :
    [lax].find? (·.record.name = QuodLibrary.Transport.record.name) ≠ some proving := by
  intro same
  have drawing : ∀ unit : ProvingUnit, some lax = some unit →
      ((unit.runs lineUse 1).bind (·.proves)).map (·.decodes (fun _ => none) (.bounded 251)) =
        some true := by
    rintro unit ⟨⟩
    decide +kernel
  exact absurd (drawing proving same) (by decide +kernel)

/-- **The theorem of soundness holds of the instance**, at the value of the goal's error. -/
theorem sound_lax : (deployed 2 250).Sound QuodLibrary.catalogue plainCarriers .bool
    (.bounded (challengeSize 250)) (fun claim _ => claim = true) fun budget =>
      (budget key% "line.queries" + (2 : Nat)) * (17 / 16 * (1 / (challengeSize 250 : Nat))) :=
  sound_of_record (text := Rounds.scheme) QuodLibrary.catalogue_line ⟨0, Nat.zero_lt_two⟩
    Record.ready made_lax.1 rfl (Record.argued (count := 2) (top := 250) (by decide +kernel))
    (Published.errorAt_sound 2 250)
    (fun budget => by
      have two : blocks Rounds.scheme [2, 250] = 2 := by decide +kernel
      have slot : slotOf Rounds.scheme.choices = 1 := by decide +kernel
      have queries : queriesOf Rounds.scheme.choices = key% "line.queries" := by decide +kernel
      rw [two, slot, queries, show Rounds.scheme.capacity [2, 250] = 1 by decide +kernel,
        slotRatio_one, pow_one, Nat.cast_add])
    ⟨false, fun _ => Bool.false_ne_true⟩ (Published.rounds_below (by decide))

/-! ## What the verifier hears -/

/-- The interpretation of the scheme's assembly, at its table. -/
abbrev L := table.model.interpretation

/-- The type of a challenge, to whose 251 values a byte does not reduce. -/
abbrev unfit := challengeCoin 250

/-- What a process does after a value of a type, where it asks for one of the type first. -/
def after {α : Type} (type : GroundTy) : Process L α → El L.carrier type → Process L α :=
  OracleComp.construct (C := fun _ => El L.carrier type → Process L α) (fun _ _ => exit .fault)
    fun asked rest _ value =>
      match asked, rest with
      | .inl operation, rest =>
        if same : type = operation.reply then rest (cast (congrArg (El L.carrier) same) value)
        else exit .fault
      | .inr _, _ => exit .fault

/-- What a hearing does after a challenge, where it draws one. -/
def afterCoin {Message Transcript : Type} :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf L) Transcript → CoinOf L unfit →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf L) Transcript
  | .coin type next, value => if same : unfit = type then next (same ▸ value) else .reject
  | _, _ => .reject

/-- The hearer at a claim. -/
abbrev hears (stated : Bool) : Process L (Val L.carrier) :=
  meaning L hearer [2, 250] [encode L.carrier .bool stated]

/-- The hearing of a process over the chunks of a proof. -/
abbrev heard (process : Process L (Val L.carrier)) := hearingOfBy L (chunkReader L 0) process

/-- The hearer hears a chunk first, and goes on where it reads as a value of the first round. -/
theorem hears_first (stated : Bool) : heard (hears stated) = .hear fun chunk =>
    match chunkReader L 0 (.bounded (challengeSize 250)) chunk with
    | some value => heard (after (.bounded (challengeSize 250)) (hears stated) value)
    | none => .reject := by
  cases stated <;> kernel_rfl

/-- After any value it draws a challenge. -/
theorem draws_next (stated : Bool) (value : El L.carrier (.bounded (challengeSize 250))) :
    heard (after (.bounded (challengeSize 250)) (hears stated) value) = .coin unfit
      (afterCoin (heard (after (.bounded (challengeSize 250)) (hears stated) value))) := by
  cases stated <;> kernel_rfl

/-- A slot of one byte gives no challenge. -/
theorem gives_none (index : Nat) (seed : Seed 1 1) : lineDraw L 1 1 index unfit seed = none := by
  have refuses : ¬ reduces 1 (Ranked.bounded (challengeSize 250)).size = true := by decide
  simp only [slotDraw]
  split
  · exact dite_eq_right (by rwa [List.length_ofFn])
  · rfl

/-- **No chunks are heard to the end**, whatever a cell of the line is answered as. -/
theorem replay_none {m : Type → Type} [Monad m] [LawfulMonad m] (stated : Bool)
    (cell : List (List UInt8) → m (Seed 1 1)) (chunks : List (List UInt8)) :
    ∃ asks : m Unit, replay (lineDraw L 1 1) cell (heard (hears stated)) [] chunks =
      asks >>= fun _ => pure none := by
  rw [hears_first]
  cases chunks with
  | nil => exact ⟨pure (), by simp [replay, settle]⟩
  | cons chunk rest =>
    simp only [replay, settle, pure_bind, List.nil_append]
    cases chunkReader L 0 (.bounded (challengeSize 250)) chunk with
    | none => exact ⟨pure (), by cases rest <;> simp [replay, settle]⟩
    | some value =>
      refine ⟨(fun _ => ()) <$> cell [chunk], ?_⟩
      dsimp only
      rw [draws_next]
      cases rest <;> simp [replay, settle, Hearing.blockFrom, gives_none]

/-- **The verifier accepts no proof**: at every tag, claim and bytes of a proof, from every state of
the random function that the hash is. -/
theorem accepts_none (given : ElAll L.carrier [.bytes, .bool, .bytes])
    (cache : (ByteArray →ₒ Seed 1 1).QueryCache) :
    ∀ accepted ∈ support ((accepts <$> table.model.runs (deployed 2 250).verifier [2, 250]
      (encodeAll L.carrier _ given)).run' (table.state cache)), accepted = false := by
  have runs := lineInstance_accepts table.model table_installed.installation table.state
    (lineRoot purpose) 0 hearer decision [2, 250] Repeated.description.signature.claim
    Repeated.description.signature.transcript Repeated.description.signature.output [] .bool rfl
    given _ (fun before state => table_installed.answers _ _ before state)
    ((lineDeployed table table_installed 2 250).only L _ _) cache
  intro accepted reached
  replace reached := runs ▸ reached
  cases parsed : chunkFrames.parse given.2.2.1.data.toList with
  | none => simpa [parsed] using reached
  | some chunks =>
    obtain ⟨asks, none⟩ := replay_none given.2.1 (fun before =>
      (ByteArray →ₒ Seed 1 1).randomOracle ⟨(addressCell (lineRoot purpose).data.toList
        (lineInput L 0 [2, 250] .bool given.1 given.2.1) before).toArray⟩) chunks
    rw [parsed] at reached
    dsimp only at reached
    erw [none] at reached
    simp at reached
    exact reached.2

end QuodSchemesTests.RepeatedRound.NoRoom
