module

import Demonstrandum.Bridge.Line.Transport
import Demonstrandum.Semantics.Checked.EffectBound
import DemonstrandumTests.Support.KernelRfl
import Quod.Datum.Check.Code
import QuodLibrary.Transport.Line
import QuodLibraryTests.Support.FixedRun
import QuodLibraryTests.Transport.Programs
import QuodLibraryTests.Transport.Table

/-!
# A verifier whose slot gives no coin

A slot of a seed gives a coin of a type where the slot's values reduce to those of the type: one
byte does to four values, and not to 251 (`Demonstrandum.slotSupports`). Where it does not, the
verifier over the line rejects at the coin.

The verifier here draws a number below a bound, hears nothing and accepts every number. **At the
bound 251 and one slot of one byte it accepts no proof** (`accepts_none`): whatever the tag, the
claim and the bytes of the proof are, and from every state of the random function that the hash is.
At the bound 4 it accepts the empty proof (`accepts_empty`).

That the slots of a deployment give the coins of a scheme is therefore asked beside its soundness
(`Demonstrandum.CheckedScheme.coinsDrawn`).
-/

namespace QuodLibraryTests.Transport.Undrawn

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodLibraryTests.FixedRun (lineHash lineSeed)
open QuodLibraryTests.Transport.Programs (tag)
open QuodLibraryTests.Transport.Table

/-! ## The verifier -/

/-- A number below a bound. -/
abbrev below (limit : Nat) : Ty := .bounded (.literal limit)

/-- Code of a claim that draws a number below a bound, and gives it. -/
def drawing (limit : Nat) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool], below limit, [Core.coin.key, Core.receive.key]⟩
  body := .mk [.op (below limit) Core.coin.key ⟨[], [below limit]⟩ []] 0

/-- Code of a claim and such a number that accepts. -/
def accepting (limit : Nat) : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, below limit], Core.unit, ⟨[], []⟩⟩
  body := .mk [.compute Core.unit (.tuple [])] 0

/-- The two in hand. -/
def hearer (limit : Nat) : Resolved := .mk (drawing limit) 0 [] [] [] []
def decision (limit : Nat) : Resolved := .mk (accepting limit) 0 [] [] [] []

/-- The verifier over the line of the table, at one slot of one byte. -/
def verifier (limit : Nat) : Resolved :=
  lineInstance (lineRoot purpose) 0 1 1 (hearer limit) (decision limit) 0
    [.bool, below limit, Core.unit]

/-- It is checked code at either bound. -/
example : [4, 251].map (fun limit => (verifier limit).checked (vocabulary 1 1)) = [true, true] := by
  decide +kernel

/-- **What the verifier says of the empty proof**, where a fixed function is in the place of the
hash: at the bound 4 it ends with a value, which is to accept, and at the bound 251 it rejects. -/
theorem accepts_empty : [4, 251].map (fun limit =>
    match ((FixedRun.run (lineHash L 1 1 (lineSeed 0)) (meaning L (verifier limit) []
      [.bytes tag, .bool true, .bytes .empty])).run []).1 with
    | .ok _ => none
    | .error which => some which) = [none, some .reject] := by decide +kernel

/-! ## No coin -/

/-- The coin that the verifier draws at the bound 251. -/
def coin : Coins := ⟨.bounded 251, by decide +kernel⟩

/-- A slot of one byte gives none of that type. -/
theorem gives_none (seed : Seed 1 1) : lineDraw L 1 1 0 coin seed = none :=
  (dite_eq_left Nat.one_pos).trans (dite_eq_right (by rw [List.length_ofFn]; decide))

/-- The verifier draws first, at either claim. -/
theorem draws (stated : Bool) : ∃ next, hearingOfBy L (chunkReader L 0)
    (meaning L (hearer 251) [] [encode L.carrier .bool stated]) = .coin coin next := by
  cases stated <;> exact ⟨_, rfl⟩

/-- **Where the first coin of a block is none, no chunks are heard to the end**, whatever they are
and whatever the cell of the block is answered as. -/
theorem replay_none {m : Type → Type} [Monad m] [LawfulMonad m] {Message Transcript : Type}
    {draw : Nat → (type : Coins) → Seed 1 1 → Option (CoinOf L type)} {type : Coins}
    (none_given : ∀ seed, draw 0 type seed = none)
    (next : CoinOf L type → Hearing Message Coins (CoinOf L) Transcript)
    (cell : List Message → m (Seed 1 1)) (chunks : List Message) :
    ∃ asked : m (Seed 1 1), replay draw cell (.coin type next) [] chunks =
      asked >>= fun _ => pure none :=
  ⟨cell [], by cases chunks <;> simp [replay, settle, Hearing.blockFrom, none_given]⟩

/-- **The verifier accepts no proof**: at every tag, every claim and all bytes of a proof, from
every state of the random function that the hash is. -/
theorem accepts_none (said : ElAll L.carrier [.bytes, .bool, .bytes])
    (cache : (ByteArray →ₒ Seed 1 1).QueryCache) :
    ∀ accepted ∈ support ((accepts <$> table.model.runs (verifier 251) []
      (encodeAll L.carrier _ said)).run' (table.state cache)), accepted = false := by
  have runs := lineInstance_accepts table.model lineInstalled.installation table.state
    (lineRoot purpose) 0 (hearer 251) (decision 251) [] .bool (below 251) Core.unit .bool rfl
    said _ (fun before state => lineInstalled.answers _ _ before state)
    (Effects.of_checked L false (hearer 251) (by decide +kernel) [] _) cache
  intro accepted reached
  replace reached := runs ▸ reached
  cases parsed : chunkFrames.parse said.2.2.1.data.toList with
  | none => simpa [parsed] using reached
  | some chunks =>
    obtain ⟨next, first⟩ := draws said.2.1
    obtain ⟨asked, none⟩ := replay_none gives_none next (fun before =>
      (ByteArray →ₒ Seed 1 1).randomOracle ⟨(addressCell (lineRoot purpose).data.toList
        (lineInput L 0 [] .bool said.1 said.2.1) before).toArray⟩) chunks
    rw [parsed] at reached
    dsimp only at reached
    erw [first, none] at reached
    obtain ⟨answer, left, rest⟩ := (mem_support_bind_iff _ _ _).mp reached
    obtain ⟨_, -, gave⟩ := (mem_support_bind_iff _ _ _).mp left
    cases (mem_support_pure_iff _ _).mp gave
    exact (mem_support_pure_iff _ _).mp rest

end QuodLibraryTests.Transport.Undrawn
