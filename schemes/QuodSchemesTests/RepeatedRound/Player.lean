module

import QuodSchemes.RepeatedRound.Soundness
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Bridge.Program.Verdict
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Theory.Route.Carried
import Demonstrandum.Semantics.Signature
import VCVio.OracleComp.Constructions.SampleableType.Measure
import DemonstrandumTests.Support.KernelRfl

/-! The game of soundness of the repeated round, played. At the table of the scheme's assembly and
the size four, the theory's template of soundness gives the game of the generated verifier, at one
round and at two (`plays`, `plays_two`). A player that asks nothing and gives the false claim with
a proof that says the value `0` at each round wins it at one round with exactly one chance in four
(`fixed_advantage`), which is the goal's error at no query but for the ratio of the bias of a slot:
the stated bound is attained up to that ratio (`attained`). At two rounds the decision accepts
where the coin of some round is `0`, and the player wins with exactly seven chances in sixteen
(`fixed_advantage_two`), below the goal's error there (`bounded_two`). The proof is written by hand
in the frames that the line's reader parses: a chunk per round, the length one and the byte zero.

The run of the verifier is the acceptance of the line from the empty cache
(`QuodLibrary.Transport.lineEntry_reads`); the kernel computes the hearing over chunks, at each
coin since the hearer computes the round's check live, and the decision at the transcripts that it
reaches, so no tie of projection is used. At each round the line hears the chunk, asks the random
function once at the cell after the chunks heard so far, and draws the coin from the byte of the
one slot of the seed, its residue modulo four; every byte gives a coin, and a fourth of them give
`0`. The line writes its cells injectively, so at two rounds the second cell differs from the first
and is drawn fresh (`cells_apart`). The equation of the run asks a bound of the bias of the slots,
which is no part of the acceptance: the ratio infinity serves, for every draw (`drawWithin_top`).
The game of soundness counts an acceptance, and the line counts what is not a rejection; the two
agree at a verifier that the check of totality admits, since code that the check admits never stops
(`Demonstrandum.meaning_neverStops`), at the verifier and at the hearer; so the advantages and the
games that the template gives rest on no hole.

The control is a round at fault: its check compares the bytes of the value said with themselves,
so every round passes. The variant is checked and admitted. Its hearer is not the scheme's, since
the hearer runs the round's check live, but it hears the same chunks and draws the same coins
(`faulty_hears_zero`, `faulty_hears_two_second`), and the same player wins its game always, at one
round and at two (`faulty_advantage`, `faulty_advantage_two`), so the statement of the goal of
soundness with the scheme's error is false for it (`faulty_refuted`, `faulty_refuted_two`). At two
rounds the scheme's own player stays below that error. -/

namespace QuodSchemesTests.RepeatedRound.Player

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Transport OracleSpec OracleComp
open QuodSchemes.RepeatedRound QuodSchemes.RepeatedRound.Protocol
open QuodSchemes.RepeatedRound.Generated (hearer decision decision_checked decision_keys)

attribute [local irreducible] QuodSchemes.RepeatedRound.Generated.hearer
  QuodSchemes.RepeatedRound.Generated.decisionCode

/-- The interpretation of the scheme's assembly, at its table. -/
abbrev L := table.model.interpretation

/-- The coins are drawn by the uniform sampler of every coin type. -/
instance coins (type : CoinTypeOf vocabulary) : SampleableType (CoinOf L type) :=
  sampling.uniform type

/-! ## A drawing of slots with no bound on its bias -/

section Within

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed : Type}
  [∀ type, SampleableType (Coin type)] [SampleableType Seed]

omit [SampleableType Seed] in
/-- The coins that a block draws from a seed are coins that the uniform block draws. -/
theorem blockFrom_mem_support (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) :
    (hearing : Hearing Message CoinType Coin Transcript) → (index : Nat) → (seed : Seed) →
      ∀ {coins after}, hearing.blockFrom draw index seed = some (coins, after) →
        (coins, after) ∈ support hearing.block
  | .done _, _, _, _, _, found => by
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    simp [Hearing.block]
  | .reject, _, _, _, _, found => by
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    simp [Hearing.block]
  | .hear _, _, _, _, _, found => by
    simp only [Hearing.blockFrom, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    simp [Hearing.block]
  | .coin type next, index, seed, coins, after, found => by
    simp only [Hearing.blockFrom] at found
    split at found
    · cases found
    · rename_i value _
      split at found
      · cases found
      · rename_i rest later inner
        simp only [Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl⟩ := found
        simp only [Hearing.block, mem_support_bind_iff, support_uniformSample, Set.mem_univ,
          true_and, support_pure, Set.mem_singleton_iff]
        exact ⟨value, (rest, later), blockFrom_mem_support draw (next value) (index + 1) seed inner,
          rfl⟩

/-- Every draw is within the ratio infinity of the uniform block: what a seed draws, the uniform
block draws with a positive chance. -/
theorem drawWithin_top (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (hearing : Hearing Message CoinType Coin Transcript) : DrawWithin draw ⊤ hearing := by
  intro event
  by_cases some : ∃ seed coins after,
      hearing.blockFrom draw 0 seed = some (coins, after) ∧ event coins
  · obtain ⟨seed, coins, after, found, held⟩ := some
    have positive : 0 < Pr{let drawn ← hearing.block}[event drawn.1] :=
      (prEvent_pos_iff _ _).mpr
        ⟨(coins, after), blockFrom_mem_support draw hearing 0 seed found, held⟩
    rw [ENNReal.top_mul positive.ne']
    exact le_top
  · refine le_of_eq_of_le ((SampleableType.prEvent_uniformSample_eq_zero_iff _).mpr ?_) zero_le
    rintro seed ⟨coins, after, found, held⟩
    exact some ⟨seed, coins, after, found, held⟩

end Within

/-! ## The hearing over chunks at one round and the size four -/

/-- The coin type of a challenge below the size four. -/
abbrev four := challengeCoin 3

/-- The chunk of the value `0` below the size four: one byte. -/
abbrev zero : List UInt8 := [0]

/-- The transcript of the loop at one round, of the value `0` said and a coin drawn: the sequence
of the rounds' transcripts, each alone in a tuple, alone in the transcript's tuple. -/
def heardWith (drawn : CoinOf L four) : Val L.carrier :=
  .tuple [.sequence #[.tuple [.tuple [.nat 0, .nat drawn.val]]]]

/-- What a hearing hears first, where it hears first. -/
def firstHeard {Message CoinType : Type} {Coin : CoinType → Type} {Transcript : Type} :
    Hearing Message CoinType Coin Transcript → Message → Hearing Message CoinType Coin Transcript
  | .hear next => next
  | _ => fun _ => .reject

/-- The hearing over chunks of a hearer at the false claim, at a count of rounds and the size
four. -/
abbrev hearingOf (count : Nat) (hears : Resolved) :=
  (chunkInteraction L 0 hears decision [count, 3] .bool).hearing false

/-- The hearing over chunks of the scheme's hearer at the false claim, at one round. -/
abbrev falseHearing := hearingOf 1 hearer

/-- What a hearing does after a coin below the size four, where it draws one. -/
def afterCoin {Message Transcript : Type} :
    Hearing Message (CoinTypeOf vocabulary) (CoinOf L) Transcript → CoinOf L four →
      Hearing Message (CoinTypeOf vocabulary) (CoinOf L) Transcript
  | .coin type next, drawn => if same : four = type then next (same ▸ drawn) else .reject
  | _, _ => .reject

/-- A hearing that draws a coin below the size four goes on at each coin as it does after it. The
kernel computes the hearing at each coin: what the hearer does after a coin depends on the check
of the round at that coin. -/
theorem drawn_each {Message Transcript : Type}
    {hearing : Hearing Message (CoinTypeOf vocabulary) (CoinOf L) Transcript}
    {ends : CoinOf L four → Hearing Message (CoinTypeOf vocabulary) (CoinOf L) Transcript}
    (draws : hearing = .coin four (afterCoin hearing))
    (each : ∀ drawn, afterCoin hearing drawn = ends drawn) : hearing = .coin four ends :=
  draws.trans (congrArg _ (funext each))

/-- The scheme's hearer hears a chunk first. -/
theorem hears_first : falseHearing = .hear (firstHeard (falseHearing)) := by
  kernel_rfl

/-- At the chunk of the value `0`, the hearer draws one coin below the size and ends with the
transcript of the value said and the coin. -/
theorem hears_zero :
    firstHeard (falseHearing) zero = .coin four fun drawn => .done (heardWith drawn) := by
  refine drawn_each (by kernel_rfl) fun drawn => ?_
  obtain ⟨value, below⟩ := drawn
  rcases value with _ | _ | _ | _ | value
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact absurd below (by rw [challengeSize_eq]; omega)

/-- The replay of the chunk of the value `0` along a hearing that hears it and draws one coin
below the size draws the coin of one block from the seed of the cell after that chunk. -/
theorem replay_zero {m : Type → Type} [Monad m] [LawfulMonad m] {Seed : Type}
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf L type))
    (cell : List (List UInt8) → m Seed)
    {hearing : Hearing (List UInt8) (CoinTypeOf vocabulary) (CoinOf L) (Val L.carrier)}
    (first : hearing = .hear (firstHeard hearing))
    (zeroed : firstHeard hearing zero = .coin four fun drawn => .done (heardWith drawn)) :
    replay draw cell hearing [] [zero] =
      (fun seed => (draw 0 four seed).map fun drawn =>
        ([.heard zero, .coin four drawn], heardWith drawn)) <$> cell [zero] := by
  rw [first]
  simp only [replay, settle, pure_bind, List.nil_append, zeroed, map_eq_bind_pure_comp,
    bind_assoc]
  refine bind_congr fun seed => ?_
  simp only [Function.comp_apply, pure_bind, Hearing.blockFrom]
  cases draw 0 four seed <;> simp

/-- A process that ends with a value does not reject. -/
theorem stands_of_value {process : Process L (Val L.carrier)} {value : Val L.carrier}
    (ends : process = pure value) : process ≠ exit .reject := by
  intro same
  have stands := congrArg exitAt (ends.symm.trans same)
  have atValue : exitAt (pure value : Process L (Val L.carrier)) = none := rfl
  have atExit : exitAt (exit .reject : Process L (Val L.carrier)) = some .reject := rfl
  rw [atValue, atExit] at stands
  cases stands

/-- A process that exits with a rejection rejects. -/
theorem rejects_of_exitAt {process : Process L (Val L.carrier)}
    (exits : exitAt process = some .reject) : ¬ process ≠ exit .reject :=
  fun apart => apart (eq_exit_of_exitAt exits)

/-- The decision of the scheme at the false claim, at one round and the size four, accepts the
transcript of the value `0` said exactly where the coin is `0`. -/
theorem decision_accepts (drawn : CoinOf L four) :
    meaning L decision [1, 3] [.bool false, heardWith drawn] ≠ exit .reject ↔ drawn.val = 0 := by
  obtain ⟨value, below⟩ := drawn
  rcases value with _ | _ | _ | _ | value
  · exact iff_of_true (stands_of_value (value := .tuple []) (by kernel_rfl)) rfl
  · exact iff_of_false (rejects_of_exitAt (by kernel_rfl)) (by simp)
  · exact iff_of_false (rejects_of_exitAt (by kernel_rfl)) (by simp)
  · exact iff_of_false (rejects_of_exitAt (by kernel_rfl)) (by simp)
  · exact absurd below (by rw [challengeSize_eq]; omega)

/-- Coins below the size four are compared as naturals below four. -/
abbrev coinsEq : DecidableEq (CoinOf L four) :=
  inferInstanceAs (DecidableEq (Fin (challengeSize 3)))

attribute [local instance] coinsEq

/-- The residue of a byte modulo four, as a coin below the size four. -/
def cut (byte : Fin 256) : CoinOf L four :=
  ⟨byte.val % 4, by rw [challengeSize_eq]; exact Nat.mod_lt _ (by decide)⟩

/-- The coin below the size four that a seed of one slot of one byte gives: the residue of its
byte. Every byte gives a coin. -/
theorem draw_four (seed : Seed 1 1) : lineDraw L 1 1 0 four seed = some (cut (seed 0 0)) := by
  have each : ∀ byte : Fin 256, lineDraw L 1 1 0 four (fun _ _ => byte) = some (cut byte) := by
    decide +kernel
  have constant : seed = fun _ _ => seed 0 0 :=
    funext fun slot => funext fun byte => by rw [Subsingleton.elim slot 0, Subsingleton.elim byte 0]
  rw [constant]
  exact each _

/-- A uniform seed of one slot of one byte gives the coin `0` below the size four with one
chance in four: a fourth of the bytes are multiples of four. -/
theorem chance : Pr{let seed ← $ᵗ (Seed 1 1)}[(cut (seed 0 0)).val = 0] = 1 / 4 := by
  rw [SampleableType.prEvent_uniformSample]
  have multiples : (Finset.univ.filter fun seed : Seed 1 1 => (cut (seed 0 0)).val = 0).card =
      64 := by decide +kernel
  have seeds : Fintype.card (Seed 1 1) = 256 := by simp
  rw [multiples, seeds, ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-! ## The game at a decision -/

/-- The verifier that the line's reader gives around a hearer and a decision. -/
abbrev verifierWith (hears decides : Resolved) : Resolved :=
  lineEntry purpose 0 1 1 hears decides 2
    [repeated.signature.claim, repeated.signature.transcript, repeated.signature.output] []

/-- The game of soundness at a count of rounds and the size four, at that verifier and the
scheme's relation, in the model of the assembly's table. -/
noncomputable abbrev gameWith (count : Nat) (hears decides : Resolved) : Game :=
  table.model.sound (verifierWith hears decides) relationR [count, 3] .bool .bytes
    (.bounded (challengeSize 3))

/-- The proof of one chunk, the value `0`, written by hand in the frames that the reader parses:
the length one and the byte zero. -/
def proof : ByteArray := ⟨#[1, 0]⟩

theorem proof_frames : chunkFrames.write [zero] = proof.data.toList := by decide

theorem proof_parsed : chunkFrames.parse proof.data.toList = some [zero] := by decide

/-- What the player gives: the empty tag, the false claim and a proof. -/
def givenWith (bytes : ByteArray) : ElAll L.carrier [.bytes, .bool, .bytes] :=
  (⟨#[]⟩, false, bytes, ())

/-- What the player gives at one round. -/
abbrev given := givenWith proof

/-- The player: it asks nothing and gives the false claim with a proof. -/
noncomputable def fixedWith (count : Nat) (hears decides : Resolved) (bytes : ByteArray) :
    (gameWith count hears decides).Player := fun _ => pure (givenWith bytes)

/-- The player asks nothing. -/
theorem fixed_free (count : Nat) (hears decides : Resolved) (bytes : ByteArray) :
    (gameWith count hears decides).within (fun _ => 0) (fixedWith count hears decides bytes) :=
  fun _ _ _ => isQueryBoundP_pure _ _ _

/-- No witness is in the relation with the false claim. -/
theorem unrelated (count : Nat) : ¬ ∃ witnessed : El L.carrier (.bounded (challengeSize 3)),
    relates L relationR [count, 3] [encode L.carrier .bool false,
      encode L.carrier (.bounded (challengeSize 3)) witnessed] := by
  rintro ⟨witnessed, held⟩
  have both := (Generated.relation_meaning count 3 false _).symm.trans held
  simp at both

/-- A checked decision that performs nothing ends with a value or an exit. -/
theorem decides_of_checked (count : Nat) {decides : Resolved}
    (checked : decides.checked vocabulary false = true)
    (quiet : decides.signature.interface.keys = []) (stated : El L.carrier .bool)
    (transcript : Val L.carrier) :
    ∃ outcome : Except Ending (Val L.carrier),
      meaning L decides [count, 3] [encode L.carrier .bool stated, transcript] = orEnd outcome :=
  Effects.orEnd_of_only (by
    have bound := Effects.of_checked L false decides checked [count, 3]
      [encode L.carrier .bool stated, transcript]
    rwa [quiet] at bound)

/-- The line of the game at a hearer and a decision, at a count of rounds: the line over chunks
of the two, the drawing of slots with the ratio infinity, and the cells of the line's root at
those naturals. -/
noncomputable abbrev lineWith (count : Nat) (hears decides : Resolved) (bytes : ByteArray) :
    ProbComp Bool :=
  lineAccepts ((chunkInteraction L 0 hears decides [count, 3] .bool).comap Prod.snd)
    ⟨Seed 1 1, lineDraw L 1 1, ⊤, fun hearing _ => drawWithin_top (lineDraw L 1 1) hearing⟩
    (taggedLine L (lineRoot purpose 0 1 1 hears decides 2 [repeated.signature.claim,
      repeated.signature.transcript, repeated.signature.output] []) 0 [count, 3] .bool)
    (taggedRead L .bool (givenWith bytes)) ∅

/-- A hearer that the line takes at a count of rounds: it asks only `receive` and `coin`, and it
ends with a verdict on every path. -/
def Heard (count : Nat) (hears : Resolved) : Prop :=
  (∀ stated, Effects.Only [Core.coin.key, Core.receive.key]
      (meaning L hears [count, 3] [encode L.carrier .bool stated])) ∧
    ∀ stated, EndsByVerdict (meaning L hears [count, 3] [encode L.carrier .bool stated])

/-- The scheme's hearer is one that the line takes. -/
theorem hearer_heard (count : Nat) : Heard count hearer :=
  ⟨fun _ => (lineDeployed table table_installed read count 3).only L _ _, Generated.total count 3⟩

/-- **The advantage of the player** at the game of a hearer that the line takes and a checked
decision that performs nothing, at a verifier that is total: the chance that the line accepts
what it gives. The run of the verifier is the acceptance of the line
(`QuodLibrary.Transport.lineEntry_reads`), from the empty cache, at the drawing of slots with the
ratio infinity. -/
theorem advantage_line (count : Nat) (bytes : ByteArray) {hears decides : Resolved}
    (heard : Heard count hears) (checked : decides.checked vocabulary false = true)
    (quiet : decides.signature.interface.keys = [])
    (total : table.model.total (verifierWith hears decides) [count, 3] .bool .bytes) :
    (gameWith count hears decides).advantage (fixedWith count hears decides bytes) =
      Pr{let won ← lineWith count hears decides bytes}[won = true] := by
  have reads : (notRejected <$> table.model.runs (verifierWith hears decides) [count, 3]
        (encodeAll L.carrier _ (givenWith bytes))).run' (table.state ∅) =
      lineWith count hears decides bytes := lineEntry_reads table
    table_installed ⊤
    (fun hearing _ => drawWithin_top (lineDraw L 1 1) hearing) purpose 0 hears decides
    [count, 3] repeated.signature.claim repeated.signature.transcript repeated.signature.output
    .bool rfl heard.1 heard.2 (decides_of_checked count checked quiet) (givenWith bytes) ∅
  rw [table.model.sound_eq_unrejected_of_total total]
  refine (Game.search_advantage _ _ _ _ _ (fixedWith count hears decides bytes)).trans ?_
  unfold fixedWith
  erw [simulateQ_pure, StateT.run_pure, pure_bind]
  have claimed : (givenWith bytes).2.1 = false := rfl
  simp only [claimed, inRelation, unrelated, not_false_eq_true, decide_true, Bool.and_true,
    bind_pure_comp]
  have start : table.model.world.initial = table.state ∅ := rfl
  rw [start]
  exact congrArg (fun play : ProbComp Bool => Pr{let won ← play}[won = true]) reads

/-- The cache of the line before any cell is drawn holds no cell. -/
theorem fresh : ∀ line, (∅ : (ByteArray →ₒ Seed 1 1).QueryCache) line = none := fun _ => rfl

/-- The advantage at one round, at a hearer that hears the chunk of the value `0` and then draws
one coin below the size: the chance that the coin from a uniform seed is one at whose transcript
the decision does not reject. -/
theorem advantage_with {hears decides : Resolved} (heard : Heard 1 hears)
    (first : hearingOf 1 hears = .hear (firstHeard (hearingOf 1 hears)))
    (zeroed : firstHeard (hearingOf 1 hears) zero = .coin four fun drawn => .done (heardWith drawn))
    (checked : decides.checked vocabulary false = true)
    (quiet : decides.signature.interface.keys = [])
    (total : table.model.total (verifierWith hears decides) [1, 3] .bool .bytes)
    (accepted : CoinOf L four → Prop)
    (accepts : ∀ drawn,
      meaning L decides [1, 3] [.bool false, heardWith drawn] ≠ exit .reject ↔ accepted drawn) :
    (gameWith 1 hears decides).advantage (fixedWith 1 hears decides proof) =
      Pr{let seed ← $ᵗ (Seed 1 1)}[accepted (cut (seed 0 0))] := by
  refine (advantage_line 1 proof heard checked quiet total).trans ?_
  have proved : given.2.2.1 = proof := rfl
  have hearing : (Interaction.comap Prod.snd
      (chunkInteraction L 0 hears decides [1, 3] .bool)).hearing
        (given.1.data.toList, given.2.1) = hearingOf 1 hears := rfl
  have lineAccepted : ∀ drawn, (Interaction.comap Prod.snd
      (chunkInteraction L 0 hears decides [1, 3] .bool)).accepts
        (given.1.data.toList, given.2.1) (heardWith drawn) () ↔ accepted drawn :=
    fun drawn => accepts drawn
  simp only [lineWith, lineAccepts, taggedRead, proved, proof_parsed, hearing,
    replay_zero _ _ first zeroed, StateT.run_map, Functor.map_map]
  erw [QueryImpl.withCaching_run_none _ (fresh _), uniformSampleImpl_apply, prEvent_map]
  simp only [draw_four, Option.map_some]
  exact congrArg (fun event => Pr{let seed ← $ᵗ (Seed 1 1)}[event seed])
    (funext fun seed => propext ((@decide_eq_true_iff _ (Classical.propDecidable _)).trans
      (lineAccepted _)))

/-! ## The player of the scheme's game -/

/-- The game of soundness of the scheme at one round and the size four. -/
noncomputable abbrev game : Game := gameWith 1 hearer decision

/-- The player of the scheme's game. -/
noncomputable abbrev fixed : game.Player := fixedWith 1 hearer decision proof

-- The scheme's game is at the installation's generated verifier.
example : verifierWith hearer decision = verifierCode := rfl

/-- **The template gives the game**: the theory's template of soundness at the scheme, at one
round and the size four and at every budget, is the game of the generated verifier and the
scheme's relation. -/
theorem plays (budget : Budget) :
    soundness.play table.assembly.deployments table.model (scheme 1 3) none budget =
      some game :=
  soundness_of_generated table.model (scheme 1 3) (Generated.generated 1 3 read) rfl
    (Generated.inputs 1 3 read) budget

/-- The generated verifier is total: the check of totality admits it. -/
theorem verifier_total : table.model.total (verifierWith hearer decision) [1, 3] .bool .bytes :=
  table.model.total_of_stopFree _ [1, 3] .bool .bytes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl (by decide +kernel)

/-- **The player wins with one chance in four.** -/
theorem fixed_advantage : game.advantage fixed = 1 / 4 :=
  (advantage_with (hearer_heard 1) hears_first hears_zero decision_checked decision_keys
    verifier_total _ decision_accepts).trans chance

/-- **The stated bound is attained up to the ratio of a slot**: the player asks nothing, and the
goal's error at no query and one round is its advantage times the ratio of the bias of a slot of
one byte. The size four divides the number of values of a byte, so the slot draws a challenge
uniformly, and the ratio is the slack of the bound there. -/
theorem attained : game.within (fun _ => 0) fixed ∧
    errorAt [1, 3] (fun _ => 0) [] goal.error = some (17 / 16 * game.advantage fixed) := by
  refine ⟨fixed_free 1 hearer decision proof, ?_⟩
  rw [fixed_advantage]
  simp [goal, sizeExpression, errorAt, ratioTerms, NatExpr.eval?]

/-! ## A round at fault -/

/-- The check of a round at fault: where the claim is false, it compares the bytes of the value
said with themselves, where the scheme's compares them with those of the coin. -/
def faultyPasses : Def :=
  { passes with
    body := .mk [.branch .bool .boolean 2 [
      .mk [.compute .bytes (written 1), .compute .bytes (written 2),
        .compute .bool (.function QuodLibrary.Transport.same.key ⟨[], []⟩ [1, 0])] 0,
      .mk [.compute .bool (.boolean true)] 0]] 0 }

/-- The round linked with the check at fault. -/
def faultyRound : ResolvedDescription :=
  .mk round 0 [] [] [(.mk faultyPasses 0 [] [] [] [], [])] [] []

/-- The loop of the rounds at fault. -/
def faultyLoop : ResolvedDescription :=
  .mk repeated 0 [] [] [(.mk holds 0 [] [] [] [], [])] [] [(faultyRound, [])]

/-- The variant of the scheme: the loop of the rounds at fault, with the scheme's relation,
deployment, naturals and goals. -/
def faulty (count top : Nat) : CheckedScheme :=
  ⟨[faultyLoop], relationR, lineDeployment purpose 0 1 1, [count, top], [goal, complete]⟩

-- The check at fault is checked, and the variant is admitted at one and two rounds and the size
-- four.
example : faultyPasses.check = .ok () := by decide +kernel
example : (faulty 1 3).admitted vocabulary assembly.deployments = true := by decide +kernel
example : (faulty 2 3).admitted vocabulary assembly.deployments = true := by decide +kernel

/-- The decision of the loop at fault, as projection gives it. -/
def faultyDecisionCode : Resolved :=
  (faultyLoop.program? vocabulary .decide).get (by decide +kernel)

/-- The decision of the variant, restricted as the scheme's. -/
def faultyDecision : Resolved := faultyDecisionCode.restrict

theorem faultyDecisionCode_projected :
    faultyLoop.program? vocabulary .decide = some faultyDecisionCode :=
  (Option.some_get _).symm

attribute [local irreducible] faultyDecisionCode

theorem faultyDecision_checked : faultyDecision.checked vocabulary false = true := by
  decide +kernel

theorem faultyDecision_keys : faultyDecision.signature.interface.keys = [] := by decide +kernel

/-- The hearer of the loop at fault: the live program of its public verifier, called at the
claim. -/
def faultyHearer : Resolved :=
  (faultyLoop.hearer? vocabulary).get (by decide +kernel)

theorem faultyHearer_found : faultyLoop.hearer? vocabulary = some faultyHearer :=
  (Option.some_get _).symm

attribute [local irreducible] faultyHearer

-- The control: the variant's hearer is not the scheme's. The hearer runs the round's check live,
-- and the variant's check is another.
example : faultyLoop.hearer? vocabulary ≠ repeatedLinked.hearer? vocabulary := by decide +kernel

theorem faultyHearer_checked : faultyHearer.checked vocabulary false = true := by decide +kernel

theorem faultyHearer_stopFree : faultyHearer.stopFree = true := by decide +kernel

theorem faultyHearer_keys :
    faultyHearer.signature.interface.keys ⊆ [Core.coin.key, Core.receive.key] := by
  decide +kernel

theorem faultyHearer_shape :
    faultyHearer.signature.naturals = 2 ∧ faultyHearer.signature.parameters = [.bool] := by
  decide +kernel

/-- A claim reads at the parameters of the variant's hearer. -/
theorem faultyHearer_reads (count : Nat) (stated : El L.carrier .bool) :
    ReadsAll L (groundAll [count, 3] [] [] faultyHearer.signature.parameters)
      [encode L.carrier .bool stated] := by
  rw [faultyHearer_shape.2]
  exact (readsAll_cons L).mpr ⟨reads_encode L _ _, rfl⟩

/-- The variant's hearer is one that the line takes: it is checked, asks only `receive` and
`coin`, and cannot stop. -/
theorem faultyHearer_heard (count : Nat) : Heard count faultyHearer :=
  ⟨fun _ => (Effects.of_checked L false faultyHearer faultyHearer_checked [count, 3] _).mono
      faultyHearer_keys,
    fun stated => endsByVerdict_of_safe
      (meaning_safe L false faultyHearer faultyHearer_checked [count, 3] _
        faultyHearer_shape.1.symm (faultyHearer_reads count stated))
      (meaning_neverStops L faultyHearer faultyHearer_stopFree [count, 3] _)⟩

theorem faulty_heard (count top : Nat) :
    (faulty count top).hearer vocabulary = some faultyHearer := by
  simp only [CheckedScheme.hearer, CheckedScheme.claimStage, faulty, List.getLast?_singleton,
    Option.bind_some, faultyHearer_found]

theorem faulty_decided (count top : Nat) :
    (faulty count top).decision vocabulary = some faultyDecision := by
  simp only [CheckedScheme.decision, CheckedScheme.claimStage, faulty, List.getLast?_singleton,
    Option.bind_some, ResolvedDescription.roleProgram?, faultyDecisionCode_projected,
    Option.map_some, faultyDecision]

/-- The variant's verifier is the wrapper of the line around its hearer and the decision at
fault. -/
theorem faulty_generated (count top : Nat) :
    (faulty count top).verifier vocabulary table.assembly.deployments =
      some (verifierWith faultyHearer faultyDecision) := by
  unfold CheckedScheme.verifier Deployments.verifier
  rw [faulty_heard, faulty_decided]
  simp only [show (faulty count top).deployment = lineDeployment purpose 0 1 1 from rfl]
  rfl

theorem faulty_inputs (count top : Nat) :
    (faulty count top).inputs vocabulary table.assembly.deployments =
      some ⟨.bool, .bytes, .bounded (challengeSize top)⟩ := by
  unfold CheckedScheme.inputs
  rw [faulty_generated count top]
  rfl

/-- The template of soundness at the variant gives the game of its verifier. -/
theorem faulty_plays (count : Nat) (budget : Budget) :
    soundness.play table.assembly.deployments table.model (faulty count 3) none budget =
      some (gameWith count faultyHearer faultyDecision) :=
  soundness_of_generated table.model (faulty count 3) (faulty_generated count 3) rfl
    (faulty_inputs count 3) budget

theorem faulty_total :
    table.model.total (verifierWith faultyHearer faultyDecision) [1, 3] .bool .bytes :=
  table.model.total_of_stopFree _ [1, 3] .bool .bytes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl (by decide +kernel)

/-- The decision at fault accepts the false claim at every coin. -/
theorem faulty_accepts (drawn : CoinOf L four) :
    meaning L faultyDecision [1, 3] [.bool false, heardWith drawn] ≠ exit .reject ↔ True := by
  have accepted : ∀ drawn : CoinOf L four,
      meaning L faultyDecision [1, 3] [.bool false, heardWith drawn] = pure (.tuple []) := by
    rintro ⟨value, below⟩
    rcases value with _ | _ | _ | _ | value
    · kernel_rfl
    · kernel_rfl
    · kernel_rfl
    · kernel_rfl
    · exact absurd below (by rw [challengeSize_eq]; omega)
  exact iff_true_intro (stands_of_value (accepted drawn))

/-- The variant's hearer hears a chunk first. -/
theorem faulty_hears_first :
    hearingOf 1 faultyHearer = .hear (firstHeard (hearingOf 1 faultyHearer)) := by
  kernel_rfl

/-- At the chunk of the value `0`, the variant's hearer draws one coin below the size and ends
with the transcript of the value said and the coin, as the scheme's does. -/
theorem faulty_hears_zero :
    firstHeard (hearingOf 1 faultyHearer) zero =
      .coin four fun drawn => .done (heardWith drawn) := by
  refine drawn_each (by kernel_rfl) fun drawn => ?_
  obtain ⟨value, below⟩ := drawn
  rcases value with _ | _ | _ | _ | value
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact absurd below (by rw [challengeSize_eq]; omega)

/-- **The player wins the variant's game always.** -/
theorem faulty_advantage :
    (gameWith 1 faultyHearer faultyDecision).advantage
      (fixedWith 1 faultyHearer faultyDecision proof) = 1 :=
  (advantage_with (faultyHearer_heard 1) faulty_hears_first faulty_hears_zero
    faultyDecision_checked faultyDecision_keys faulty_total _ faulty_accepts).trans
    ((SampleableType.prEvent_uniformSample_eq_one_iff _).mpr fun _ => trivial)

/-- The statement of the goal of soundness with the scheme's error is false for the variant at a
count of rounds where a player that asks nothing wins its game always and the goal's error at no
query is below one. -/
theorem refuted_of_wins (count : Nat) (bytes : ByteArray) {bound : ENNReal}
    (wins : (gameWith count faultyHearer faultyDecision).advantage
      (fixedWith count faultyHearer faultyDecision bytes) = 1)
    (error : errorAt [count, 3] (fun _ => 0) [] goal.error = some bound) (small : bound < 1) :
    ¬ GoalStatement table.assembly.deployments table.model (faulty count 3)
      ⟨0, Nat.zero_lt_two⟩ := by
  rintro ⟨template, found, all⟩
  have distinct : Property.soundness ≠ Property.completeness := by decide
  have templated : template = soundness := by
    simp [faulty, goal, property, distinct] at found
    exact found.symm
  subst templated
  obtain ⟨played, plays', -, players⟩ := all (fun _ => 0)
  change soundness.play _ _ _ none _ = _ at plays'
  rw [faulty_plays] at plays'
  obtain rfl := Option.some.inj plays'
  obtain ⟨solved, built, -, stated, valued, below⟩ :=
    players (fixedWith count faultyHearer faultyDecision bytes)
      (fixed_free count faultyHearer faultyDecision bytes)
  change List.mapM _ [] = some solved at built
  obtain rfl : [] = solved := Option.some.inj built
  change errorAt [count, 3] (fun _ => 0) [] goal.error = some stated at valued
  rw [error] at valued
  obtain rfl : bound = stated := Option.some.inj valued
  rw [wins] at below
  exact absurd (below.trans_lt small) (lt_irrefl 1)

/-- **The control**: the statement of the goal of soundness with the scheme's error is false for
the variant, at one round and the size four. -/
theorem faulty_refuted :
    ¬ GoalStatement table.assembly.deployments table.model (faulty 1 3) ⟨0, Nat.zero_lt_two⟩ :=
  refuted_of_wins 1 proof faulty_advantage (bound := 17 / 16 * 4⁻¹)
    (by simp [goal, sizeExpression, errorAt, ratioTerms, NatExpr.eval?])
    ((ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp))
      (by simp)) ENNReal.one_ne_top).mp
      (by norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]))

/-! ## Two rounds -/

/-- The transcript of the loop at two rounds, of the value `0` said at each and the two coins
drawn. -/
def heardTwo (first second : CoinOf L four) : Val L.carrier :=
  .tuple [.sequence #[.tuple [.tuple [.nat 0, .nat first.val]],
    .tuple [.tuple [.nat 0, .nat second.val]]]]

/-- The hearing over chunks of the scheme's hearer at the false claim, at two rounds and the size
four. -/
abbrev twoHearing := hearingOf 2 hearer

/-- The hearing of the second round of a hearing, after the chunk of the value `0` and the first
coin. -/
def secondOf {Transcript : Type}
    (hearing : Hearing (List UInt8) (CoinTypeOf vocabulary) (CoinOf L) Transcript)
    (first : CoinOf L four) :=
  firstHeard (afterCoin (firstHeard hearing zero) first)

/-- The scheme's hearer at two rounds hears a chunk first. -/
theorem hears_two_first : twoHearing = .hear (firstHeard twoHearing) := by
  kernel_rfl

/-- At the chunk of the value `0`, the hearer draws the first coin and hears again. -/
theorem hears_two_zero :
    firstHeard twoHearing zero = .coin four fun first => .hear (secondOf twoHearing first) := by
  refine drawn_each (by kernel_rfl) fun first => ?_
  obtain ⟨value, below⟩ := first
  rcases value with _ | _ | _ | _ | value
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact absurd below (by rw [challengeSize_eq]; omega)

/-- At the second chunk of the value `0`, the hearer draws the second coin and ends with the
transcript of the two rounds. -/
theorem hears_two_second (first : CoinOf L four) :
    secondOf twoHearing first zero = .coin four fun second => .done (heardTwo first second) := by
  obtain ⟨value, below⟩ := first
  have small : value < 4 := by
    rw [challengeSize_eq] at below
    omega
  interval_cases value <;>
    refine drawn_each (by kernel_rfl) fun second => ?_ <;>
    obtain ⟨other, beneath⟩ := second <;>
    have little : other < 4 := (by rw [challengeSize_eq] at beneath; omega) <;>
    interval_cases other <;> (show _ = _; kernel_rfl)

/-- The replay of two chunks of the value `0` along a hearing that hears each and draws one coin
below the size after each draws each round's coin from the seed of the cell after that round's
chunk. -/
theorem replay_two {m : Type → Type} [Monad m] [LawfulMonad m]
    (cell : List (List UInt8) → m (Seed 1 1))
    {hearing : Hearing (List UInt8) (CoinTypeOf vocabulary) (CoinOf L) (Val L.carrier)}
    (heard : hearing = .hear (firstHeard hearing))
    (zeroed : firstHeard hearing zero = .coin four fun first => .hear (secondOf hearing first))
    (again : ∀ first, secondOf hearing first zero =
      .coin four fun second => .done (heardTwo first second)) :
    replay (lineDraw L 1 1) cell hearing [] [zero, zero] =
      (do
        let first ← cell [zero]
        let second ← cell [zero, zero]
        pure (some ([.heard zero, .coin four (cut (first 0 0)), .heard zero,
            .coin four (cut (second 0 0))], heardTwo (cut (first 0 0)) (cut (second 0 0))))) := by
  rw [heard]
  simp only [replay, settle, pure_bind, List.nil_append, zeroed, map_eq_bind_pure_comp,
    bind_assoc]
  refine bind_congr fun first => ?_
  simp only [Function.comp_apply, pure_bind, Hearing.blockFrom, draw_four, again,
    List.singleton_append, bind_assoc]
  refine bind_congr fun second => ?_
  simp

/-- The proof of two chunks, each the value `0`, in the frames that the reader parses. -/
def proofTwo : ByteArray := ⟨#[1, 0, 1, 0]⟩

theorem proofTwo_parsed : chunkFrames.parse proofTwo.data.toList = some [zero, zero] := by
  decide

/-- The line asks different cells after one chunk and after two, since it writes its cells
injectively. -/
theorem cells_apart (root : ByteArray) (naturals : List Nat)
    (input : List UInt8 × El L.carrier .bool) :
    taggedLine L root 0 naturals .bool (input, [zero]) ≠
      taggedLine L root 0 naturals .bool (input, [zero, zero]) := fun same => by
  simpa using taggedLine_injective L root 0 naturals .bool Soundness.written same

/-- The advantage at two rounds, at a hearer that hears the chunk of the value `0` and then draws
one coin below the size, twice: the chance that the coins from two uniform seeds are ones at whose
transcript the decision does not reject. The two cells differ, since the line writes its cells
injectively, so the second is drawn fresh. -/
theorem advantage_two {hears decides : Resolved} (heard : Heard 2 hears)
    (first : hearingOf 2 hears = .hear (firstHeard (hearingOf 2 hears)))
    (zeroed : firstHeard (hearingOf 2 hears) zero =
      .coin four fun drawn => .hear (secondOf (hearingOf 2 hears) drawn))
    (again : ∀ drawn, secondOf (hearingOf 2 hears) drawn zero =
      .coin four fun second => .done (heardTwo drawn second))
    (checked : decides.checked vocabulary false = true)
    (quiet : decides.signature.interface.keys = [])
    (total : table.model.total (verifierWith hears decides) [2, 3] .bool .bytes)
    (accepted : CoinOf L four → CoinOf L four → Prop)
    (accepts : ∀ first second, meaning L decides [2, 3] [.bool false, heardTwo first second] ≠
      exit .reject ↔ accepted first second) :
    (gameWith 2 hears decides).advantage (fixedWith 2 hears decides proofTwo) =
      Pr{let first ← $ᵗ (Seed 1 1); let second ← $ᵗ (Seed 1 1)}[
        accepted (cut (first 0 0)) (cut (second 0 0))] := by
  refine (advantage_line 2 proofTwo heard checked quiet total).trans ?_
  have proved : (givenWith proofTwo).2.2.1 = proofTwo := rfl
  have hearing : (Interaction.comap Prod.snd
      (chunkInteraction L 0 hears decides [2, 3] .bool)).hearing
        ((givenWith proofTwo).1.data.toList, (givenWith proofTwo).2.1) = hearingOf 2 hears := rfl
  have lineAccepted : ∀ first second, (Interaction.comap Prod.snd
      (chunkInteraction L 0 hears decides [2, 3] .bool)).accepts
        ((givenWith proofTwo).1.data.toList, (givenWith proofTwo).2.1) (heardTwo first second) ()
          ↔ accepted first second :=
    fun first second => accepts first second
  simp only [lineWith, lineAccepts, taggedRead, proved, proofTwo_parsed, hearing,
    replay_two _ first zeroed again,
    StateT.run_bind, Functor.map_map, randomOracle.run_eq, fresh, bind_assoc, pure_bind,
    QueryCache.cacheQuery_of_ne _ _ (cells_apart _ _ _).symm, StateT.run_pure]
  simp only [prEvent_norm]
  refine congrArg prEvent (bind_congr fun first => congrArg (· <$> _) (funext fun second =>
    propext ((@decide_eq_true_iff _ (Classical.propDecidable _)).trans (lineAccepted _ _))))

/-! ## The scheme's game at two rounds -/

/-- The game of soundness of the scheme at two rounds and the size four. -/
noncomputable abbrev gameTwo : Game := gameWith 2 hearer decision

/-- The player of the scheme's game at two rounds: it says `0` at both. -/
noncomputable abbrev fixedTwo : gameTwo.Player := fixedWith 2 hearer decision proofTwo

/-- The template gives the game at two rounds. -/
theorem plays_two (budget : Budget) :
    soundness.play table.assembly.deployments table.model (scheme 2 3) none budget =
      some gameTwo :=
  soundness_of_generated table.model (scheme 2 3) (Generated.generated 2 3 read) rfl
    (Generated.inputs 2 3 read) budget

/-- The generated verifier is total at two rounds. -/
theorem verifier_total_two :
    table.model.total (verifierWith hearer decision) [2, 3] .bool .bytes :=
  table.model.total_of_stopFree _ [2, 3] .bool .bytes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl (by decide +kernel)

/-- The decision of the scheme at the false claim, at two rounds and the size four, accepts the
transcript of the value `0` said at both exactly where a coin is `0`. -/
theorem decision_accepts_two (first second : CoinOf L four) :
    meaning L decision [2, 3] [.bool false, heardTwo first second] ≠ exit .reject ↔
      first.val = 0 ∨ second.val = 0 := by
  obtain ⟨value, below⟩ := first
  obtain ⟨other, beneath⟩ := second
  have small : value < 4 ∧ other < 4 := by
    rw [challengeSize_eq] at below beneath
    omega
  obtain ⟨small, little⟩ := small
  interval_cases value <;> interval_cases other <;>
    first
    | exact iff_of_true (stands_of_value (value := .tuple []) (by show _ = _; kernel_rfl))
        (.inl rfl)
    | exact iff_of_true (stands_of_value (value := .tuple []) (by show _ = _; kernel_rfl))
        (.inr rfl)
    | exact iff_of_false (rejects_of_exitAt (by show _ = _; kernel_rfl)) (by simp)

/-- The coin from a uniform seed is not `0` with three chances in four. -/
theorem miss : Pr{let seed ← $ᵗ (Seed 1 1)}[¬ (cut (seed 0 0)).val = 0] = 3 / 4 := by
  rw [SampleableType.prEvent_uniformSample]
  have others : (Finset.univ.filter fun seed : Seed 1 1 => ¬ (cut (seed 0 0)).val = 0).card =
      192 := by decide +kernel
  have seeds : Fintype.card (Seed 1 1) = 256 := by simp
  rw [others, seeds, ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

/-- **The player wins the scheme's game at two rounds with seven chances in sixteen**: each
round's coin comes from its own cell, and it loses where neither is `0`. -/
theorem fixed_advantage_two : gameTwo.advantage fixedTwo = 7 / 16 := by
  rw [advantage_two (hearer_heard 2) hears_two_first hears_two_zero hears_two_second
    decision_checked decision_keys verifier_total_two _ decision_accepts_two]
  have whole := prEvent_add_prEvent_not_eq_prEvent_true
    (do let first ← $ᵗ (Seed 1 1); let second ← $ᵗ (Seed 1 1); pure (first, second))
    fun both => (cut (both.1 0 0)).val = 0 ∨ (cut (both.2 0 0)).val = 0
  simp only [prEvent_norm, not_or, prEvent_bind_bind_and, miss, OracleComp.prEvent_bind_const,
    prEvent_true_eq_one] at whole
  have neither : (3 / 4 : ENNReal) * (3 / 4) = 9 / 16 := by
    simp only [div_eq_mul_inv]
    rw [mul_mul_mul_comm, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  have seven : (7 / 16 : ENNReal) + 9 / 16 = 1 := by
    rw [ENNReal.div_add_div_same, ENNReal.div_eq_one_iff (by norm_num) (by norm_num)]
    norm_num
  rw [neither] at whole
  exact (ENNReal.add_left_inj (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp
    (whole.trans seven.symm)

/-- The goal's error at no query, at two rounds and the size four: at each round a chance in
four times the ratio of a slot. -/
theorem error_two :
    errorAt [2, 3] (fun _ => 0) [] goal.error = some (2 * (17 / 16 * (1 / 4))) := by
  simp [goal, sizeExpression, errorAt, ratioTerms, NatExpr.eval?]

/-- That error is a number. -/
theorem error_two_finite : (2 * (17 / 16 * (1 / 4)) : ENNReal) ≠ ⊤ :=
  ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp))
    (ENNReal.div_ne_top (by simp) (by simp)))

/-- **The bound holds with room at two rounds**: the player asks nothing, and its advantage is
below the goal's error at no query. -/
theorem bounded_two : gameTwo.within (fun _ => 0) fixedTwo ∧
    errorAt [2, 3] (fun _ => 0) [] goal.error = some (2 * (17 / 16 * (1 / 4))) ∧
    gameTwo.advantage fixedTwo < 2 * (17 / 16 * (1 / 4)) := by
  refine ⟨fixed_free 2 hearer decision proofTwo, error_two, ?_⟩
  rw [fixed_advantage_two]
  exact (ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by simp) (by simp)) error_two_finite).mp
    (by norm_num [ENNReal.toReal_mul, ENNReal.toReal_div])

/-! ## A round at fault, at two rounds -/

/-- The variant's verifier is total at two rounds. -/
theorem faulty_total_two :
    table.model.total (verifierWith faultyHearer faultyDecision) [2, 3] .bool .bytes :=
  table.model.total_of_stopFree _ [2, 3] .bool .bytes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl (by decide +kernel)

/-- The decision at fault accepts the false claim at two rounds at every pair of coins. -/
theorem faulty_accepts_two (first second : CoinOf L four) :
    meaning L faultyDecision [2, 3] [.bool false, heardTwo first second] ≠ exit .reject ↔
      True := by
  refine iff_true_intro (stands_of_value (value := .tuple []) ?_)
  obtain ⟨value, below⟩ := first
  obtain ⟨other, beneath⟩ := second
  have small : value < 4 ∧ other < 4 := by
    rw [challengeSize_eq] at below beneath
    omega
  obtain ⟨small, little⟩ := small
  interval_cases value <;> interval_cases other <;> (show _ = _; kernel_rfl)

/-- The variant's hearer at two rounds hears a chunk first. -/
theorem faulty_hears_two_first :
    hearingOf 2 faultyHearer = .hear (firstHeard (hearingOf 2 faultyHearer)) := by
  kernel_rfl

/-- At the chunk of the value `0`, the variant's hearer draws the first coin and hears again. -/
theorem faulty_hears_two_zero :
    firstHeard (hearingOf 2 faultyHearer) zero =
      .coin four fun first => .hear (secondOf (hearingOf 2 faultyHearer) first) := by
  refine drawn_each (by kernel_rfl) fun first => ?_
  obtain ⟨value, below⟩ := first
  rcases value with _ | _ | _ | _ | value
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · exact absurd below (by rw [challengeSize_eq]; omega)

/-- At the second chunk of the value `0`, the variant's hearer draws the second coin and ends with
the transcript of the two rounds, as the scheme's does. -/
theorem faulty_hears_two_second (first : CoinOf L four) :
    secondOf (hearingOf 2 faultyHearer) first zero =
      .coin four fun second => .done (heardTwo first second) := by
  obtain ⟨value, below⟩ := first
  have small : value < 4 := by
    rw [challengeSize_eq] at below
    omega
  interval_cases value <;>
    refine drawn_each (by kernel_rfl) fun second => ?_ <;>
    obtain ⟨other, beneath⟩ := second <;>
    have little : other < 4 := (by rw [challengeSize_eq] at beneath; omega) <;>
    interval_cases other <;> (show _ = _; kernel_rfl)

/-- **The player that says `0` at both rounds wins the variant's game always.** -/
theorem faulty_advantage_two :
    (gameWith 2 faultyHearer faultyDecision).advantage
      (fixedWith 2 faultyHearer faultyDecision proofTwo) = 1 := by
  rw [advantage_two (faultyHearer_heard 2) faulty_hears_two_first faulty_hears_two_zero
    faulty_hears_two_second faultyDecision_checked faultyDecision_keys faulty_total_two _
    faulty_accepts_two]
  simp only [OracleComp.prEvent_bind_const, prEvent_true_eq_one]

/-- **The control at two rounds**: the statement of the goal of soundness with the scheme's error
is false for the variant at two rounds and the size four. -/
theorem faulty_refuted_two :
    ¬ GoalStatement table.assembly.deployments table.model (faulty 2 3) ⟨0, Nat.zero_lt_two⟩ :=
  refuted_of_wins 2 proofTwo faulty_advantage_two error_two
    ((ENNReal.toReal_lt_toReal error_two_finite ENNReal.one_ne_top).mp
      (by norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]))

end QuodSchemesTests.RepeatedRound.Player
