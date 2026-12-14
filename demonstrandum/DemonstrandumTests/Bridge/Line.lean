module

import Demonstrandum.Bridge.Line
import Demonstrandum.Bridge.Chunks
import Demonstrandum.Bridge.Services
import Demonstrandum.Bridge.RandomOracle
import Demonstrandum.Theory.Interaction.Drawing
import DemonstrandumTests.Support.Unwritten
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! The bound of a verifier on hashed lines, with nothing left free. The installation is one
random function from bytes to a bit. The protocol hears a chunk and then says a bit, and
accepts where the chunk names the bit, so a claim that does not hold is accepted with one
half. The line is the frames of a root, the claim and the chunks heard. A verifier written
over the model's world asks the random function at that line; it is the verifier of the line
at every input and every cache, and so it has the bound. A player that asks nothing attains
the bound. Then the theory's side of that equation for a reader of the bytes of a proof. -/

namespace DemonstrandumTests.Bridge.Line

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-! ## The installation: one random function from bytes to a bit -/

def hash : OperationDecl := ⟨.declared key% "hash", ⟨0, []⟩, [.bytes], .bounded (.literal 2)⟩
def vocabulary : Vocabulary := ⟨[], [], [hash], []⟩
def unit : UnitData := ⟨⟨key% "hash", 1⟩, vocabulary, vocabulary⟩

def library : Library vocabulary where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [⟨unit, (), []⟩]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

abbrev I := library.interpretation

def sampling : Sampling I :=
  ⟨fun _ h => absurd h (by simp [Vocabulary.coinType, Vocabulary.type?, vocabulary])⟩

def port : Ideal.Port I [hash.key] ByteArray (Fin 2) where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key hash d ns ts admitted rfl inside
    subst d
    exact ⟨(show ByteArray × Unit from args).1, rfl⟩

def table : OracleTable vocabulary ByteArray (Fin 2) :=
  ⟨library, sampling, key% "cache", key% "hash.queries",
    [⟨unit.name, hash.key, key% "identity"⟩], port⟩

theorem installed : table.assembly.valid = true := rfl

def asks (line : ByteArray) : Operation table.model.interpretation :=
  ⟨hash, [], [], rfl, (line, ())⟩

example (line : ByteArray) : within table.model.serviceKeys (asks line) = true := rfl

/-! ## The protocol: a chunk is heard, a bit is said, and the chunk must name the bit -/

abbrev Chunk := List UInt8
abbrev Bit (_ : Unit) : Type := Fin 2

/-- The chunk that names a bit. -/
def named (bit : Fin 2) : Chunk := [if bit = 1 then 1 else 0]

theorem named_injective : Function.Injective named := by decide

/-- A claim is a chunk, and only the empty claim holds. A chunk is heard before the bit is
said, and it is accepted where it names the bit. -/
def guess : Interaction Chunk Unit Bit Chunk (Chunk × Fin 2) Unit where
  hearing := fun _ => .hear fun chunk => .coin () fun bit => .done (chunk, bit)
  accepts := fun _ transcript _ => transcript.1 = named transcript.2

def holds (claim : Chunk) (path : Path Chunk Unit Bit) (_ : Unit) : Prop :=
  claim = [] ∨ ∃ bit, path = [.heard (named bit), .coin () bit]

theorem oneBlock (claim : Chunk) : (guess.hearing claim).blocksAtMost 1 := fun _ _ => trivial

noncomputable def sound :
    RoundByRound guess (fun claim (_ : Unit) => claim = []) (fun _ (_ : Unit) => True)
      (Backward.unit Chunk Unit Bit Chunk) (fun _ _ => (1 : ENNReal) / 2) where
  holds := holds
  start := fun _ _ held => ⟨(), rfl, held.resolve_right fun ⟨_, empty⟩ => by simp at empty⟩
  heard := fun _ path message _ held => ⟨(), rfl, .inl (held.resolve_right fun ⟨bit, last⟩ => by
    have := (List.append_inj' (s₂ := ([.heard (named bit)] : Path Chunk Unit Bit)) last rfl).2
    simp at this)⟩
  finish := fun claim path transcript _ _ found accepted _ => ⟨(), rfl, .inr ⟨transcript.2, by
    rcases path with _ | ⟨⟨chunk⟩ | ⟨⟨⟩, bit⟩, _ | ⟨⟨chunk'⟩ | ⟨⟨⟩, bit'⟩, _ | ⟨step, rest⟩⟩⟩
    all_goals simp [guess, Hearing.advance] at found
    subst found
    rw [show chunk = named bit' from accepted]⟩⟩
  bound := fun claim path hearing found coin => by
    rcases path with _ | ⟨⟨chunk⟩ | ⟨⟨⟩, bit⟩, _ | ⟨⟨chunk'⟩ | ⟨⟨⟩, bit'⟩, _ | ⟨step, rest⟩⟩⟩
    all_goals simp [guess, Hearing.advance] at found
    all_goals subst found
    all_goals simp [Hearing.atCoin] at coin
    have shape : Hearing.block (Coin := Bit) (Hearing.coin () fun bit =>
          (Hearing.done (chunk, bit) : Hearing Chunk Unit Bit (Chunk × Fin 2))) =
        (fun bit => ([Path.Step.coin () bit], Hearing.done (chunk, bit))) <$> ($ᵗ (Fin 2)) := by
      simp [Hearing.block]
    rw [shape, prEvent_map]
    by_cases one : claim ≠ [] ∧ ∃ bit, chunk = named bit
    · obtain ⟨-, target, rfl⟩ := one
      calc _ ≤ Pr{let bit ← $ᵗ (Fin 2)}[bit = target] := prEvent_mono _ _ _ fun bit event => by
            obtain ⟨candidate, after, fresh⟩ := event
            rcases after with held | ⟨other, same⟩
            · exact absurd ⟨(), Backward.unit_along _ _ _ _, Or.inl held⟩ fresh
            · simp only [List.cons_append, List.nil_append, List.cons.injEq, Path.Step.heard.injEq,
                Path.Step.coin.injEq, heq_eq_eq, true_and, and_true] at same
              exact same.2 ▸ (named_injective same.1).symm ▸ rfl
        _ = _ := by rw [SampleableType.prEvent_uniformSample_eq_singleton]; simp
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun bit event => one ?_) zero_le
      obtain ⟨candidate, after, fresh⟩ := event
      rcases after with held | ⟨other, same⟩
      · exact absurd ⟨(), Backward.unit_along _ _ _ _, Or.inl held⟩ fresh
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, Path.Step.heard.injEq,
          Path.Step.coin.injEq, heq_eq_eq, true_and, and_true] at same
        exact ⟨fun empty => fresh ⟨(), Backward.unit_along _ _ _ _, Or.inl empty⟩, other, same.1⟩

/-! ## The verifier in the model's world -/

/-- The line of a claim and the chunks heard, under one root, as the bytes that are asked. -/
def line (key : Chunk × List Chunk) : ByteArray :=
  ⟨(framedLine chunkFrames chunkFrames chunkFrames (([7] : Chunk), key)).toArray⟩

theorem line_injective : Function.Injective line := fun key key' same =>
  framedLine_injective_at chunkFrames chunkFrames chunkFrames [7] (by
    simpa [line] using congrArg (fun bytes : ByteArray => bytes.data.toList) same)

/-- The model's world answers the random function from its cache and keeps the rest of its
state. -/
theorem world_hash (bytes : ByteArray) (cache : (ByteArray →ₒ Fin 2).QueryCache) :
    (table.model.world.handler ⟨asks bytes, rfl⟩).run (table.state cache) =
      (fun result => (result.1, table.state result.2)) <$>
        ((ByteArray →ₒ Fin 2).randomOracle bytes).run cache := by
  let ref : Ideal.Reference table.service.install table.model.ideals := .here []
  refine (Assembly.service_step installed ref _ rfl rfl [] []
    (table.service.install.single cache)).trans ?_
  refine congrArg (_ <$> ·) ((port.answer ⟨asks bytes, rfl⟩ cache).trans ?_)
  exact id_map _

/-- A verifier written over the model's world: it asks the random function once, at the line
of the claim and the chunk, and wins where the chunk names the bit and the claim does not
hold. -/
noncomputable def check (input : Chunk × Chunk) : StateT table.model.world.State ProbComp Bool :=
  (fun bit : Fin 2 => decide (input.2 = named bit) && decide (¬ input.1 = [])) <$>
    table.model.world.handler ⟨asks (line (input.1, [input.2])), rfl⟩

theorem run'_map {σ α β : Type} (f : α → β) (x : StateT σ ProbComp α) (state : σ) :
    (f <$> x).run' state = (fun result : α × σ => f result.1) <$> x.run state := by
  simp [StateT.run'_eq]

theorem replay_guess {m : Type → Type} [Monad m] [LawfulMonad m] (cell : List Chunk → m (Fin 2))
    (claim chunk : Chunk) :
    replay (Drawing.oneCoin (Fin 2)).draw cell (guess.hearing claim) [] [chunk] =
      (fun bit => some ([.heard chunk, .coin () bit], (chunk, bit))) <$> cell [chunk] := by
  simp [replay, settle, guess, Hearing.blockFrom, Drawing.oneCoin]

/-- The verifier of the line asks the random function once, at the line of the claim and the
chunk. -/
theorem score_guess (claim chunk : Chunk)
    (cache : (ByteArray →ₒ (Drawing.oneCoin (Fin 2)).Seed).QueryCache) :
    lineScore guess (Drawing.oneCoin (Fin 2)) line (fun claim => claim = [])
        (claim, some [chunk]) cache =
      (fun drawn : Fin 2 × (ByteArray →ₒ Fin 2).QueryCache =>
          decide (chunk = named drawn.1) && decide (¬ claim = [])) <$>
        ((ByteArray →ₒ Fin 2).randomOracle (line (claim, [chunk]))).run cache := by
  refine Eq.trans (congrArg (fun run : StateT _ ProbComp _ =>
    lineOutcome guess.accepts (fun claim => claim = []) claim <$> run.run cache)
    (replay_guess _ claim chunk)) ?_
  refine Eq.trans (congrArg (lineOutcome guess.accepts (fun claim => claim = []) claim <$> ·)
    (StateT.run_map _ _ _)) ((Functor.map_map _ _ _).trans ?_)
  refine congrArg (· <$> _) (funext fun drawn => ?_)
  rw [Bool.eq_iff_iff]
  simp only [lineOutcome, Bool.and_eq_true, decide_eq_true_eq]
  exact Iff.rfl

theorem same (input : Chunk × Chunk)
    (cache : (ByteArray →ₒ (Drawing.oneCoin (Fin 2)).Seed).QueryCache) :
    (check input).run' (table.state cache) =
      lineScore guess (Drawing.oneCoin (Fin 2)) line (fun claim => claim = [])
        (input.1, some [input.2]) cache := by
  obtain ⟨claim, chunk⟩ := input
  rw [score_guess]
  refine (run'_map _ _ _).trans ?_
  exact (congrArg (_ <$> ·) (world_hash _ cache)).trans (Functor.map_map _ _ _)

/-- The bound of the verifier: a player that asks a number of lines wins with at most that
number and one, over two. -/
theorem bounded : (table.model.search check).bounded fun budget =>
    ((budget (key% "hash.queries") + 1 : Nat) : ENNReal) * (1 * (1 / 2)) :=
  table.line_bound guess (fun claim => claim = []) sound 1 oneBlock (1 / 2) (fun _ _ => le_rfl)
    (Drawing.oneCoin (Fin 2)) line line_injective installed
    (fun input : Chunk × Chunk => (input.1, some [input.2])) check same

/-- A player that asks nothing and names the bit zero under a claim that does not hold. -/
noncomputable def fixed : (table.model.search check).Player := fun _ => pure ([1], named 0)

theorem fixed_free : (table.model.search check).within (fun _ => 0) fixed :=
  fun _ _ _ => isQueryBoundP_pure _ _ _

/-- It wins with one half, which is the bound at no query. -/
theorem attained : (table.model.search check).advantage fixed = 1 / 2 := by
  refine (Game.search_advantage _ _ _ _ _ fixed).trans ?_
  unfold fixed
  erw [simulateQ_pure, StateT.run_pure, pure_bind]
  have start : table.model.world.initial = table.state ∅ := rfl
  rw [start]
  refine (congrArg (fun play : ProbComp Bool => Pr{let won ← play}[won = true])
    (same ([1], named 0) ∅)).trans ?_
  rw [score_guess, prEvent_map]
  have fresh : (∅ : (ByteArray →ₒ Fin 2).QueryCache) (line ([1], [named 0])) = none := rfl
  erw [QueryImpl.withCaching_run_none _ fresh, uniformSampleImpl_apply, prEvent_map]
  calc _ = Pr{let bit ← $ᵗ (Fin 2)}[bit = 0] := by
        refine congrArg (fun event : Fin 2 → Prop => Pr{let bit ← $ᵗ (Fin 2)}[event bit])
          (funext fun bit => ?_)
        simp [named_injective.eq_iff, eq_comm]
    _ = _ := by rw [SampleableType.prEvent_uniformSample_eq_singleton]; simp

/-! ## A reader of the bytes of a proof -/

/-- A claim and one chunk, accepted where the claim holds. -/
def read : Interaction (List UInt8) Nat (fun bound => Fin (bound + 1)) Bool (List UInt8) Unit where
  hearing := fun _ => .coin 1 fun _ => .hear fun chunk => .done chunk
  accepts := fun claim _ _ => claim = true

/-- The line of a claim and chunks under a root: each a chunk by its length. -/
def under (root : List UInt8) (key : Bool × List (List UInt8)) : List UInt8 :=
  framedLine chunkFrames chunkFrames chunkFrames (root, [if key.1 then 1 else 0], key.2)

-- A reader of chunks behind the guard, asking the random function at the framed line of
-- what it has read, is the verifier of the line at the parsed proof.
example (drawing : Drawing Nat fun bound => Fin (bound + 1)) (root : List UInt8) (claim : Bool)
    (bytes : List UInt8)
    (cache : (List UInt8 →ₒ drawing.Seed).QueryCache) :
    lineOutcome read.accepts (fun claim => claim = true) claim <$>
        (chunkFrames.guarded drawing.draw
          (fun before => (List UInt8 →ₒ drawing.Seed).randomOracle (under root (claim, before)))
          (read.hearing claim) bytes).run cache =
      lineScore read drawing (under root) (fun claim => claim = true)
        (claim, chunkFrames.parse bytes) cache :=
  chunkFrames.guarded_score read drawing (under root) _ claim bytes cache

end DemonstrandumTests.Bridge.Line
