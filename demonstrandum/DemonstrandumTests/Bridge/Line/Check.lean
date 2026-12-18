module

import Demonstrandum.Bridge.Line.Check
import Demonstrandum.Bridge.Goal.Deployed
import Demonstrandum.Bridge.Line.Chunks
import Demonstrandum.Bridge.World.Assembly
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Bridge.Program.Verdict
import Demonstrandum.Bridge.World.Services
import Demonstrandum.Bridge.World.RandomOracle
import Demonstrandum.Semantics.Branch
import Demonstrandum.Semantics.Steps
import Demonstrandum.Theory.Interaction.Drawing
import DemonstrandumTests.Support.Unwritten
import DemonstrandumTests.Support.Fixed
import Quod.Datum.Equality
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! The bound of a verifier on hashed lines, with nothing left free, twice.

The installation is one random function from bytes to a bit. The protocol hears a chunk and
then says a bit, and accepts where the chunk names the bit, so a claim that does not hold is
accepted with one half. The line is the frames of a root, the claim and the chunks heard.

First a verifier written over the model's world: it is the verifier of the line at every
input and every cache, so it has the bound, and a player that asks nothing attains the bound.

Then a scheme whose verifier is code. The interpreter's run of that code, from the state of
a cache, does not reject exactly where the verifier of the line accepts, and the statement of
the scheme's goal of soundness follows with no hypothesis, at the model and at the assembly
of the table, by the deployed route at the trivial provider, whose transfer is proved. The
verifier is a straight line of code and its line is the meaning of
one function: it exercises every hypothesis of the theorem from a verifier's run to a goal's
statement, and it is no verifier that reads frames under a package. The same code with a stop
in place of its first rejection does not have the equation: a stop is no rejection, and the
verifier of the line gives nothing there.

The verdict of a stop: the game of soundness counts a stop for no one, and the game in which
the verifier does not reject a false claim counts it for the player. A player that gives a
false claim and a proof at which the code with a stop stops wins the second game always and
the first never, so that code is not total. The verifier of the scheme ends every run with a
verdict, so it is total, and the bound of its game of soundness is a bound of the other game.
The check of totality admits the verifier of the scheme, which is total by the law of code that
cannot stop, and refuses the code with a stop.

Last the theory's side of the equation for a reader of the bytes of a proof. -/

namespace DemonstrandumTests.Bridge.Line.Check

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-! ## The installation: one random function from bytes to a bit, and the functions of the
scheme's code -/

abbrev Chunk := List UInt8

/-- The line of a claim and the chunks heard, under one root, as the bytes that are asked. -/
def line (key : Chunk × List Chunk) : ByteArray :=
  ⟨(framedLine chunkFrames chunkFrames chunkFrames (([7] : Chunk), key)).toArray⟩

theorem line_injective : Function.Injective line := fun key key' same =>
  framedLine_injective_at chunkFrames chunkFrames chunkFrames [7] (by
    simpa [line] using congrArg (fun bytes : ByteArray => bytes.data.toList) same)

/-- The chunk that names a bit. -/
def named (bit : Bool) : Chunk := [if bit then 1 else 0]

theorem named_injective : Function.Injective named := by decide

/-! ## The datum -/

def bit : Ty := .bool
def unit : Ty := .tuple []
def noStatics : StaticArgs := ⟨[], []⟩
def function (key : Key) (parameters : List Ty) (result : Ty) : FunctionDecl :=
  ⟨key, ⟨0, []⟩, parameters, result, false, false⟩

def lineOf : FunctionDecl := function key% "guess.line" [.bytes, .bytes] .bytes
def isEmpty : FunctionDecl := function key% "guess.holds" [.bytes] .bool
def names : FunctionDecl := function key% "guess.names" [.bytes, bit] .bool
def formed : FunctionDecl := function key% "guess.formed" [.bytes] .bool
def hash : OperationDecl := ⟨.declared key% "hash", ⟨0, []⟩, [.bytes], bit⟩

def vocabulary : Vocabulary := ⟨[], [lineOf, isEmpty, names, formed], [hash], []⟩

def reject : Body := .mk [.exit .reject, .compute unit (.tuple [])] 0
def accept : Body := .mk [.compute unit (.tuple [])] 0

/-- The verifier, of the tag, the claim and a proof, all bytes. -/
def verify : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bytes, .bytes, .bytes], unit, [hash.key]⟩
  body := .mk [
    .compute .bool (.function formed.key noStatics [0]),
    .branch unit .boolean 0 [reject, accept],
    .compute .bytes (.function lineOf.key noStatics [3, 2]),
    .op bit hash.key noStatics [0],
    .compute .bool (.function names.key noStatics [4, 0]),
    .branch unit .boolean 0 [reject, accept]] 0

def prove : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bytes, .bytes, unit], .bytes, ⟨[], []⟩⟩
  body := .mk [.compute .bytes (.bytes ByteArray.empty)] 0

def relation : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bytes, unit], .bool, ⟨[], []⟩⟩
  body := .mk [.compute .bool (.function isEmpty.key noStatics [1])] 0

def linkedVerify : Resolved := .mk verify 0 [] [] [] []
def linkedProve : Resolved := .mk prove 0 [] [] [] []
def linkedRelation : Resolved := .mk relation 0 [] [] [] []

def queries : Key := key% "hash.queries"

def goal : Goal Resolved where
  property := Property.soundness
  construction := none
  reductions := []
  error := .mul (.add (.count queries) (.ratio (.literal 1) (.literal 1)))
    (.ratio (.literal 1) (.literal 2))

def scheme : CheckedScheme := fixedScheme vocabulary .bytes linkedRelation [] [goal]

/-- The registry of the tests at the verifier and the prover written by hand: the registry of
deployments of the assembly of the table below, whose units supply the reader of the tests. -/
def deployments : Deployments := fixedDeployments linkedVerify linkedProve

example : verify.check = .ok () := by decide +kernel
example : relation.check = .ok () := by decide +kernel
example : prove.check = .ok () := by decide +kernel
example : scheme.admitted vocabulary deployments = true := by decide +kernel
theorem inputs : scheme.inputs vocabulary deployments = some ⟨.bytes, .bytes, .tuple []⟩ := by
  decide +kernel
theorem generated : scheme.verifier vocabulary deployments = some linkedVerify := by
  decide +kernel

/-! ## The meanings -/

def lineB (claim proof : ByteArray) : ByteArray := line (claim.data.toList, [proof.data.toList])
def holdsB (claim : ByteArray) : Bool := decide (claim.data.toList = [])
def namesB (proof : ByteArray) (bit : Bool) : Bool := decide (proof.data.toList = named bit)
def formedB (proof : ByteArray) : Bool := decide (proof.size ≤ 1)

def declarations : UnitData := ⟨⟨key% "guess", 1⟩, vocabulary, vocabulary⟩

def carrier : Carriers := fun _ => Unit

/-- The unit of the tests: its functions, and the reader of the tests at the verifier and the
prover written by hand. -/
def entry : UnitSpec carrier where
  declarations := declarations
  deploymentReaders := [fixedReader linkedVerify linkedProve]
  functions :=
    ((.total fun _ (claim, proof, ()) => lineB claim proof : FunctionMeaning carrier lineOf),
     (.total fun _ (claim, ()) => holdsB claim : FunctionMeaning carrier isEmpty),
     (.total fun _ (proof, bit, ()) => namesB proof bit : FunctionMeaning carrier names),
     (.total fun _ (proof, ()) => formedB proof : FunctionMeaning carrier formed), ())

def library : Library vocabulary where
  checked := rfl
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  units := [entry]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

abbrev I := library.interpretation

def sampling : Sampling I :=
  ⟨fun _ h => absurd h (by simp [Vocabulary.coinType, Vocabulary.type?, vocabulary])⟩

def port : Ideal.Port I [hash.key] ByteArray Bool where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key hash d ns ts admitted rfl inside
    subst d
    exact ⟨(show ByteArray × Unit from args).1, rfl⟩

def table : OracleTable vocabulary ByteArray Bool :=
  ⟨library, sampling, key% "cache", queries, [⟨declarations.name, hash.key, key% "identity"⟩], port⟩

theorem installed : table.assembly.valid = true := rfl

example : table.assembly.deployments = deployments := rfl

def asks (line : ByteArray) : Operation I := ⟨hash, [], [], rfl, (line, ())⟩

/-! ## The protocol: a chunk is heard, a bit is said, and the chunk must name the bit -/

abbrev Bit (_ : Unit) : Type := Bool

/-- A claim is a chunk, and only the empty claim holds. A chunk is heard before the bit is
said, and it is accepted where it names the bit. -/
def guess : Interaction Chunk Unit Bit Chunk (Chunk × Bool) Unit where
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
          (Hearing.done (chunk, bit) : Hearing Chunk Unit Bit (Chunk × Bool))) =
        (fun bit => ([Path.Step.coin () bit], Hearing.done (chunk, bit))) <$> ($ᵗ (Bool)) := by
      simp [Hearing.block]
    rw [shape, prEvent_map]
    by_cases one : claim ≠ [] ∧ ∃ bit, chunk = named bit
    · obtain ⟨-, target, rfl⟩ := one
      calc _ ≤ Pr{let bit ← $ᵗ (Bool)}[bit = target] := prEvent_mono _ _ _ fun bit event => by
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

/-- The model's world answers the random function from its cache and keeps the rest of its
state. -/
theorem world_hash (bytes : ByteArray) (cache : (ByteArray →ₒ Bool).QueryCache) :
    (table.model.world.handler ⟨asks bytes, rfl⟩).run (table.state cache) =
      (fun result => (result.1, table.state result.2)) <$>
        ((ByteArray →ₒ Bool).randomOracle bytes).run cache := by
  let ref : Ideal.Reference table.service.install table.model.ideals := .here []
  refine (Assembly.service_step installed ref _ rfl rfl [] []
    (table.service.install.single cache)).trans ?_
  refine congrArg (_ <$> ·) ((port.answer ⟨asks bytes, rfl⟩ cache).trans ?_)
  exact id_map _

/-- A verifier written over the model's world: it asks the random function once, at the line
of the claim and the chunk, and wins where the chunk names the bit and the claim does not
hold. -/
noncomputable def check (input : Chunk × Chunk) : StateT table.model.world.State ProbComp Bool :=
  (fun bit : Bool => decide (input.2 = named bit) && decide (¬ input.1 = [])) <$>
    table.model.world.handler ⟨asks (line (input.1, [input.2])), rfl⟩

theorem run'_map {σ α β : Type} (f : α → β) (x : StateT σ ProbComp α) (state : σ) :
    (f <$> x).run' state = (fun result : α × σ => f result.1) <$> x.run state := by
  simp [StateT.run'_eq]

theorem replay_guess {m : Type → Type} [Monad m] [LawfulMonad m] (cell : List Chunk → m (Bool))
    (claim chunk : Chunk) :
    replay (Drawing.oneCoin (Bool)).draw cell (guess.hearing claim) [] [chunk] =
      (fun bit => some ([.heard chunk, .coin () bit], (chunk, bit))) <$> cell [chunk] := by
  simp [replay, settle, guess, Hearing.blockFrom, Drawing.oneCoin]

/-- The verifier of the line asks the random function once, at the line of the claim and the
chunk. -/
theorem score_guess (claim chunk : Chunk)
    (cache : (ByteArray →ₒ (Drawing.oneCoin (Bool)).Seed).QueryCache) :
    lineScore guess (Drawing.oneCoin (Bool)) line (fun claim => claim = [])
        (claim, some [chunk]) cache =
      (fun drawn : Bool × (ByteArray →ₒ Bool).QueryCache =>
          decide (chunk = named drawn.1) && decide (¬ claim = [])) <$>
        ((ByteArray →ₒ Bool).randomOracle (line (claim, [chunk]))).run cache := by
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
    (cache : (ByteArray →ₒ (Drawing.oneCoin (Bool)).Seed).QueryCache) :
    (check input).run' (table.state cache) =
      lineScore guess (Drawing.oneCoin (Bool)) line (fun claim => claim = [])
        (input.1, some [input.2]) cache := by
  obtain ⟨claim, chunk⟩ := input
  rw [score_guess]
  refine (run'_map _ _ _).trans ?_
  exact (congrArg (_ <$> ·) (world_hash _ cache)).trans (Functor.map_map _ _ _)

/-- The bound of the verifier: a player that asks a number of lines wins with at most that
number and one, over two. -/
theorem bounded : (table.model.search check).bounded fun budget =>
    ((budget queries + 1 : Nat) : ENNReal) * (1 * (1 / 2)) :=
  table.line_bound guess (fun claim => claim = []) sound 1 oneBlock (1 / 2) (fun _ _ => le_rfl)
    (Drawing.oneCoin (Bool)) line line_injective installed
    (fun input : Chunk × Chunk => (input.1, some [input.2])) check same

/-- A player that asks nothing and names the bit false under a claim that does not hold. -/
noncomputable def fixed : (table.model.search check).Player := fun _ => pure ([1], named false)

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
    (same ([1], named false) ∅)).trans ?_
  rw [score_guess, prEvent_map]
  have fresh : (∅ : (ByteArray →ₒ Bool).QueryCache) (line ([1], [named false])) = none := rfl
  erw [QueryImpl.withCaching_run_none _ fresh, uniformSampleImpl_apply, prEvent_map]
  calc _ = Pr{let bit ← $ᵗ (Bool)}[bit = false] := by
        refine congrArg (fun event : Bool → Prop => Pr{let bit ← $ᵗ (Bool)}[event bit])
          (funext fun bit => ?_)
        cases bit <;> simp [named]
    _ = _ := by rw [SampleableType.prEvent_uniformSample_eq_singleton]; simp

/-! ## A scheme whose verifier is code -/

theorem meaning_relation (claim : ByteArray) :
    meaning I linkedRelation [] [.bytes claim, .tuple []] = pure (.bool (holdsB claim)) := rfl


/-- The verifier, written by hand. -/
def verifier (claim proof : ByteArray) : Process I (Val carrier) :=
  if formedB proof then do
    let bit : Bool ← perform (asks (lineB claim proof))
    if namesB proof bit then pure (.tuple []) else exit .reject
  else exit .reject

def environment : Environment I := ⟨[], meanings I [] [], packageMeanings I [] []⟩

/-- The code from its last branch on. -/
def decides (tag claim proof : ByteArray) (bit : Bool) : Process I (Val carrier) :=
  evalStatements I environment [] [.branch unit .boolean 0 [reject, accept]] 0 []
    [.bool (namesB proof bit), .bool bit, .bytes (lineB claim proof),
      .tuple [], .bool true, .bytes proof, .bytes claim, .bytes tag]

theorem decides_eq (tag claim proof : ByteArray) (bit : Bool) :
    decides tag claim proof bit = if namesB proof bit then pure (.tuple []) else exit .reject := by
  unfold decides
  rw [evalStatements_cons, evalStatement_branch_boolean I _ _ _ _ _ _ _ (namesB proof bit) rfl]
  cases namesB proof bit
  · show ((exit .reject : Process I _) >>= _) >>= _ = _
    simp
    rfl
  · rfl

/-- The code from its first branch on. -/
def guarded (tag claim proof : ByteArray) : Process I (Val carrier) :=
  evalStatements I environment []
    [.branch unit .boolean 0 [reject, accept],
      .compute .bytes (.function lineOf.key noStatics [3, 2]),
      .op bit hash.key noStatics [0],
      .compute .bool (.function names.key noStatics [4, 0]),
      .branch unit .boolean 0 [reject, accept]] 0 []
    [.bool (formedB proof), .bytes proof, .bytes claim, .bytes tag]

theorem meaning_verify_branch (tag claim proof : ByteArray) :
    meaning I linkedVerify [] [.bytes tag, .bytes claim, .bytes proof] = guarded tag claim proof :=
  rfl

theorem guarded_eq (tag claim proof : ByteArray) :
    guarded tag claim proof =
      if formedB proof then
        perform (asks (lineB claim proof)) >>= fun bit => decides tag claim proof bit
      else exit .reject := by
  unfold guarded
  rw [evalStatements_cons, evalStatement_branch_boolean I _ _ _ _ _ _ _ (formedB proof) rfl]
  cases formedB proof
  · show ((exit .reject : Process I _) >>= _) >>= _ = _
    simp
    rfl
  · rfl

theorem meaning_verify (tag claim proof : ByteArray) :
    meaning I linkedVerify [] [.bytes tag, .bytes claim, .bytes proof] = verifier claim proof := by
  rw [meaning_verify_branch, guarded_eq]
  unfold verifier
  split
  · exact bind_congr fun bit => decides_eq tag claim proof bit
  · rfl


theorem runs_verify (tag claim proof : ByteArray) :
    table.model.runs linkedVerify []
        (encodeAll carrier [.bytes, .bytes, .bytes] (tag, claim, proof, ())) =
      Execution.run table.model.services (verifier claim proof) := by
  show Execution.run table.model.services
    (meaning I linkedVerify [] [.bytes tag, .bytes claim, .bytes proof]) = _
  exact congrArg _ (meaning_verify tag claim proof)

theorem run_verifier (claim proof : ByteArray) :
    Execution.run table.model.services (verifier claim proof) =
      if formedB proof then
        table.model.world.handler ⟨asks (lineB claim proof), rfl⟩ >>= fun bit =>
          pure (if namesB proof bit then .ok (.tuple []) else .error .reject)
      else pure (.error .reject) := by
  unfold verifier
  split
  · refine (Execution.run_service_bind table.model.services (asks (lineB claim proof)) rfl rfl
      _).trans ?_
    refine bind_congr fun bit => ?_
    split
    · exact Execution.run_pure _ _
    · exact Execution.run_exit _ _
  · exact Execution.run_exit _ _

/-- What the code reads of what a player gives: the claim, and the one chunk of a proof that
is formed. -/
def reading (input : ElAll carrier [.bytes, .bytes, .bytes]) : Chunk × Option (List Chunk) :=
  (input.2.1.data.toList, if formedB input.2.2.1 then some [input.2.2.1.data.toList] else none)

/-- **The one equation of the verifier's run.** -/
theorem reads (given : ElAll carrier [.bytes, .bytes, .bytes])
    (cache : (ByteArray →ₒ (Drawing.oneCoin Bool).Seed).QueryCache) :
    (notRejected <$> table.model.runs linkedVerify []
        (encodeAll carrier _ given)).run' (table.state cache) =
      lineAccepts guess (Drawing.oneCoin Bool) line (reading given) cache := by
  obtain ⟨tag, claim, proof, ⟨⟩⟩ := given
  have run := (runs_verify tag claim proof).trans (run_verifier claim proof)
  refine (congrArg (fun entry : StateT _ ProbComp _ =>
    (notRejected <$> entry).run' (table.state cache)) run).trans ?_
  unfold lineAccepts reading
  cases formed : formedB proof
  · show (notRejected <$> (pure (.error .reject) : StateT _ ProbComp _)).run' _ = _
    simp [notRejected, verdict]
  · simp only [ite_true]
    refine Eq.trans (b := (fun drawn : Bool × (ByteArray →ₒ Bool).QueryCache =>
        namesB proof drawn.1) <$>
        ((ByteArray →ₒ Bool).randomOracle (lineB claim proof)).run cache) ?_ ?_
    · have step : ∀ {σ α β : Type} (handler : StateT σ ProbComp α) (rest : α → Except Ending β)
          (state : σ),
          (notRejected <$> (handler >>= fun value => pure (rest value)) : StateT σ ProbComp _).run'
              state =
            (fun result : α × σ => notRejected (rest result.1)) <$> handler.run state := by
        intros
        simp [StateT.run'_eq]
      refine (step _ _ _).trans ?_
      refine (congrArg (_ <$> ·) (world_hash _ cache)).trans ((Functor.map_map _ _ _).trans ?_)
      refine congrArg (· <$> _) (funext fun drawn => ?_)
      dsimp only
      cases namesB proof drawn.1 <;> rfl
    · refine Eq.trans ?_ (congrArg (fun run : StateT _ ProbComp _ => _ <$> run.run cache)
        (replay_guess _ claim.data.toList proof.data.toList)).symm
      refine Eq.trans ?_ (congrArg (_ <$> ·) (StateT.run_map _ _ _)).symm
      refine Eq.trans ?_ (Functor.map_map _ _ _).symm
      refine congrArg (· <$> _) (funext fun drawn => ?_)
      rw [Bool.eq_iff_iff]
      simp only [namesB, decide_eq_true_eq]
      exact Iff.rfl

/-! ## The statement of the goal -/

theorem relates_iff (claim : ByteArray) :
    relates I linkedRelation [] [.bytes claim, .tuple []] ↔ claim.data.toList = [] := by
  rw [relates, meaning_relation, OracleComp.pure_inj]
  simp [holdsB]

/-- What a player gives reads as the claim it gives, and the claim holds exactly where it is
related to the empty witness. -/
theorem related (given : ElAll carrier [.bytes, .bytes, .bytes]) :
    (reading given).1 = [] ↔ ∃ witnessed : El carrier (.tuple []),
      relates I linkedRelation [] [.bytes given.2.1, encode carrier (.tuple []) witnessed] :=
  ⟨fun empty => ⟨(), (relates_iff given.2.1).mpr empty⟩,
    fun ⟨_, held⟩ => (relates_iff given.2.1).mp held⟩

/-- The entry at the table, at the verifier's one equation and its relation: the built player
keeps to the budget and wins the non-interactive game at the trivial provider at least as
often. -/
example := table.trivial_entry_le (Drawing.oneCoin Bool) installed linkedVerify linkedRelation []
  .bytes .bytes (.tuple []) guess (fun claim => claim = []) line line_injective reading related
  reads

/-- The bound of the game of soundness of the scheme's verifier. -/
theorem soundBounded : (table.model.sound linkedVerify linkedRelation [] .bytes .bytes
    (.tuple [])).bounded fun budget =>
      ((budget queries + 1 : Nat) : ENNReal) * ((Drawing.oneCoin Bool).ratio * (1 / 2)) :=
  table.sound_of_reads (Drawing.oneCoin Bool) installed linkedVerify linkedRelation []
    .bytes .bytes (.tuple []) guess (fun claim => claim = []) sound 1 oneBlock (1 / 2)
    (fun _ _ => le_rfl) line line_injective reading related reads

/-- Soundness of the scheme at the installation, with no hypothesis. -/
theorem goalHolds : GoalStatement deployments table.model scheme ⟨0, Nat.zero_lt_one⟩ :=
  table.goal_of_reads (Drawing.oneCoin Bool) installed scheme ⟨0, Nat.zero_lt_one⟩ rfl rfl rfl
    ⟨rfl, generated, inputs⟩
    guess (fun claim => claim = []) sound 1 oneBlock (1 / 2) (fun _ _ => le_rfl)
    line line_injective reading related reads
    (fun budget => ⟨((budget queries : ENNReal) + (1 : ENNReal) / 1) * ((1 : ENNReal) / 2),
      by simp [scheme, fixedScheme, goal, errorAt, ratioTerms, NatExpr.eval?, queries], by
        show ((budget queries + 1 : Nat) : ENNReal) * _ ≤ _
        simp [Drawing.oneCoin]⟩)

/-- Soundness of the scheme at the assembly of the table: the statement over the registry of
its one model, which covers the goal. -/
theorem goalStated :
    table.assembly.statement table.assembly.names scheme ⟨0, Nat.zero_lt_one⟩ :=
  (Assembly.statement_iff (show table.assembly.names.units.Nodup from List.nodup_singleton _)).mpr
    ⟨rfl, installed, by decide +kernel, by decide +kernel, goalHolds⟩

/-! ## The same code with a stop in place of its first rejection -/

def stops : Body := .mk [.exit .stop, .compute unit (.tuple [])] 0

/-- The verifier with a stop where a proof is not formed. It passes the check of code. -/
def verifyStop : Def :=
  { verify with
    body := .mk [
      .compute .bool (.function formed.key noStatics [0]),
      .branch unit .boolean 0 [stops, accept],
      .compute .bytes (.function lineOf.key noStatics [3, 2]),
      .op bit hash.key noStatics [0],
      .compute .bool (.function names.key noStatics [4, 0]),
      .branch unit .boolean 0 [reject, accept]] 0 }

def linkedStop : Resolved := .mk verifyStop 0 [] [] [] []

-- The scheme with that verifier is covered at the model of the table: the check of code and
-- the coverage of a goal do not exclude a stop.
example : table.model.covers (fixedDeployments linkedStop linkedProve) scheme
    ⟨0, Nat.zero_lt_one⟩ = true := by decide +kernel

example : verifyStop.check = .ok () := by decide +kernel

/-- A proof of two bytes, which is not formed. -/
def long : ByteArray := ⟨#[0, 0]⟩

theorem meaning_stop (tag claim : ByteArray) :
    meaning I linkedStop [] [.bytes tag, .bytes claim, .bytes long] = exit .stop := by
  show ((exit .stop : Process I _) >>= _) >>= _ = _
  simp

theorem runs_stop (tag claim : ByteArray) :
    table.model.runs linkedStop []
        (encodeAll carrier [.bytes, .bytes, .bytes] (tag, claim, long, ())) =
      pure (.error .stop) :=
  (congrArg (Execution.run table.model.services) (meaning_stop tag claim)).trans
    (Execution.run_exit _ _)

/-- The equation of the verifier's run fails for it: at a proof that is not formed the run
stops, which is no rejection, and the verifier of the line accepts nothing. -/
theorem stop_differs (tag claim : ByteArray)
    (cache : (ByteArray →ₒ (Drawing.oneCoin Bool).Seed).QueryCache) :
    (notRejected <$> table.model.runs linkedStop []
        (encodeAll carrier [.bytes, .bytes, .bytes] (tag, claim, long, ()))).run'
        (table.state cache) ≠
      lineAccepts guess (Drawing.oneCoin Bool) line (reading (tag, claim, long, ())) cache := by
  have ran := runs_stop tag claim
  have left : (notRejected <$> table.model.runs linkedStop []
      (encodeAll carrier [.bytes, .bytes, .bytes] (tag, claim, long, ()))).run'
      (table.state cache) = pure true := by
    rw [ran]
    rfl
  have right : lineAccepts guess (Drawing.oneCoin Bool) line (reading (tag, claim, long, ()))
      cache = pure false := rfl
  rw [left, right]
  exact fun equal => Bool.noConfusion ((OracleComp.pure_inj _ _).mp equal)

/-! ## The verdict of a stop -/

/-- A claim of one byte, which does not hold. -/
def nonempty : ByteArray := ⟨#[1]⟩

/-- A player that asks nothing and gives a claim that does not hold, with a proof that is not
formed. -/
noncomputable def stopping : Unit → OracleComp
    (restrict table.model.interpretation (within table.model.asked))
    (ElAll table.model.interpretation.carrier [.bytes, .bytes, .bytes]) :=
  fun _ => pure (ByteArray.empty, nonempty, long, ())

theorem nonempty_false : ¬ ∃ witnessed : El table.model.interpretation.carrier (.tuple []),
    relates table.model.interpretation linkedRelation []
      [encode table.model.interpretation.carrier .bytes nonempty,
        encode table.model.interpretation.carrier (.tuple []) witnessed] :=
  fun ⟨_, held⟩ => nomatch (relates_iff nonempty).mp held

/-- The game in which the verifier does not reject a false claim counts the stop for the
player, who wins always. -/
theorem stopping_unrejected : (table.model.unrejected linkedStop linkedRelation [] .bytes .bytes
    (.tuple [])).advantage stopping = 1 := by
  refine (Game.search_advantage _ _ _ _ _ stopping).trans ?_
  unfold stopping
  erw [simulateQ_pure, StateT.run_pure, pure_bind, runs_stop]
  simp [notRejected, verdict, inRelation, nonempty_false]
  erw [StateT.run'_eq, StateT.run_pure, map_pure]
  simp

/-- The game of soundness counts the stop for no one, and the player never wins. -/
theorem stopping_sound : (table.model.sound linkedStop linkedRelation [] .bytes .bytes
    (.tuple [])).advantage stopping = 0 := by
  refine (Game.search_advantage _ _ _ _ _ stopping).trans ?_
  unfold stopping
  erw [simulateQ_pure, StateT.run_pure, pure_bind, runs_stop]
  simp [accepts, verdict]
  erw [StateT.run'_eq, StateT.run_pure, map_pure]
  simp

/-- The code with a stop is not total: a run of it ends in a stop. -/
theorem stop_partial : ¬ table.model.total linkedStop [] .bytes .bytes := fun total =>
  total (ByteArray.empty, nonempty, long, ()) table.model.world.initial
    (.error .stop, table.model.world.initial) (by erw [runs_stop]; simp) rfl

/-- The verifier of the scheme ends every run with a verdict: it accepts or rejects. -/
theorem verify_total : table.model.total linkedVerify [] .bytes .bytes := by
  rintro ⟨tag, claim, proof, ⟨⟩⟩ state ended possible
  erw [(runs_verify tag claim proof).trans (run_verifier claim proof)] at possible
  split at possible
  · erw [StateT.run_bind, mem_support_bind_iff] at possible
    obtain ⟨⟨bit, after⟩, -, possible⟩ := possible
    erw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at possible
    subst possible
    split <;> simp [verdict]
  · erw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at possible
    subst possible
    simp [verdict]

/-- At the verifier of the scheme the two games are won as often by every player, and the bound
of soundness is a bound of the game in which the verifier does not reject a false claim. -/
example (player : Unit → OracleComp
      (restrict table.model.interpretation (within table.model.asked))
      (ElAll table.model.interpretation.carrier [.bytes, .bytes, .bytes])) :
    (table.model.sound linkedVerify linkedRelation [] .bytes .bytes (.tuple [])).advantage player =
      (table.model.unrejected linkedVerify linkedRelation [] .bytes .bytes (.tuple [])).advantage
        player :=
  table.model.sound_eq_unrejected_of_total verify_total player

theorem unrejectedBounded : (table.model.unrejected linkedVerify linkedRelation [] .bytes .bytes
    (.tuple [])).bounded fun budget =>
      ((budget queries + 1 : Nat) : ENNReal) * ((Drawing.oneCoin Bool).ratio * (1 / 2)) :=
  table.model.unrejected_bounded_of_total verify_total soundBounded

-- At the code with a stop the two games differ: the player that makes it stop wins the one
-- always and the other never.
example : (table.model.sound linkedStop linkedRelation [] .bytes .bytes (.tuple [])).advantage
      stopping ≠
    (table.model.unrejected linkedStop linkedRelation [] .bytes .bytes (.tuple [])).advantage
      stopping := by
  rw [stopping_sound, stopping_unrejected]
  exact zero_ne_one

/-! ## The check of totality -/

-- The check of totality admits the verifier of the scheme: no exit `stop`, no guarded
-- function, no natural that may have no strict value.
theorem verify_stopFree : linkedVerify.stopFree = true := by decide +kernel

/-- The verifier of the scheme is total by the law of code that cannot stop. -/
example : table.model.total linkedVerify [] .bytes .bytes :=
  table.model.total_of_stopFree linkedVerify [] .bytes .bytes (by decide +kernel)
    (by decide +kernel) verify_stopFree rfl rfl rfl (by decide +kernel)

-- The control: the code with a stop is checked and its operations are answered, the check of
-- totality refuses it, and it is not total.
example : linkedStop.checked vocabulary false = true := by decide +kernel
example : linkedStop.stopFree = false := by decide +kernel
example : ¬ table.model.total linkedStop [] .bytes .bytes := stop_partial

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

end DemonstrandumTests.Bridge.Line.Check
