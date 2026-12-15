module

public import Demonstrandum.Bridge.Deployed

/-!
# The entry at a table of two services

The entry of a provider that is not trivial, in the form of the entry at a table of one service
(`OracleTable.trivialEntry`): a view of an assembly with two random functions, the line's hash
whose inputs are the keys of the line's table and the hash of the provider's primitive
(`ProviderTable`); the player built from a player of the game of soundness of a verifier, which
asks a cell of the line for each operation of the line's service, the primitive for each
operation of the second service, and draws for each sample (`ProviderTable.toProvider`); and
the route from that game to the non-interactive game of the interaction compiled by the provider
over the line, with the primitive answered by its random function (`ProviderTable.providerEntry`).

The route takes one comparison of the verifier's run, where the entry at a table of one service
takes an equation: from the state of any two caches, the run of the verifier at what a player
gives does not reject at most as often as the compiled interaction, replayed on the line at what
is read of the proof, is accepted by its decision in the world of the primitive at the second
cache (`Provider.lineAccepts`). Code may reject where the theory accepts (past a bound of the
handles that it keeps, say), and that loses the player nothing. The comparison is the law of a
unit's code; it is a hypothesis here, not part of the entry.

SKELETON: the bound of the entry is a hole (`provider.entry`). Owed and not stated: the law of
the tree's code that gives the comparison, which reads a hearing at names over chunks of the line
(a receipt of a kind heard as an oracle message whose commitment is a chunk), as the line's
interaction over chunks reads a hearing over values.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- A view of a concrete assembly with two random functions: the line's hash, asked at the keys
of the line's table, and the hash of a provider's primitive. A proof uses this view by equality
with the model selected in the statement. -/
structure ProviderTable (v : Vocabulary) (X Seed A D : Type) where
  library : Library v
  sampling : Sampling library.interpretation
  lineName : Key
  lineCharge : Key
  linePorts : List PortName
  linePort : Ideal.Port library.interpretation (linePorts.map (·.operation)) X Seed
  hashName : Key
  hashCharge : Key
  hashPorts : List PortName
  hashPort : Ideal.Port library.interpretation (hashPorts.map (·.operation)) A D

namespace ProviderTable

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [SampleableType D] (a : ProviderTable v X Seed A D)

/-- The service of the line's hash. -/
def lineService : Ideal.Recipe a.library.interpretation :=
  .oracle a.lineName a.lineCharge a.linePorts a.linePort

/-- The service of the primitive's hash. -/
def hashService : Ideal.Recipe a.library.interpretation :=
  .oracle a.hashName a.hashCharge a.hashPorts a.hashPort

/-- The assembly of the view: the line's service, then the primitive's. -/
def assembly : Assembly v := ⟨a.library, a.sampling, [a.lineService, a.hashService]⟩

abbrev model := a.assembly.model

/-- The state of the model at a cache of the line's hash and a cache of the primitive's. -/
def state (lineCache : (X →ₒ Seed).QueryCache) (hashCache : (A →ₒ D).QueryCache) :
    a.model.world.State :=
  a.model.state [] [] (lineCache, hashCache, ())

abbrev PlayerSpec := restrict a.model.interpretation (within a.model.asked)

/-- What the built player asks: draws and the primitive, beside the line's table. -/
abbrev Oracles (X Seed A D : Type) := (unifSpec + (A →ₒ D)) + Table X Seed

/-- An operation that the model's player asks and that neither service provides is a sample. -/
theorem paid_or_sample (op : Operation a.model.interpretation)
    (asked : within a.model.asked op = true)
    (unpaid : ¬ within (a.linePorts.map (·.operation)) op = true)
    (unhashed : ¬ within (a.hashPorts.map (·.operation)) op = true) :
    within [Core.sample.key] op = true := by
  change within (Core.sample.key :: (a.linePorts.map (·.operation) ++
    (a.hashPorts.map (·.operation) ++ []))) op = true at asked
  simp only [within, List.contains_cons, List.append_nil, List.contains_append, Bool.or_eq_true,
    List.contains_nil, Bool.or_false] at asked unpaid unhashed ⊢
  rcases asked with sample | line | hash
  · exact sample
  · exact absurd line unpaid
  · exact absurd hash unhashed

/-- The handler of the built player: an operation of the line's service asks the cell at its
input, an operation of the primitive's service asks the primitive at its input, and a sample
draws. -/
noncomputable def handler :
    QueryImpl a.PlayerSpec (StateT Unit (OracleComp (Oracles X Seed A D))) :=
  ⟨fun op =>
    if paid : within (a.linePorts.map (·.operation)) op.val = true then
      let input := a.linePort.project ⟨op.val, paid⟩
      liftM (cast input.property <$>
        (liftM ((Oracles X Seed A D).query (.inr input.val)) : OracleComp (Oracles X Seed A D) Seed))
    else if hashed : within (a.hashPorts.map (·.operation)) op.val = true then
      let input := a.hashPort.project ⟨op.val, hashed⟩
      liftM (cast input.property <$>
        (liftM ((Oracles X Seed A D).query (.inl (.inr input.val))) :
          OracleComp (Oracles X Seed A D) D))
    else
      liftM (liftComp ((a.sampling.samples.handler
        ⟨op.val, a.paid_or_sample op.val op.property paid hashed⟩).run' ())
          (Oracles X Seed A D))⟩

/-- **The player built by the entry at a table of two services**: the given player with each
operation answered by the handler, giving what its submission reads as, with no value heard
where the proof reads as none. -/
noncomputable def toProvider {Claim Message : Type} {B : Type}
    (read : B → Claim × Option (List Message)) (player : Unit → OracleComp a.PlayerSpec B) :
    Unit → OracleComp (Oracles X Seed A D) (Claim × List Message × Unit) :=
  fun input => (fun submitted => ((read submitted).1, ((read submitted).2.getD []), ())) <$>
    translated a.handler () player input

/-- The budget that the built player keeps to: the cells of the line at the charge of the line's
hash, the queries of the primitive at the charge of its hash, and nothing else. It gives the two
classes their two numbers where the primitive's class is apart from the line's cells; under one
name it gives both the number of the line's cells. -/
def counts (hashed : Key) (budget : Budget) : Budget :=
  fun key => if key = cells then budget a.lineCharge
    else if key = hashed then budget a.hashCharge else 0

end ProviderTable

variable {ι : Type} {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload : Label → Type} {Claim View Output X : Type} [DecidableEq X]
  [DecidableEq Label] [∀ type, SampleableType (Coin type)]

/-- **The acceptance of a compiled interaction replayed on a line**, at a cache of the line's
hash and a state of the primitive's world: where the proof reads as heard values, the compiled
hearing replayed at the cells of their line, with the coins of each block drawn from its cell,
and the compiled decision run in the world of the primitive; no value read is a rejection. -/
noncomputable def Provider.lineAccepts {τ : Type} {prim : OracleSpec.{0, 0} ι}
    (P : Provider prim Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) X) (drawing : Drawing CoinType Coin)
    (world : QueryImpl prim (StateT τ ProbComp))
    (input : Claim × Option (List (Heard Plain Label Com)))
    (lineCache : (X →ₒ drawing.Seed).QueryCache) (worldState : τ) : ProbComp Bool :=
  match input.2 with
  | none => pure false
  | some heard => do
    let replayed ← (replay drawing.draw
      (fun before => (X →ₒ drawing.Seed).randomOracle (line.write (input.1, before)))
      ((P.compile most names).hearing input.1) [] heard).run' lineCache
    match replayed with
    | none => pure false
    | some (path, transcript) =>
      (P.verdict most names world (fun _ => False) worldState input.1 path transcript ()).run'
        worldState

end

public section

variable {v : Vocabulary} {X A D : Type} [DecidableEq X] [DecidableEq A] [SampleableType D]
  {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Claim View Output : Type} [DecidableEq Plain] [DecidableEq Label] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

set_option warn.sorry false in
/-- **The entry at a table of two services keeps to the budget and wins at least as often.**
The game of soundness of a verifier whose run, from the state of any two caches and at what a
player gives, does not reject at most as often as the interaction compiled by a provider whose
primitive is the second service's random function, replayed on the line at what is read of the
proof, is accepted in the world of the primitive at the second cache, and whose relation holds
of the claim exactly where the claim read is valid: the built player keeps to the budget of the
line's cells at the line's charge and the primitive's queries at its charge, and wins the
non-interactive game of the compiled interaction, with the primitive answered by its random
function from no query, at least as often. The class of the primitive's queries is apart from the
class of the line's cells: under one name the budget that the built player keeps to gives the
primitive's queries the number of the line's cells and not the number of the primitive's charge
(`ProviderTable.counts`).

HOLE(provider.entry): as the entry at a table of one service (`OracleTable.trivial_entry_le`):
the game of soundness is won only where the verifier does not reject; the handler of the built
player carries the model's world at the two caches onto the world of the non-interactive game,
the line's cells onto the table and the primitive's queries onto its random function, each
operation by the step of its service, so both games reach the same proof and caches alike; at
each, by `reads` and `related`, the first game is won at most as often as the second, whose
referee is the non-interactive game's at what the proof reads as. -/
theorem ProviderTable.provider_entry_le
    (drawing : Drawing CoinType Coin) (hashed : Key) (apart : hashed ≠ cells)
    (a : ProviderTable v X drawing.Seed A D) (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (P : Provider (A →ₒ D) Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) X) (valid : Claim → Prop)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List (Heard Plain Label Com)))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted lineCache hashCache,
      Pr{let accepted ← ((notRejected <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run'
          (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (P.lineAccepts most names line drawing (A →ₒ D).randomOracle
        (read submitted) lineCache hashCache)}[accepted = true]) :
    let source := a.model.sound verify relation naturals claim proof witness
    let target := P.nonInteractive most names line drawing (A →ₒ D).randomOracle ∅
      [(hashed, fun _ => true)] valid
    (∀ budget player, source.within budget player →
      target.within (a.counts hashed budget) (a.toProvider read player)) ∧
    ∀ budget player, source.within budget player →
      source.advantage player ≤ target.advantage (a.toProvider read player) := sorry

end

@[expose] public section

variable {v : Vocabulary} {X A D : Type} [DecidableEq X] [DecidableEq A] [SampleableType D]
  {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply Com Payload : Label → Type}
  {Claim View Output : Type} [DecidableEq Plain] [DecidableEq Label] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)] [∀ label, DecidableEq (Payload label)]
  [∀ type, SampleableType (Coin type)]

/-- **The entry at a table of two services**: from the game of soundness of a verifier whose run
does not reject at most as often as an interaction compiled by a provider over the line is
accepted, to the non-interactive game of that compiled interaction, with no loss. -/
noncomputable def ProviderTable.providerEntry (drawing : Drawing CoinType Coin) (hashed : Key)
    (apart : hashed ≠ cells)
    (a : ProviderTable v X drawing.Seed A D) (installed : a.assembly.valid = true)
    (verify relation : Resolved) (naturals : List Nat) (claim proof witness : GroundTy)
    (P : Provider (A →ₒ D) Plain Label CoinType Coin Position Reply Com Payload)
    (most : Label → Nat)
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (line : Line Claim (Heard Plain Label Com) X) (valid : Claim → Prop)
    (read : ElAll a.model.interpretation.carrier [.bytes, claim, proof] →
      Claim × Option (List (Heard Plain Label Com)))
    (related : ∀ submitted, valid (read submitted).1 ↔
      ∃ witnessed : El a.model.interpretation.carrier witness,
        relates a.model.interpretation relation naturals
          [encode a.model.interpretation.carrier claim submitted.2.1,
            encode a.model.interpretation.carrier witness witnessed])
    (reads : ∀ submitted lineCache hashCache,
      Pr{let accepted ← ((notRejected <$> a.model.runs verify naturals
        (encodeAll a.model.interpretation.carrier _ submitted)).run'
          (a.state lineCache hashCache))}[accepted = true] ≤
      Pr{let accepted ← (P.lineAccepts most names line drawing (A →ₒ D).randomOracle
        (read submitted) lineCache hashCache)}[accepted = true]) :
    Route (a.model.sound verify relation naturals claim proof witness)
      [P.nonInteractive most names line drawing (A →ₒ D).randomOracle ∅
        [(hashed, fun _ => true)] valid] :=
  have law := a.provider_entry_le drawing hashed apart installed verify relation naturals claim proof
    witness P most names line valid read related reads
  Route.added ⟨a.toProvider read, a.counts hashed, law.1⟩ (fun _ => 0)
    fun budget player held => by
      rw [add_zero]
      exact law.2 budget player held

end

end Demonstrandum
