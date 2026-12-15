module

public import Demonstrandum.Theory.Provider.Extracting
public import DemonstrandumTests.Theory.Provider.Package
public import DemonstrandumTests.Theory.Provider

/-!
The transfer of a provider all of whose labels extract, at the provider of the package of the
tests of commitments and at the hash provider at the point shape.

At the provider of the package, the transfer has the type of the package's transfer
(`DemonstrandumTests.Theory.Provider.Package.transfer`): its opening phase hears one value
before any coin, and the interaction compiled at it hears at most two values. At the hash
provider, whose opening phase hears the vectors of the commitments, the transfer is a term, and
the deployed route at the point shape takes it as a term; the hash provider's theorem is a
hypothesis, since the tests have no bound of a hash of vectors.

The coupling that the bound of the route rests on has two halves, both proved, with instances
at the hash provider. The ideal half at the transfer's own bound and at one noted play from a
table that holds no cell, with no hearing first, and the advantage of the built player of the
ideal game. The half of the provider's game at the transfer's own bound, and the advantage of
the provider's game at one opening that it is read against.

What fails the hypotheses: a provider that binds only has a label that does not extract; the
point shape compiled at the hash provider does not hear at most one value; and an opening
phase that draws a coin first does not hear first.
-/

namespace DemonstrandumTests.Theory.Provider.Extracting

open Demonstrandum OracleSpec OracleComp
open DemonstrandumTests.Theory.Commitment DemonstrandumTests.Theory.Provider.Compile
open DemonstrandumTests.Theory.Provider.Package DemonstrandumTests.Theory.Provider

@[expose] public section

/-! ## The provider of the package -/

/-- The opening phase of the provider of the package hears its one value first. -/
theorem packageHearsFirst (handles : Handles Nat Byte) :
    (packageProvider.opening handles fun _ => 1).HearsFirst :=
  trivial

/-- The transfer of a provider all of whose labels extract, at the provider of the package: of
the type of the package's transfer. -/
noncomputable def packageExtractingTransfer {Bytes : Type} [DecidableEq Bytes]
    (line : Line Nat (Heard (List Nat) Nat Byte) Bytes) (drawing : Drawing Unit fun _ => Bool)
    (valid : Nat → Prop) :
    Route (packageProvider.nonInteractive (fun _ => 1) names line drawing drawn ∅
        Binding.classes valid)
      [packageProvider.ideal names drawing valid,
        packageProvider.game Context (fun _ => 1) 2 1 drawing drawn ∅ Binding.classes] :=
  packageProvider.extractingTransfer package.extract (fun _ => rfl) names (fun _ => 1) 2
    packageHeardTwo packageHearsFirst line drawing drawn ∅ Binding.classes valid

/-! ## The hash provider -/

/-- The context of the hash provider's game at the point shape: the claim and the values heard
before the opening. -/
abbrev HashContext : Type := Bool × List (Heard Vec Unit fun _ => Digest)

/-- The payload of a digest: the first vector hashed to it, as the hash provider extracts. -/
def hashExtract (_ : Unit) (digest : Digest) (log : QueryLog HashSpec) : Vec :=
  match log.find? fun entry => decide (entry.2 = digest) with
  | some entry => entry.1
  | none => fun _ => false

/-- Every label of the hash provider extracts. -/
theorem hashExtracts (label : Unit) :
    (hashProvider Unit (Coin := Positions)).holding label = .extracts (hashExtract label) :=
  rfl

/-- The opening phase of the hash provider hears the vectors first. -/
theorem hashHearsFirst (handles : Handles Unit fun _ => Digest) :
    ((hashProvider Unit (Coin := Positions)).opening handles fun _ => 1).HearsFirst := by
  change (hearList handles.length).HearsFirst
  generalize handles.length = count
  cases count <;> trivial

/-- No path of the point shape compiled at the hash provider hears more than two values: the
commitment and the vector. -/
theorem hashHeardTwo (claim : Bool) :
    (((hashProvider Unit).compile (fun _ => 1) (point Vec)).hearing claim).heardAtMost 2 := by
  intro message
  cases message with
  | plain value => simp [Hearing.positioned, Hearing.bind, Hearing.heardAtMost, Heard.named]
  | oracle label digest =>
    simp [Hearing.positioned, Hearing.bind, Hearing.heardAtMost, Heard.named, Heard.handles,
      Hearing.reading, plainOnly, Hearing.map, hearList_succ, hearList_zero, hashProvider]
    intro _ vector
    cases vector <;> simp [Hearing.heardAtMost, Hearing.map]

/-- The transfer at the hash provider and the point shape. -/
noncomputable def hashTransfer {τ Bytes : Type} [DecidableEq Bytes]
    (line : Line Bool (Heard Vec Unit fun _ => Digest) Bytes) (drawing : Drawing Unit Positions)
    (world : QueryImpl HashSpec (StateT τ ProbComp)) (start : τ) (valid : Bool → Prop) :
    Route ((hashProvider Unit).nonInteractive (fun _ => 1) (point Vec) line drawing world start []
        valid)
      [(hashProvider Unit).ideal (point Vec) drawing valid,
        (hashProvider Unit).game HashContext (fun _ => 1) 2 1 drawing world start []] :=
  (hashProvider Unit).extractingTransfer hashExtract hashExtracts (point Vec) (fun _ => 1) 2
    hashHeardTwo hashHearsFirst line drawing world start [] valid

/-- **The deployed route at the hash provider.** The point shape over any line, from the
author's evidence and the hash provider's theorem, with the transfer as a term. -/
noncomputable def hashDeployed {τ Bytes : Type} [DecidableEq Bytes]
    (line : Line Bool (Heard Vec Unit fun _ => Digest) Bytes) (drawing : Drawing Unit Positions)
    (world : QueryImpl HashSpec (StateT τ ProbComp)) (start : τ) (valid : Bool → Prop)
    {targets : List Game}
    (evidence : Route ((hashProvider Unit).ideal (point Vec) drawing valid) targets)
    (theorem_ : ProviderTheorem (hashProvider Unit) HashContext (fun _ => 1) 2 1 drawing world
      start []) :
    Route ((hashProvider Unit).nonInteractive (fun _ => 1) (point Vec) line drawing world start []
      valid) (targets ++ theorem_.problems) :=
  (hashProvider Unit).deployed (fun _ => 1) (point Vec) line drawing world start [] valid
    HashContext 2 1 (hashTransfer line drawing world start valid) evidence theorem_

/-! ## The bound of the route at the hash provider

The case split of the committed referee and the coupling that the bound rests on, at the hash
provider and the point shape: the compiled interaction hears at most two values, and the
opening phase hears the vectors before it draws a coin, so the replay of the compiled
interaction is the walk of the point shape and the replay of the opening phase after it. -/

/-- The replay of the point shape compiled at the hash provider is the walk of the point shape
to its end and the replay of the opening phase after it. -/
theorem hashReplayOpened (drawing : Drawing Unit Positions) (claim : Bool)
    (heard : List (Heard Vec Unit fun _ => Digest)) :
    Option.map Prod.snd <$> replay drawing.draw
        (fun before => (Cells Bool (Heard Vec Unit fun _ => Digest) drawing.Seed).randomOracle
          (claim, before))
        (((hashProvider Unit).compile (fun _ => 1) (point Vec)).hearing claim) [] heard =
      (hashProvider Unit).replayOpened (fun _ => 1) (point Vec) drawing claim heard :=
  (hashProvider Unit).replay_compile_eq_replayOpened (fun _ => 1) hashHearsFirst (point Vec)
    drawing claim heard

/-- The case split of the committed referee at one noted play, at the hash provider. -/
example {τ : Type} (drawing : Drawing Unit Positions)
    (world : QueryImpl HashSpec (StateT τ ProbComp)) (valid : Bool → Prop) (claim : Bool)
    (heard : List (Heard Vec Unit fun _ => Digest))
    (trace : CommitmentPackage.Trace τ HashSpec Unit fun _ => Digest)
    (cache : (Cells Bool (Heard Vec Unit fun _ => Digest) drawing.Seed).QueryCache) :=
  (hashProvider Unit).referee_le_of_extracts hashExtract hashExtracts (fun _ => 1) (point Vec) 2
    hashHeardTwo hashHearsFirst drawing world valid claim heard trace cache

/-- The case split of an accepted run at one commitment, with its log as the provider's game
takes note of it. -/
example {τ : Type} (world : QueryImpl HashSpec (StateT τ ProbComp)) (valid : Bool → Prop)
    (trace : CommitmentPackage.Trace τ HashSpec Unit fun _ => Digest) (claim : Bool)
    (path : Path (Heard Vec Unit fun _ => Digest) Unit Positions) (view : Nat × Fin 4)
    (opened : List Vec) :=
  (hashProvider Unit).verdict_le_of_extracts hashExtract hashExtracts (fun _ => 1) (point Vec) 2
    world valid trace claim path view [⟨(), pack sample⟩] opened (by simp)
    (trace.2.2.note trace.2.1 [⟨(), pack sample⟩]) fun _ _ => rfl

/-- The verdict of the provider's game at one opening of one commitment, at the hash provider
and a claim of its context. -/
example {τ : Type} (world : QueryImpl HashSpec (StateT τ ProbComp))
    (left : CommitmentPackage.Trace τ HashSpec Unit fun _ => Digest) (context : HashContext)
    (path : Path Vec Unit Positions) (opened : List Vec) :=
  (hashProvider Unit (Coin := Positions)).game_verdict_one 2 world left
    (context, [⟨(), pack sample⟩], 1) le_rfl path opened

/-- The ideal half of the coupling at the hash provider and the point shape: the built player
of the ideal game wins as often as the ideal decision of one noted play accepts. -/
example {τ : Type} (drawing : Drawing Unit Positions)
    (world : QueryImpl HashSpec (StateT τ ProbComp)) (start : τ) (valid : Bool → Prop)
    (player : Unit → OracleComp ((unifSpec + HashSpec) +
      Cells Bool (Heard Vec Unit fun _ => Digest) drawing.Seed)
        (Bool × List (Heard Vec Unit fun _ => Digest) × Unit)) :=
  (hashProvider Unit).extracting_accepted_le hashExtract (point Vec) (fun _ => 1) 2 hashHeardTwo
    drawing world start valid player

/-- The ideal half at one noted play of the hash provider, at a table that holds no cell. -/
example {τ : Type} (drawing : Drawing Unit Positions) (valid : Bool → Prop) (claim : Bool)
    (heard : List (Heard Vec Unit fun _ => Digest))
    (trace : CommitmentPackage.Trace τ HashSpec Unit fun _ => Digest) :=
  (hashProvider Unit).accepted_le_of_extracts hashExtract (point Vec) (fun _ => 1) 2
    hashHeardTwo drawing valid claim heard trace ∅ (cellsSeen_empty 2 trace)

/-- The advantage of the built player of the ideal game at the hash provider: the walk of the
ideal interaction over the ideal table of one noted play. -/
example {τ : Type} (drawing : Drawing Unit Positions)
    (world : QueryImpl HashSpec (StateT τ ProbComp)) (start : τ) (valid : Bool → Prop)
    (player : Unit → OracleComp ((unifSpec + HashSpec) +
      Cells Bool (Heard Vec Unit fun _ => Digest) drawing.Seed)
        (Bool × List (Heard Vec Unit fun _ => Digest) × Unit)) :=
  (hashProvider Unit).extractingIdeal_advantage hashExtract (point Vec) 2 drawing world start
    valid player

/-- The half of the coupling at the provider's game, at the hash provider and the point shape:
the built player of the provider's game wins as often as the check's table of one noted play
breaks the provider. -/
example {τ : Type} (drawing : Drawing Unit Positions)
    (world : QueryImpl HashSpec (StateT τ ProbComp)) (start : τ)
    (player : Unit → OracleComp ((unifSpec + HashSpec) +
      Cells Bool (Heard Vec Unit fun _ => Digest) drawing.Seed)
        (Bool × List (Heard Vec Unit fun _ => Digest) × Unit)) :=
  (hashProvider Unit).extracting_broken_le (point Vec) (fun _ => 1) 2 hashHeardTwo
    hashHearsFirst drawing world start [] player

/-- The advantage of the provider's game at one opening, at the hash provider: the replay of
the opening phase after one play of its player at a claim of one opening. -/
example {τ : Type} (drawing : Drawing Unit Positions)
    (world : QueryImpl HashSpec (StateT τ ProbComp)) (start : τ)
    (player : Unit → OracleComp ((unifSpec + (HashSpec + CommitmentPackage.Declares Unit
      fun _ => Digest)) + Cells (HashContext × Handles Unit (fun _ => Digest) × Nat) Vec
        drawing.Seed) ((HashContext × Handles Unit (fun _ => Digest) × Nat) × List Vec × Unit)) :=
  (hashProvider Unit).game_advantage_one HashContext (fun _ => 1) 2 drawing world start []
    player

/-- The two halves together at the hash provider and the point shape. -/
example {τ : Type} (drawing : Drawing Unit Positions)
    (world : QueryImpl HashSpec (StateT τ ProbComp)) (start : τ) (valid : Bool → Prop)
    (player : Unit → OracleComp ((unifSpec + HashSpec) +
      Cells Bool (Heard Vec Unit fun _ => Digest) drawing.Seed)
        (Bool × List (Heard Vec Unit fun _ => Digest) × Unit)) :=
  (hashProvider Unit).extracting_referees_le hashExtract (point Vec) (fun _ => 1) 2
    hashHeardTwo hashHearsFirst drawing world start [] valid player

-- Where the opening phase draws a coin first, the opening phase after the interaction stands at
-- a coin, and the replay of the compiled interaction is no walk of the interaction followed by
-- a replay of the opening phase: its first coins share the seed of the last block.
example (transcript : (Nat × Fin 4) × Handles Unit fun _ => Digest) :
    (((Hearing.coin () fun _ => .done [] : Hearing Vec Unit Positions (List Vec)).reading
      (plainOnly (Label := Unit) (Com := fun _ => Digest))).map
        fun opened => (transcript, opened)).atCoin = true :=
  rfl

/-! ## What fails the hypotheses -/

-- A provider that binds only has a label that does not extract: the shift provider and the
-- positions provider.
example : ¬ ∃ extract : (label : Unit) → Digest → QueryLog SetupSpec → Vec,
    ∀ label, (shiftProvider Unit (Coin := Positions)).holding label = .extracts (extract label) :=
  fun ⟨_, extracts⟩ => by simp [shiftProvider] at extracts

example : ¬ ∃ extract : (label : Unit) → Digests label → QueryLog PairHash → Vec,
    ∀ label, positionsProvider.holding label = .extracts (extract label) :=
  fun ⟨_, extracts⟩ => by simp [positionsProvider] at extracts

-- The point shape compiled at the hash provider hears the commitment and then the vector, so it
-- does not hear at most one value: the bound that both halves of the coupling read fails there.
example :
    ¬ (((hashProvider Unit).compile (fun _ => 1) (point Vec)).hearing true).heardAtMost 1 := by
  intro heard
  have one := heard (.oracle () (pack sample))
  simp [Hearing.positioned, Hearing.bind, Hearing.heardAtMost, Heard.named, Heard.handles,
    Hearing.reading, plainOnly, Hearing.map, hearList_succ, hearList_zero, hashProvider] at one

-- An opening phase that draws a coin first does not hear first.
example : ¬ (Hearing.coin () fun _ => .done [] :
    Hearing Vec Unit Positions (List Vec)).HearsFirst :=
  id

-- The hash provider's opening phase hears first at no commitment and at one.
example : (hearList 0 : Hearing Vec Unit Positions (List Vec)).HearsFirst := trivial
example : (hearList 1 : Hearing Vec Unit Positions (List Vec)).HearsFirst := trivial

end

end DemonstrandumTests.Theory.Provider.Extracting
