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

What fails the hypotheses: a provider that binds only has a label that does not extract, and
an opening phase that draws a coin first does not hear first.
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

/-! ## What fails the hypotheses -/

-- A provider that binds only has a label that does not extract: the shift provider and the
-- positions provider.
example : ¬ ∃ extract : (label : Unit) → Digest → QueryLog SetupSpec → Vec,
    ∀ label, (shiftProvider Unit (Coin := Positions)).holding label = .extracts (extract label) :=
  fun ⟨_, extracts⟩ => by simp [shiftProvider] at extracts

example : ¬ ∃ extract : (label : Unit) → Digests label → QueryLog PairHash → Vec,
    ∀ label, positionsProvider.holding label = .extracts (extract label) :=
  fun ⟨_, extracts⟩ => by simp [positionsProvider] at extracts

-- An opening phase that draws a coin first does not hear first.
example : ¬ (Hearing.coin () fun _ => .done [] :
    Hearing Vec Unit Positions (List Vec)).HearsFirst :=
  id

-- The hash provider's opening phase hears first at no commitment and at one.
example : (hearList 0 : Hearing Vec Unit Positions (List Vec)).HearsFirst := trivial
example : (hearList 1 : Hearing Vec Unit Positions (List Vec)).HearsFirst := trivial

end

end DemonstrandumTests.Theory.Provider.Extracting
