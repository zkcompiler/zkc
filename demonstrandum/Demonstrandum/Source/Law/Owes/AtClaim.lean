module

public import Demonstrandum.Theory.Compose.Export

/-!
# Composition over the claims of one scope

Two statements of no protocol that a composition over one scope uses.

`seqError_le_of_start`: the error of two parts in sequence is at most the larger of theirs, where
the second does not start at a coin.

`diagonal`: an export for each stated claim, at relations that read the stated claim, gives one
export at the relation that reads the claim itself. So a parameter that is quantified outside an
export (the table of a sum-check, which a caller's scope determines) is taken at the claim.
-/

namespace Demonstrandum.Source.Law

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]

theorem seqError_le_of_start {Claim First Middle Second Output : Type}
    {first : Interaction Message CoinType Coin Claim First Middle} {output : Claim → First → Middle}
    {second : Interaction Message CoinType Coin Middle Second Output}
    {former : Claim → Path Message CoinType Coin → ENNReal}
    {latter : Middle → Path Message CoinType Coin → ENNReal} {largest : ENNReal}
    (formerBelow : ∀ claim path, former claim path ≤ largest)
    (latterBelow : ∀ claim path, latter claim path ≤ largest)
    (start : ∀ claim, (second.hearing claim).atCoin = false) (claim : Claim)
    (path : Path Message CoinType Coin) :
    first.seqError output second former latter claim path ≤ largest := by
  unfold Interaction.seqError
  split
  · exact latterBelow _ _
  · refine le_of_le_of_eq (add_le_add (formerBelow claim path)
      (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_)) (add_zero _)
    rw [start]
    exact le_rfl

section Diagonal

variable [∀ type, SampleableType (Coin type)]
  {Claim Transcript Output Witness OutputWitness : Type}
  {interaction : Interaction Message CoinType Coin Claim Transcript Output}
  {relationIn : Claim → Claim → Witness → Prop}
  {relationOut : Claim → Output → OutputWitness → Prop}

open Classical in
/-- The candidate of an export for a stated claim, where it is of this claim. -/
noncomputable def atClaim (each : ∀ stated, Export interaction (relationIn stated)
    (relationOut stated)) (claim : Claim) (candidate : Σ stated, (each stated).Candidate) :
    Option (each claim).Candidate :=
  if same : candidate.1 = claim then some (same ▸ candidate.2) else none

theorem atClaim_mk (each : ∀ stated, Export interaction (relationIn stated) (relationOut stated))
    (claim : Claim) (candidate : (each claim).Candidate) :
    atClaim each claim ⟨claim, candidate⟩ = some candidate := by
  simp [atClaim]

theorem eq_of_atClaim {each : ∀ stated, Export interaction (relationIn stated)
    (relationOut stated)} {claim : Claim} {candidate : Σ stated, (each stated).Candidate}
    {found : (each claim).Candidate} (there : atClaim each claim candidate = some found) :
    candidate = ⟨claim, found⟩ := by
  obtain ⟨stated, own⟩ := candidate
  unfold atClaim at there
  split at there
  · rename_i same
    cases same
    cases there
    rfl
  · cases there

/-- The backward maps of the exports, each at its own claim. -/
noncomputable def diagonalBack (each : ∀ stated, Export interaction (relationIn stated)
    (relationOut stated)) :
    Backward Message CoinType Coin Claim Output Witness OutputWitness
      (Σ stated, (each stated).Candidate) where
  step claim path step candidate := (atClaim each claim candidate).bind fun own =>
    ((each claim).back.step claim path step own).map (Sigma.mk claim)
  first claim candidate := (atClaim each claim candidate).bind ((each claim).back.first claim)
  last claim path output witness :=
    ((each claim).back.last claim path output witness).map (Sigma.mk claim)

theorem diagonalBack_along (each : ∀ stated, Export interaction (relationIn stated)
    (relationOut stated)) (claim : Claim) :
    ∀ (before segment : Path Message CoinType Coin) (candidate : (each claim).Candidate),
      (diagonalBack each).along claim before segment ⟨claim, candidate⟩ =
        ((each claim).back.along claim before segment candidate).map (Sigma.mk claim)
  | _, [], _ => rfl
  | before, step :: rest, candidate => by
    rw [Backward.along, Backward.along, diagonalBack_along each claim (before ++ [step]) rest]
    cases (each claim).back.along claim (before ++ [step]) rest candidate with
    | none => rfl
    | some later =>
      simp only [Option.map_some, Option.bind_some, diagonalBack, atClaim_mk]

/-- **One export from an export for each stated claim.** What is owed after is said without the
stated claim and gives, at each accepted end, what is owed for the claim. -/
noncomputable def diagonal (each : ∀ stated, Export interaction (relationIn stated)
    (relationOut stated)) (after : Output → OutputWitness → Prop)
    (owes : ∀ claim path transcript output witness,
      (interaction.hearing claim).advance path = some (.done transcript) →
        interaction.accepts claim transcript output → after output witness →
          relationOut claim output witness) :
    Export interaction (fun claim witness => relationIn claim claim witness) after where
  Candidate := Σ stated, (each stated).Candidate
  back := diagonalBack each
  error claim path := (each claim).error claim path
  record := {
    holds := fun claim path candidate => ∃ own, atClaim each claim candidate = some own ∧
      (each claim).record.holds claim path own
    start := fun claim candidate ⟨own, there, held⟩ => by
      obtain ⟨witness, found, related⟩ := (each claim).record.start claim own held
      exact ⟨witness, by simp only [diagonalBack, there, Option.bind_some, found], related⟩
    heard := fun claim path message candidate ⟨own, there, held⟩ => by
      obtain ⟨before, found, earlier⟩ := (each claim).record.heard claim path message own held
      exact ⟨⟨claim, before⟩,
        by simp only [diagonalBack, there, Option.bind_some, found, Option.map_some],
        before, atClaim_mk each claim before, earlier⟩
    finish := fun claim path transcript output witness reached accepted related => by
      obtain ⟨own, found, held⟩ := (each claim).record.finish claim path transcript output witness
        reached accepted (owes claim path transcript output witness reached accepted related)
      exact ⟨⟨claim, own⟩, by simp only [diagonalBack, found, Option.map_some], own,
        atClaim_mk each claim own, held⟩
    bound := fun claim path hearing reached atCoin => by
      refine (prEvent_mono _ _ _ fun drawn ⟨candidate, ⟨own, there, held⟩, lost⟩ => ?_).trans
        ((each claim).record.bound claim path hearing reached atCoin)
      refine ⟨own, held, fun kept => ?_⟩
      obtain ⟨before, found, earlier⟩ := kept
      exact lost ⟨⟨claim, before⟩,
        by rw [eq_of_atClaim there, diagonalBack_along, found, Option.map_some],
        before, atClaim_mk each claim before, earlier⟩ }

theorem diagonal_error (each : ∀ stated, Export interaction (relationIn stated)
    (relationOut stated)) (after : Output → OutputWitness → Prop) (owes) (claim : Claim)
    (path : Path Message CoinType Coin) :
    (diagonal each after owes).error claim path = (each claim).error claim path :=
  rfl

/-- **Soundness argued for one claim at a time**, as a statement about bounds: for each stated
claim an export with errors below a bound, then one export with errors below it. -/
theorem of_each_claim (owed : Claim → Claim → Prop) (owes : Claim → Output → Prop)
    (after : Output → Prop) (largest : ENNReal)
    (each : ∀ stated, ∃ evidence : Export interaction (fun claim (_ : Unit) => owed stated claim)
        (fun output (_ : Unit) => owes stated output),
      ∀ claim path, evidence.error claim path ≤ largest)
    (gives : ∀ claim path transcript output,
      (interaction.hearing claim).advance path = some (.done transcript) →
        interaction.accepts claim transcript output → after output → owes claim output) :
    ∃ evidence : Export interaction (fun claim (_ : Unit) => owed claim claim)
        (fun output (_ : Unit) => after output),
      ∀ claim path, evidence.error claim path ≤ largest :=
  ⟨diagonal (fun stated => (each stated).choose) (fun output _ => after output)
      fun claim path transcript output _ => gives claim path transcript output,
    fun claim path => (each claim).choose_spec claim path⟩

end Diagonal

end

end Demonstrandum.Source.Law
