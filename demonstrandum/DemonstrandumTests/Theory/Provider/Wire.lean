module

public import Demonstrandum.Theory.Provider.Wire
public import Demonstrandum.Theory.Provider.Extracting
public import DemonstrandumTests.Theory.Provider

/-!
A hearing of wire messages that reads a compiled hearing by position, at the folding shape
compiled by the hash provider: two commitments with a coin between them, then the openings.

The wire messages are vectors, with no tag: the first two are read as the commitments of the
labels zero and one, the digest of each vector, and the later ones as plain vectors. What a
vector is read as is fixed by how many vectors were heard before it, not by a coin, since the
folding shape hears a commitment of label zero, a coin, a commitment of label one, a coin, and
nothing more (`foldingKinds`). The route of the reading carries the non-interactive game of the
hearing of vectors onto the committed game, and the deployed route enters at it. The game over
the compiled hearing itself is the instance at the reading of each message as itself.

What fails: a hearer that, at the same place, hears a commitment on one coin and a plain value on
the other has no kind fixed by place (`coinChoosesKind`); a reader that reads every vector as a
commitment of label zero reads the second vector as no message that the folding shape goes on
at.
-/

namespace DemonstrandumTests.Theory.Provider.Wire

open Demonstrandum OracleSpec OracleComp DemonstrandumTests.Theory.Provider

@[expose] public section

/-- The kind at each place of the folding shape: a commitment of label zero, then one of label
one, then the end. -/
def foldingKindAt (_ : Unit) (before : List (Heard Vec (Fin 2) (Name (Fin 2)))) :
    Option (Option (Fin 2)) :=
  match before.length with
  | 0 => some (some 0)
  | 1 => some (some 1)
  | _ => none

/-- The reader of vectors by place: the first two as commitments, the rest as plain vectors. -/
def foldingRead (_ : Unit) (place : List Vec) (said : Vec) :
    Option (Heard Vec (Fin 2) fun _ => Digest) :=
  match place.length with
  | 0 => some (.oracle 0 (pack said))
  | 1 => some (.oracle 1 (pack said))
  | _ => some (.plain said)

/-- The digest of a vector names the vector. -/
theorem pack_injective : Function.Injective pack := by
  decide

/-- The reader reads one to one at each place. -/
theorem foldingRead_oneToOne (claim : Unit) (place : List Vec) (said said' : Vec)
    (message : Heard Vec (Fin 2) fun _ => Digest)
    (found : foldingRead claim place said = some message)
    (found' : foldingRead claim place said' = some message) : said = said' := by
  unfold foldingRead at found found'
  rcases counted : place.length with _ | _ | count <;> simp only [counted] at found found' <;>
    rw [← found'] at found <;>
    simp only [Option.some.injEq, Heard.oracle.injEq, Heard.plain.injEq, heq_eq_eq,
      true_and] at found
  · exact pack_injective found
  · exact pack_injective found
  · exact found

/-- The folding shape compiled by the hash provider. -/
noncomputable abbrev compiled :=
  (hashProvider (Fin 2) (Coin := FoldCoin)).compile (fun _ => 2) (folding Vec)

/-- **The positional reading of vectors** at the folding shape compiled by the hash provider. -/
noncomputable def foldingReading :=
  PositionalReading.ofReader compiled.hearing foldingRead foldingRead_oneToOne

/-- The hearing of vectors. -/
noncomputable abbrev vectors :=
  fun claim => Hearing.through (foldingRead claim) [] (compiled.hearing claim)

-- The hearing of vectors hears the two commitments as vectors, the bit, the position and the
-- two vectors opened, and gives the compiled transcript.
example : (vectors ()).advance [.heard sample, .coin false true, .heard folded, .coin true 1,
    .heard sample, .heard folded] =
      some (.done ((((0, true, 1, 1), [⟨0, pack sample⟩, ⟨1, pack folded⟩]),
        [sample, folded]))) := by
  simp [vectors, compiled, Hearing.through, foldingRead, Provider.compile, NamedInteraction.over,
    Hearing.positioned, Hearing.bind, Hearing.advance, Heard.named, Heard.handles,
    Hearing.reading, plainOnly, Hearing.map, hearList_succ, hearList_zero, folding, hashProvider]

/-- A reader that reads every vector as a commitment of label zero. -/
def allZero (_ : List Vec) (said : Vec) : Option (Heard Vec (Fin 2) fun _ => Digest) :=
  some (.oracle 0 (pack said))

-- Refused: through a reader that does not read by the place's kind, the second vector is read
-- as a second commitment of label zero, which the folding shape rejects.
example : (Hearing.through allZero [] (compiled.hearing ())).advance
    [.heard sample, .coin false true, .heard folded] = some .reject := by
  simp [compiled, Hearing.through, allZero, Provider.compile, NamedInteraction.over,
    Hearing.positioned, Hearing.bind, Hearing.advance, Heard.named, Heard.handles, folding]

/-- **The folding shape's kinds are fixed by place**: two commitments separated by a coin. -/
theorem foldingKinds : (folding Vec).KindsByPlace foldingKindAt := by
  intro claim
  refine ⟨some 0, rfl, fun message => ⟨fun other => ?_, ?_⟩⟩
  · rcases message with value | ⟨label, first⟩
    · rfl
    · have : label ≠ 0 := fun same => other (by simp [Heard.kind, same])
      simp [this]
  · rcases message with value | ⟨label, first⟩
    · trivial
    · by_cases zero : label = 0
      · simp only [zero, ite_true]
        intro bit
        refine ⟨some 1, rfl, fun second => ⟨fun other => ?_, ?_⟩⟩
        · rcases second with value | ⟨label', name⟩
          · rfl
          · have : label' ≠ 1 := fun same => other (by simp [Heard.kind, same])
            simp [this]
        · rcases second with value | ⟨label', name⟩
          · trivial
          · by_cases one : label' = 1
            · simp only [one, ite_true]
              intro position
              rfl
            · simp only [one, ite_false]
              trivial
      · simp only [zero, ite_false]
        trivial

/-- A hearer whose coin chooses whether it hears a commitment or a plain value. -/
def coinChooses : NamedInteraction Vec (Fin 2) Bool FoldCoin (fun _ => Fin 4) (fun _ => Bool)
    Unit Unit Unit where
  hearing := fun _ => .coin false fun bit => .hear fun
    | .oracle _ _ => if bit then .done () else .reject
    | .plain _ => if bit then .reject else .done ()
  decision := fun _ _ => pure ()

/-- **Refused**: no kind is fixed by place where a coin chooses the kind. -/
theorem coinChoosesKind (kindAt : Unit → List (Heard Vec (Fin 2) (Name (Fin 2))) →
    Option (Option (Fin 2))) : ¬ coinChooses.KindsByPlace kindAt := by
  intro held
  obtain ⟨kind, at_, rejects⟩ := held () true
  obtain ⟨kind', at', rejects'⟩ := held () false
  rw [at_] at at'
  obtain rfl := Option.some.inj at'
  cases kind with
  | none =>
    have := (rejects (.oracle 0 0)).1 (by simp [Heard.kind])
    simp at this
  | some label =>
    have := (rejects' (.plain sample)).1 (by simp [Heard.kind])
    simp at this

/-- The coins of the folding shape, drawn uniformly. -/
@[instance_reducible] def foldCoins : ∀ type, SampleableType (FoldCoin type)
  | false => inferInstanceAs (SampleableType Bool)
  | true => inferInstanceAs (SampleableType (Fin 2))

attribute [local instance] foldCoins

/-- **The route of the hearing of vectors**: from its non-interactive game over a line of
vectors to the committed game of the folding shape, with no loss. -/
noncomputable def vectorsRoute {τ Bytes : Type} [DecidableEq Bytes]
    (line : Line Unit Vec Bytes) (drawing : Drawing Bool FoldCoin)
    (world : QueryImpl HashSpec (StateT τ ProbComp)) (start : τ) (valid : Unit → Prop) :
    Route ((hashProvider (Fin 2)).nonInteractiveOver (fun _ => 2) (folding Vec) vectors line
        drawing world start [] valid)
      [(hashProvider (Fin 2)).committed (fun _ => 2) (folding Vec) drawing world start [] valid] :=
  (hashProvider (Fin 2)).wireRoute (fun _ => 2) (folding Vec) vectors foldingReading line drawing
    world start [] valid

-- The game over the compiled hearing itself is the instance at the reading of each message as
-- itself, and routes to the committed game alike.
noncomputable example {τ Bytes : Type} [DecidableEq Bytes]
    (line : Line Unit (Heard Vec (Fin 2) fun _ => Digest) Bytes) (drawing : Drawing Bool FoldCoin)
    (world : QueryImpl HashSpec (StateT τ ProbComp)) (start : τ) (valid : Unit → Prop) :
    Route ((hashProvider (Fin 2)).nonInteractive (fun _ => 2) (folding Vec) line drawing world
        start [] valid)
      [(hashProvider (Fin 2)).committed (fun _ => 2) (folding Vec) drawing world start [] valid] :=
  (hashProvider (Fin 2)).wireRoute (fun _ => 2) (folding Vec) _ (PositionalReading.self _) line
    drawing world start [] valid

/-- The context of the hash provider's game at the folding shape. -/
abbrev FoldContext : Type := Unit × List (Heard Vec (Fin 2) fun _ => Digest)

/-- **The deployed route over the hearing of vectors**: the route of the reading, then the route
of the committed game of a provider all of whose labels extract, the author's evidence and the
provider's theorem. -/
noncomputable def vectorsDeployed {τ Bytes : Type} [DecidableEq Bytes]
    (line : Line Unit Vec Bytes) (drawing : Drawing Bool FoldCoin)
    (world : QueryImpl HashSpec (StateT τ ProbComp)) (start : τ) (valid : Unit → Prop)
    (extract : (label : Fin 2) → Digest → QueryLog HashSpec → Vec)
    (extracts : ∀ label, (hashProvider (Fin 2) (Coin := FoldCoin)).holding label =
      .extracts (extract label))
    (atMost : ∀ claim, (compiled.hearing claim).heardAtMost 4)
    (hearsFirst : ∀ handles, ((hashProvider (Fin 2) (Coin := FoldCoin)).opening handles
      fun _ => 2).HearsFirst)
    {targets : List Game}
    (evidence : Route ((hashProvider (Fin 2)).ideal (folding Vec) drawing valid) targets)
    (theorem_ : ProviderTheorem (hashProvider (Fin 2)) FoldContext (fun _ => 2) 4 1 drawing world
      start []) :
    Route ((hashProvider (Fin 2)).nonInteractiveOver (fun _ => 2) (folding Vec) vectors line
      drawing world start [] valid) (targets ++ theorem_.problems) :=
  (hashProvider (Fin 2)).deployed (fun _ => 2) (folding Vec) line drawing world start [] valid
    FoldContext 4 1
    ((vectorsRoute line drawing world start valid).substitute
      ((hashProvider (Fin 2)).extractingRoute extract extracts (folding Vec) (fun _ => 2) 4 atMost
        hearsFirst drawing world start [] valid))
    evidence theorem_

end

end DemonstrandumTests.Theory.Provider.Wire
