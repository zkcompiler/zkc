module

public import Demonstrandum.Theory.Provider.Opens
public import DemonstrandumTests.Theory.Provider

/-!
The law of the prover's side beyond the trivial provider.

The positions provider keeps the law (`positionsProvider_opens`): its prover opens, at each
commitment, the positions of the queries recorded at it and then the position zero, as many as
the bound of its label; within the bound every query recorded is among them, and each position
opened with its bit passes the check. Beyond the bound it fails, as a test of the provider
shows. The hash provider lifted to the sum of the two primitives of the tests keeps the law,
since the hash provider does (`Provider.Opens.lift`), and two hash providers keep it as one,
lifted or not (`Provider.Opens.sum`).
-/

namespace DemonstrandumTests.Theory.Provider.Opens

open Demonstrandum OracleSpec OracleComp
open DemonstrandumTests.Theory.Provider

@[expose] public section

variable {CoinType : Type} {Coin : CoinType → Type}

/-! ## Checks that pass -/

/-- A lookup among items each with its value finds the value of an item among them. -/
theorem lookup_graph {Key Value : Type} [DecidableEq Key] (value : Key → Value) (key : Key)
    (keys : List Key) (member : key ∈ keys) :
    (keys.map fun other => (other, value other)).lookup key = some (value key) :=
  lookup_functional id value key keys member fun _ _ same => by subst same; rfl

/-! ## The positions provider -/

/-- The positions that the prover of the positions provider opens at a commitment: those of
the queries recorded at it and then the position zero, as many as the bound. -/
def positionsAt (most : Nat) (recorded : List ((_ : Unit) × Digests () × Fin 4))
    (digests : Digests ()) : List (Fin 4) :=
  ((recorded.filterMap fun (query : (_ : Unit) × Digests () × Fin 4) =>
    if query.2.1 = digests then some query.2.2 else none) ++
    List.replicate most 0).take most

theorem length_positionsAt (most : Nat) (recorded : List ((_ : Unit) × Digests () × Fin 4))
    (digests : Digests ()) : (positionsAt most recorded digests).length = most := by
  simp [positionsAt]

/-- Within the bound, a position of a query recorded at a commitment is opened there. -/
theorem mem_positionsAt (most : Nat) (recorded : List ((_ : Unit) × Digests () × Fin 4))
    (within : recorded.length ≤ most) (query : (_ : Unit) × Digests () × Fin 4)
    (member : query ∈ recorded) : query.2.2 ∈ positionsAt most recorded query.2.1 := by
  have found : query.2.2 ∈ recorded.filterMap fun other =>
      if other.2.1 = query.2.1 then some other.2.2 else none :=
    List.mem_filterMap.mpr ⟨query, member, by simp⟩
  have short : (recorded.filterMap fun other =>
      if other.2.1 = query.2.1 then some other.2.2 else none).length ≤ most :=
    (List.length_filterMap_le _ _).trans within
  unfold positionsAt
  rw [List.take_append, List.take_of_length_le short]
  exact List.mem_append_left _ found

/-- The commitment of the positions provider, where the primitive answers as one function: the
answer at each position and its bit. -/
theorem positionsProvider_commitOf (answers : QueryImpl PairHash Id)
    (entry : (_ : Unit) × Vec) :
    positionsProvider.commitOf answers entry =
      (![answers (0, entry.2 0), answers (1, entry.2 1), answers (2, entry.2 2),
        answers (3, entry.2 3)], ()) := by
  simp [Provider.commitOf, positionsProvider, hashPair]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A position with its bit passes the check against digests that agree with the hash of
them. -/
theorem checkPair_passes_of (answers : QueryImpl PairHash Id) (digests : Fin 4 → Digest)
    (pair : Fin 4 × Bool) (agrees : answers pair = digests pair.1) :
    (simulateQ answers (checkPair digests pair).run).run = some () := by
  unfold checkPair
  simp [agrees]
  split
  · simp_all
  · next different => exact absurd rfl different

/-- A position of a payload, with its bit, passes the check against the commitment of the
payload. -/
theorem checkPair_passes (answers : QueryImpl PairHash Id) (entry : (_ : Unit) × Vec)
    (position : Fin 4) :
    (simulateQ answers (checkPair (positionsProvider.commitOf answers entry).1
      (position, entry.2 position)).run).run = some () :=
  checkPair_passes_of answers _ _ (by
    rw [positionsProvider_commitOf]
    fin_cases position <;> rfl)

/-- The check of the positions provider, where each position opened passes against its
commitment: the table of the positions opened at the handles. -/
theorem positionsProvider_check (answers : QueryImpl PairHash Id)
    (handles : Handles Unit Digests) (opened : List (List (Fin 4 × Bool)))
    (lengths : opened.length = handles.length)
    (passes : (simulateQ answers ((handles.zip opened).forM fun entry =>
      entry.2.forM (checkPair entry.1.2)).run).run = some ⟨⟩) :
    (simulateQ answers (positionsProvider.check handles opened).run).run =
      some (pairTable handles opened) := by
  have passed : (simulateQ answers (forM (handles.zip opened) fun entry =>
      forM entry.2 (checkPair entry.1.2)).run).run = some ⟨⟩ := passes
  simp only [positionsProvider, lengths, ite_true, OptionT.run_bind, Option.elimM,
    simulateQ_bind]
  simp [passed]

/-- **The positions provider's prover passes its check** at queries within the bound of their
label. -/
theorem positionsProvider_opens : positionsProvider.Opens := by
  intro answers payloads most asked choose distinct members within
  let recorded := asked.map fun query =>
    (⟨query.1.1, (positionsProvider.commitOf answers query.1).1, query.2⟩ :
      (_ : Unit) × Digests () × Fin 4)
  let chunkOf : (_ : Unit) × Vec → List (Fin 4 × Bool) := fun entry =>
    (positionsAt (most ()) recorded (positionsProvider.commitOf answers entry).1).map
      fun position => (position, entry.2 position)
  have bounded : recorded.length ≤ most () := by
    have counted := within ()
    rw [List.countP_eq_length.mpr fun _ _ => decide_eq_true rfl] at counted
    simpa [recorded] using counted
  have speaks : positionsProvider.respond (positionsProvider.commitAll answers payloads) most
      recorded = Speaking.sayAll ((payloads.map chunkOf).flatten) := by
    change Speaking.sayAll ((positionsProvider.commitAll answers payloads).flatMap fun entry =>
      (positionsAt (most entry.1) recorded entry.2.1).map fun position =>
        (position, entry.2.2.1 position)) = _
    congr 1
    simp only [Provider.commitAll, List.flatMap_def, List.map_map]
    rfl
  have counts : ((payloads.map (positionsProvider.handleOf answers)).map fun handle =>
      most handle.1) = (payloads.map chunkOf).map List.length := by
    simp only [List.map_map, Function.comp_def, chunkOf, List.length_map, length_positionsAt]
  change Ends (hearEach ((payloads.map (positionsProvider.handleOf answers)).map fun handle =>
      most handle.1)) _
    (Speaking.said (answering answers) _ (positionsProvider.respond
      (positionsProvider.commitAll answers payloads) most recorded) [])
  rw [speaks, counts, Speaking.said_sayAll_alone]
  refine ⟨(), _, payloads.map chunkOf, rfl, hearEach_advance _, ?_⟩
  have zipped : (payloads.map (positionsProvider.handleOf answers)).zip (payloads.map chunkOf) =
      payloads.map fun entry => (positionsProvider.handleOf answers entry, chunkOf entry) :=
    zip_map_map _ _ payloads
  refine ⟨pairTable (payloads.map (positionsProvider.handleOf answers)) (payloads.map chunkOf),
    ?_, ?_⟩
  · have passes : (simulateQ answers ((payloads.map fun entry =>
        (positionsProvider.handleOf answers entry, chunkOf entry)).forM fun entry =>
          entry.2.forM (checkPair entry.1.2)).run).run = some ⟨⟩ := by
      refine forM_passes answers _ _ fun item member => ?_
      obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
      refine forM_passes answers _ _ fun pair inside => ?_
      obtain ⟨position, _, rfl⟩ := List.mem_map.mp inside
      exact checkPair_passes answers entry position
    exact positionsProvider_check answers _ _ (by simp) (by rw [zipped]; exact passes)
  · intro query member
    have functional : ∀ other ∈ payloads, positionsProvider.handleOf answers other =
        positionsProvider.handleOf answers query.1 → chunkOf other = chunkOf query.1 := by
      intro other inside same
      rw [distinct other inside query.1 (members query member) same]
    simp only [pairTable, zipped]
    rw [show (⟨query.1.1, (positionsProvider.commitOf answers query.1).1⟩ :
        (_ : Unit) × Digests ()) = positionsProvider.handleOf answers query.1 from rfl,
      lookup_functional (positionsProvider.handleOf answers) chunkOf _ payloads
        (members query member) functional]
    exact lookup_graph query.1.2 query.2 _
      (mem_positionsAt (most ()) recorded bounded _ (List.mem_map_of_mem member))

/-! ## The lift -/

/-- The hash provider lifted to the sum of the two primitives of the tests keeps the law. -/
theorem liftedHash_opens :
    ((hashProvider Unit (Coin := Positions)).lift (HashSpec + SetupSpec) leftLog).Opens :=
  Provider.Opens.lift leftLog (hashProvider_opens Unit)

/-! ## The sum -/

/-- Two hash providers as one keep the law. -/
example : (Provider.sum (hashProvider Unit (Coin := Positions)) (hashProvider (Fin 2))).Opens :=
  Provider.Opens.sum (hashProvider_opens Unit) (hashProvider_opens (Fin 2))

/-- Two providers that open positions as one keep the law. Each opens within the bound of its
own label, so the sum's law uses the split of the count of queries by label. -/
example : (Provider.sum positionsProvider positionsProvider).Opens :=
  Provider.Opens.sum positionsProvider_opens positionsProvider_opens

/-- Two lifted hash providers as one keep the law: the lift and the sum together. -/
example : (Provider.sum ((hashProvider Unit (Coin := Positions)).lift (HashSpec + SetupSpec)
    leftLog) ((hashProvider Unit (Coin := Positions)).lift (HashSpec + SetupSpec) leftLog)).Opens :=
  Provider.Opens.sum liftedHash_opens liftedHash_opens

end

end DemonstrandumTests.Theory.Provider.Opens
