module

public import QuodLibraryTests.Tree.Provider
public import QuodLibrary.Provider.Line

/-!
# The line at a table of two services, at a decision that asks the second

The instances of `QuodLibrary.Provider.tableLine_accepts` at the table of the line's hash and
the tree's hash (`lawTable`), with a decision that performs an operation of the second service:
it asks the tree's hash of a leaf and returns the transcript. After the line, at every hearing
program that asks only `receive` and `coin` and at every proof, the run accepts exactly where
the hearing replayed at the line's random function reaches a transcript, and the decision's
hash is asked of the tree's random function at the leaf, from the second cache
(`asking_accepts`).

The control is the same decision with a stop after its hash (`stopping_accepts`): the same
hash is asked, from the same cache, and the run accepts nowhere. The two right sides differ
(`asked_differ`), so the theorem tells the two decisions apart, and a decision that stops is
within it with no premise about how code ends.
-/

namespace QuodLibraryTests.Provider.Line

open Quod.Datum Demonstrandum OracleSpec OracleComp QuodLibrary.Tree QuodLibrary.Provider
open QuodLibrary.Transport
open QuodLibraryTests.Tree.Provider

public section

/-- The model's world of the table answers a cell of the line from the first cache. -/
example (root input : List UInt8) (before : List (List UInt8))
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (Execution.run lawTable.model.services
        (lineCell L (hash_admitted lawHash) root input before)).run
        (lawTable.state lineCache hashCache) =
      (fun answer => (Except.ok answer.1, lawTable.state answer.2 hashCache)) <$>
        ((ByteArray →ₒ Seed 1 1).randomOracle ⟨(addressCell root input before).toArray⟩).run
          lineCache :=
  lineCell_answers lawTable lawTableValid lawHash rfl _ root input before lineCache hashCache

/-- A decision that asks the tree's hash of a leaf and returns the transcript. -/
noncomputable def asking (bytes : ByteArray) (transcript : Val L.carrier) :
    Process L (Val L.carrier) :=
  perform (treeAsks lawTable lawInstalled (.inl bytes)) >>= fun _ => pure transcript

/-- The same decision with a stop after its hash. -/
noncomputable def stopping (bytes : ByteArray) (_ : Val L.carrier) : Process L (Val L.carrier) :=
  perform (treeAsks lawTable lawInstalled (.inl bytes)) >>= fun _ => exit .stop

/-- The leaf's hash is an operation of the second service. -/
theorem leaf_hashed (bytes : ByteArray) :
    within (lawTable.hashPorts.map (·.operation))
      (treeAsks lawTable lawInstalled (.inl bytes)) = true :=
  treeAsks_within lawTable lawInstalled (.inl bytes)

/-- The decision that asks runs, from two caches, as the tree's random function asked at the
leaf from the second cache, and accepts. -/
theorem asking_runs (bytes : ByteArray) (transcript : Val L.carrier)
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (accepts <$> Execution.run lawTable.model.services (asking bytes transcript >>= pure)).run'
        (lawTable.state lineCache hashCache) =
      (fun _ => true) <$>
        ((Asked 1 →ₒ Digest 1).randomOracle (.inl bytes)).run hashCache := by
  erw [StateT.run'_eq, StateT.run_map, bind_pure,
    lawTable.run_hash_bind lawTableValid _ (leaf_hashed bytes),
    treeHash_asks lawTable lawInstalled lawLeaf lawNode rfl (.inl bytes) (leaf_hashed bytes)]
  rw [Functor.map_map, map_bind, map_eq_bind_pure_comp]
  refine bind_congr fun answer => ?_
  rfl

/-- The decision that stops asks the same hash from the same cache, and does not accept. -/
theorem stopping_runs (bytes : ByteArray) (transcript : Val L.carrier)
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (accepts <$> Execution.run lawTable.model.services (stopping bytes transcript >>= pure)).run'
        (lawTable.state lineCache hashCache) =
      (fun _ => false) <$>
        ((Asked 1 →ₒ Digest 1).randomOracle (.inl bytes)).run hashCache := by
  erw [StateT.run'_eq, StateT.run_map, bind_pure,
    lawTable.run_hash_bind lawTableValid _ (leaf_hashed bytes),
    treeHash_asks lawTable lawInstalled lawLeaf lawNode rfl (.inl bytes) (leaf_hashed bytes)]
  rw [Functor.map_map, map_bind, map_eq_bind_pure_comp]
  refine bind_congr fun answer => ?_
  rfl

/-- **The line with a decision that asks the second service**: after the line, the run accepts
where the hearing replayed at the line's random function, from the first cache, reaches a
transcript; the decision's hash is asked of the tree's random function from the second cache. -/
theorem asking_accepts (bytes : ByteArray) (profile : Nat) (root input : List UInt8)
    (hearing : Process L (Val L.carrier))
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing) (proof : List UInt8)
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (accepts <$> Execution.run lawTable.model.services
        (lineProcess L profile (hash_admitted lawHash) root input hearing (asking bytes) proof >>=
          pure)).run' (lawTable.state lineCache hashCache) =
      match chunkFrames.parse proof with
      | none => pure false
      | some heard =>
        (replay (lineDraw L 1 1)
          (fun before => (ByteArray →ₒ Seed 1 1).randomOracle
            ⟨(addressCell root input before).toArray⟩)
          (hearingOfBy L (chunkReader L profile) hearing) [] heard).run lineCache >>=
          fun answer =>
            match answer.1 with
            | none => pure false
            | some _ => (fun _ => true) <$>
                ((Asked 1 →ₒ Digest 1).randomOracle (.inl bytes)).run hashCache := by
  refine (tableLine_accepts lawTable lawTableValid lawHash rfl profile root input hearing
    (asking bytes) pure only proof lineCache hashCache).trans ?_
  cases chunkFrames.parse proof with
  | none => rfl
  | some heard =>
    refine bind_congr fun answer => ?_
    rcases answer with ⟨_ | read, after⟩
    · rfl
    · exact asking_runs bytes read.2 after hashCache

/-- **The control**: with the decision that stops after its hash, the same run accepts
nowhere, and the hash is asked all the same. -/
theorem stopping_accepts (bytes : ByteArray) (profile : Nat) (root input : List UInt8)
    (hearing : Process L (Val L.carrier))
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing) (proof : List UInt8)
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (accepts <$> Execution.run lawTable.model.services
        (lineProcess L profile (hash_admitted lawHash) root input hearing (stopping bytes)
          proof >>= pure)).run' (lawTable.state lineCache hashCache) =
      match chunkFrames.parse proof with
      | none => pure false
      | some heard =>
        (replay (lineDraw L 1 1)
          (fun before => (ByteArray →ₒ Seed 1 1).randomOracle
            ⟨(addressCell root input before).toArray⟩)
          (hearingOfBy L (chunkReader L profile) hearing) [] heard).run lineCache >>=
          fun answer =>
            match answer.1 with
            | none => pure false
            | some _ => (fun _ => false) <$>
                ((Asked 1 →ₒ Digest 1).randomOracle (.inl bytes)).run hashCache := by
  refine (tableLine_accepts lawTable lawTableValid lawHash rfl profile root input hearing
    (stopping bytes) pure only proof lineCache hashCache).trans ?_
  cases chunkFrames.parse proof with
  | none => rfl
  | some heard =>
    refine bind_congr fun answer => ?_
    rcases answer with ⟨_ | read, after⟩
    · rfl
    · exact stopping_runs bytes read.2 after hashCache

/-- The two decisions are told apart: what the first run is, accepts with certainty, and what
the second is, never. -/
theorem asked_differ (bytes : ByteArray) (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    Pr{let accepted ← ((fun _ => true) <$>
        ((Asked 1 →ₒ Digest 1).randomOracle (.inl bytes)).run hashCache)}[accepted = true] = 1 ∧
      Pr{let accepted ← ((fun _ => false) <$>
        ((Asked 1 →ₒ Digest 1).randomOracle (.inl bytes)).run hashCache)}[accepted = true] =
          0 := by
  constructor <;> simp

end

end QuodLibraryTests.Provider.Line
