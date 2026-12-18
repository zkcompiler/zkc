module

public import QuodLibraryTests.Tree.Provider
public import QuodLibrary.Provider.Line

/-!
# The line at a table of two services, with a hash asked after it

The instances of `QuodLibrary.Provider.tableLine_accepts` at the table of the line's hash and
the tree's hash (`lawTable`), in the shape of a provider's verifier: after the line and a
decision that asks nothing, what follows performs an operation of the second service. Here it
asks the tree's hash of a leaf and returns. At every hearing program that asks only `receive`
and `coin` and at every proof, the run accepts exactly where the hearing replayed at the line's
random function reaches a transcript, and the hash is asked of the tree's random function at the
leaf, from the second cache (`asking_accepts`). The same holds with the hash asked by the
decision itself.

The premise on the hearing program is met by the hearing under the receipt of the verifier in
hand of the tree's test, from its check (`under_only`), so the theorem applies to that hearing
(`under_accepts`).

The control is the same continuation with a stop after its hash (`stopping_accepts`): the same
hash is asked, from the same cache, and the run accepts at no proof, with probability zero at
every hearing (`stopping_never`). At a hearing that hears nothing and at the empty proof, the
run that returns accepts with certainty (`asking_certain`): the theorem tells the two apart on
the runs themselves, and code that stops is within it with no premise on how code ends.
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
    (accepts <$> Execution.run lawTable.model.services (asking bytes transcript)).run'
        (lawTable.state lineCache hashCache) =
      (fun _ => true) <$>
        ((Asked 1 →ₒ Digest 1).randomOracle (.inl bytes)).run hashCache := by
  erw [StateT.run'_eq, StateT.run_map,
    lawTable.run_hash_bind lawTableValid _ (leaf_hashed bytes),
    treeHash_asks lawTable lawInstalled lawLeaf lawNode rfl (.inl bytes) (leaf_hashed bytes)]
  rw [Functor.map_map, map_bind, map_eq_bind_pure_comp]
  refine bind_congr fun answer => ?_
  rfl

/-- The decision that stops asks the same hash from the same cache, and does not accept. -/
theorem stopping_runs (bytes : ByteArray) (transcript : Val L.carrier)
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (accepts <$> Execution.run lawTable.model.services (stopping bytes transcript)).run'
        (lawTable.state lineCache hashCache) =
      (fun _ => false) <$>
        ((Asked 1 →ₒ Digest 1).randomOracle (.inl bytes)).run hashCache := by
  erw [StateT.run'_eq, StateT.run_map,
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
        (lineProcess L profile (hash_admitted lawHash) root input hearing pure proof >>=
          asking bytes)).run' (lawTable.state lineCache hashCache) =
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
    pure (asking bytes) only proof lineCache hashCache).trans ?_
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
        (lineProcess L profile (hash_admitted lawHash) root input hearing pure proof >>=
          stopping bytes)).run' (lawTable.state lineCache hashCache) =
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
    pure (stopping bytes) only proof lineCache hashCache).trans ?_
  cases chunkFrames.parse proof with
  | none => rfl
  | some heard =>
    refine bind_congr fun answer => ?_
    rcases answer with ⟨_ | read, after⟩
    · rfl
    · exact stopping_runs bytes read.2 after hashCache

/-- The same with the hash asked by the decision itself. -/
example (bytes : ByteArray) (profile : Nat) (root input : List UInt8)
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
    · refine Eq.trans ?_ (asking_runs bytes read.2 after hashCache)
      exact congrArg (fun process : Process L (Val L.carrier) =>
        (accepts <$> Execution.run lawTable.model.services process).run'
          (lawTable.state after hashCache)) (bind_pure _)

/-! ## The premise at a provider's hearing -/

/-- The hearing under the receipt of the verifier in hand of the tree's test. -/
abbrev under : Resolved :=
  hearingUnder pairCode joint stage hearer (receiptOf pairCode joint 1 2 pair) 1 2

/-- **The hearing under the receipt asks only `receive` and `coin`**, at every argument: it is
checked, and its interface holds no other operation. -/
theorem under_only (arguments : List (Val L.carrier)) :
    Effects.Only [Core.coin.key, Core.receive.key] (meaning L under [] arguments) :=
  (Effects.of_checked L false under (by decide +kernel) [] arguments).mono
    (by decide +kernel)

/-- The theorem at the hearing under the receipt, with the hash asked after the line. -/
theorem under_accepts (bytes : ByteArray) (root input : List UInt8)
    (arguments : List (Val L.carrier)) (proof : List UInt8)
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    (accepts <$> Execution.run lawTable.model.services
        (lineProcess L 0 (hash_admitted lawHash) root input (meaning L under [] arguments) pure
          proof >>= asking bytes)).run' (lawTable.state lineCache hashCache) =
      match chunkFrames.parse proof with
      | none => pure false
      | some heard =>
        (replay (lineDraw L 1 1)
          (fun before => (ByteArray →ₒ Seed 1 1).randomOracle
            ⟨(addressCell root input before).toArray⟩)
          (hearingOfBy L (chunkReader L 0) (meaning L under [] arguments)) [] heard).run
            lineCache >>=
          fun answer =>
            match answer.1 with
            | none => pure false
            | some _ => (fun _ => true) <$>
                ((Asked 1 →ₒ Digest 1).randomOracle (.inl bytes)).run hashCache :=
  asking_accepts bytes 0 root input _ (under_only arguments) proof lineCache hashCache

/-! ## The two runs told apart -/

/-- **The run that stops after its hash accepts with probability zero**, at every hearing
program, proof and pair of caches. -/
theorem stopping_never (bytes : ByteArray) (profile : Nat) (root input : List UInt8)
    (hearing : Process L (Val L.carrier))
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing) (proof : List UInt8)
    (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    Pr{let accepted ← ((accepts <$> Execution.run lawTable.model.services
        (lineProcess L profile (hash_admitted lawHash) root input hearing pure proof >>=
          stopping bytes)).run' (lawTable.state lineCache hashCache))}[accepted = true] = 0 := by
  rw [stopping_accepts bytes profile root input hearing only proof lineCache hashCache]
  cases chunkFrames.parse proof with
  | none => simp
  | some heard =>
    have never : ∀ answer : Option (Path (List UInt8) (CoinTypeOf joint) (CoinOf L) ×
          Val L.carrier) × (ByteArray →ₒ Seed 1 1).QueryCache,
        (match answer.1 with
          | none => (pure false : ProbComp Bool)
          | some _ => (fun _ => false) <$>
              ((Asked 1 →ₒ Digest 1).randomOracle (.inl bytes)).run hashCache) =
          (fun _ => false) <$> (match answer.1 with
            | none => (pure () : ProbComp Unit)
            | some _ => (fun _ => ()) <$>
                ((Asked 1 →ₒ Digest 1).randomOracle (.inl bytes)).run hashCache) := by
      rintro ⟨_ | read, after⟩ <;> simp
    simp only [never, ← map_bind]
    simp

/-- **The run that returns after its hash accepts with certainty**, at a hearing that hears
nothing and at the empty proof. -/
theorem asking_certain (bytes : ByteArray) (profile : Nat) (root input : List UInt8)
    (transcript : Val L.carrier) (lineCache : (ByteArray →ₒ Seed 1 1).QueryCache)
    (hashCache : (Asked 1 →ₒ Digest 1).QueryCache) :
    Pr{let accepted ← ((accepts <$> Execution.run lawTable.model.services
        (lineProcess L profile (hash_admitted lawHash) root input (pure transcript) pure [] >>=
          asking bytes)).run' (lawTable.state lineCache hashCache))}[accepted = true] = 1 := by
  rw [asking_accepts bytes profile root input (pure transcript) Effects.Only.done []
    lineCache hashCache]
  have parsed : chunkFrames.parse ([] : List UInt8) = some [] := by decide
  simp [parsed, replay, settle]

end

end QuodLibraryTests.Provider.Line
