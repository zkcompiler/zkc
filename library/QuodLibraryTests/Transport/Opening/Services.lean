module

public import QuodLibraryTests.HashTree.At
public import Demonstrandum.Bridge.Opening.Charges
public import Demonstrandum.Bridge.World.Coins
public import QuodLibraryTests.Support.Uncoined

/-! Tables of services at the stage: the line's service at the width 1 and the capacity 1, and a
list of hash services. At the tree the list is the tree's two hashes as one service (`treeHash`,
`Tree.services`), and at the payload in the clear it is empty (`Clear.services`). Each of the two
assemblies is valid, and the cells and the classes that its hashes are counted under are apart
(`Tree.serviceInstalled`, `Tree.serviceApart`, `Clear.serviceInstalled`, `Clear.serviceApart`). The
tree's hash twice gives no valid assembly (`duplicate`), and the tree's hash counted under the cells
gives a valid assembly whose classes are not apart (`clash`). In `Two`, the hash of a leaf and the
hash of a node are two services (`leaves`, `pairs`, `both`): each operation is projected to the
query of its own service (`on_leaf`, `on_node`), and each class is counted at its own charge
(`counts`). With the two services under one class, the assembly is valid, and a budget at the charge
of the second alone counts nothing at its class (`lost`). The hash of a node, answered by the
table's handler, commutes with the map of caches to the model's state (`pair_step`). -/

@[expose] public section

/-! ## Service tables for a one byte line with and without the tree -/

namespace QuodLibraryTests.Commitment.Premises

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

/-- The sampling of the stage, whose one primitive type, the tree's digests, is no coin type. -/
def sampling : Sampling J := QuodLibraryTests.uncoined J (by decide +kernel)

/-- Every coin type of the stage is drawn uniformly, from `sampling`. -/
scoped instance sampled (t : CoinTypeOf (jointAt 3)) : SampleableType (CoinOf J t) :=
  sampling.uniform t

/-- The drawing of the line's slots at the width 1 and the capacity 1. -/
noncomputable abbrev drawing := slotDrawing J 1 1

/-- The draw of `drawing` is the line's draw of coins from the slots of a seed, at the width 1 and
the capacity 1. -/
theorem draws : drawing.draw = QuodLibrary.Transport.lineDraw J 1 1 := rfl

/-- The entry of the budget that bounds the queries of the line's service. -/
abbrev chargeLine := key% "line"
/-- The entry of the budget that bounds the queries of the tree's hash. -/
abbrev chargeTree := key% "tree"
/-- The class under which the tree's hash is counted. -/
abbrev counted := key% "nodes"

/-- The tree's two hashes as one hash service: inputs of `Input`, one-byte digests, the name
`tree.random`, the charge `chargeTree` and the class `counted`, at the hash of a leaf and the hash
of a node of the tree's unit. -/
def treeHash : HashService J where
  Input := Input
  Digest := Word
  name := key% "tree.random"
  charge := chargeTree
  counted := counted
  ports := [HashTree.leafPort (HashTree.declarations vectorUse 1).name vectorUse 1,
    HashTree.nodePort (HashTree.declarations vectorUse 1).name vectorUse 1]
  port := Tree.port

/-- The table of services of the library of the stage at a list of hashes: the line's service at
the name `line.random` and the charge `chargeLine`, at the width 1 and the capacity 1, then the
hashes. -/
def table (hashes : List (HashService J)) :
    ServiceTable (jointAt 3) ByteArray drawing.Seed where
  library := QuodLibraryTests.VectorStage.library
  sampling := sampling
  lineName := key% "line.random"
  lineCharge := chargeLine
  linePorts := [QuodLibrary.Transport.port 1 1]
  linePort := QuodLibrary.Transport.linePort J (width := 1) (capacity := 1) rfl
  hashes := hashes

/-- The table of services of the tree: `treeHash`. -/
abbrev Tree.services := table [treeHash]
/-- The table of services of the payload in the clear: no hash. -/
abbrev Clear.services := table []

/-- At the tree, the cells and the classes of the hashes are apart. -/
theorem Tree.serviceApart :
    (Demonstrandum.cells :: services.hashes.map (·.counted)).Nodup := by decide +kernel

/-- At the tree, the assembly of the table is valid. -/
theorem Tree.serviceInstalled : services.assembly.valid = true := by decide +kernel
/-- At the payload in the clear, the cells and the classes of the hashes are apart. -/
theorem Clear.serviceApart :
    (Demonstrandum.cells :: services.hashes.map (·.counted)).Nodup := by decide +kernel

/-- At the payload in the clear, the assembly of the table is valid. -/
theorem Clear.serviceInstalled : services.assembly.valid = true := by decide +kernel

/-- The table with the tree's hash twice has no valid assembly. -/
theorem duplicate : (table [treeHash,treeHash]).assembly.valid = false := by decide +kernel

/-- The table with the tree's hash counted under the cells has a valid assembly, and the cells and
the classes of its hashes are not apart. -/
theorem clash :
    let bad := table [{ treeHash with counted := Demonstrandum.cells }]
    bad.assembly.valid = true ∧ ¬(Demonstrandum.cells :: bad.hashes.map (·.counted)).Nodup := by
  decide +kernel

end QuodLibraryTests.Commitment.Premises

/-! ## Two installed services and a query of the second one -/

namespace QuodLibraryTests.Commitment.Premises.Two

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.Commitment.Premises.Tree (leaf node)

/-- The hash of a leaf as a service of its own: inputs of bytes, one-byte digests, the name
`vector.entries`, the class `entries` and the charge `leafQueries`. Its input at an operation is the
bytes that the tree's projection gives, and the empty list at two digests. -/
def leaves : HashService J where
  Input := List UInt8
  Digest := Word
  name := key% "vector.entries"
  counted := key% "entries"
  charge := key% "leafQueries"
  ports := [HashTree.leafPort (HashTree.declarations vectorUse 1).name vectorUse 1]
  port := ⟨fun op =>
    let input := Tree.port.project ⟨op.val, by
      have h := List.contains_iff_mem.mp op.property
      exact List.contains_iff_mem.mpr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h)))⟩
    ⟨Sum.elim id (fun _ => []) input.val, input.property⟩⟩

/-- The hash of a node as a service of its own: inputs of two digests, one-byte digests, the name
`vector.pairs`, the class `pairs` and the charge `pairQueries`. Its input at an operation is the two
digests that the tree's projection gives, and the default at bytes. -/
def pairs : HashService J where
  Input := Word × Word
  Digest := Word
  name := key% "vector.pairs"
  counted := key% "pairs"
  charge := key% "pairQueries"
  ports := [HashTree.nodePort (HashTree.declarations vectorUse 1).name vectorUse 1]
  port := ⟨fun op =>
    let input := Tree.port.project ⟨op.val, by
      exact List.contains_iff_mem.mpr (List.mem_cons.mpr
        (Or.inr (List.contains_iff_mem.mp op.property)))⟩
    ⟨Sum.elim (fun _ => default) id input.val, by exact input.property⟩⟩

/-- The table of services with `leaves` and `pairs`. -/
abbrev both := table [leaves, pairs]

/-- The assembly of `both` is valid. -/
theorem installed : both.assembly.valid = true := by decide +kernel

/-- At `both`, the cells and the classes of the hashes are apart. -/
theorem apart :
    (Demonstrandum.cells :: both.hashes.map (·.counted)).Nodup := by decide +kernel

/-- At `both`, the hash of a leaf at bytes is the query of `leaves` at the bytes as a list. -/
theorem on_leaf (x : ByteArray) :
    (HashService.project both.hashes ⟨leaf x, rfl⟩).val = .inl x.data.toList := by
  kernel_rfl

/-- At `both`, the hash of a node at two digests is the query of `pairs` at the two digests. -/
theorem on_node (a b : Word) :
    (HashService.project both.hashes ⟨node a b, rfl⟩).val = .inr (.inl (a, b)) := by
  kernel_rfl

end QuodLibraryTests.Commitment.Premises.Two

/-! ## Separate charges for two services and the effect of reusing a class -/

namespace QuodLibraryTests.Commitment.Premises.Two

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open QuodLibraryTests.Commitment.Premises.Tree (node)

/-- At `both`, the count of a budget at the class of each hash is the budget at the hash's charge,
and at the cells it is the budget at the line's charge. -/
theorem counts (b : Budget) :
    both.counts b leaves.counted = b leaves.charge ∧
    both.counts b pairs.counted = b pairs.charge ∧
    both.counts b Demonstrandum.cells = b chargeLine := by
  have h : leaves.counted ≠ Demonstrandum.cells := by decide +kernel
  have k : pairs.counted ≠ Demonstrandum.cells := by decide +kernel
  simp only [ServiceTable.counts, ite_eq_right h, ite_eq_right k]
  exact ⟨rfl, rfl, rfl⟩

/-- The table of services with `leaves`, and `pairs` counted under the class of `leaves`. -/
abbrev repeated := table [leaves, { pairs with counted := leaves.counted }]

/-- The budget of seven at the charge of `pairs`, and zero at every other entry. -/
def unequal : Budget := fun k => if k = pairs.charge then 7 else 0

/-- The assembly of `repeated` is valid and its classes are not apart, and at `unequal` the class of
`pairs` is counted seven at `both` and the class of the second hash zero at `repeated`. -/
theorem lost :
    repeated.assembly.valid = true ∧
    ¬(Demonstrandum.cells :: repeated.hashes.map (·.counted)).Nodup ∧
    both.counts unequal pairs.counted = 7 ∧
    repeated.counts unequal (repeated.hashes[1]).counted = 0 := by
  decide +kernel

/-- **At the hash of a node the handler commutes with the map of caches**: answered by the handler
of `both` in the world of the primitive's random oracle beside the line's table, and then with the
caches carried to the model's state, it is the model's step at the carried state. -/
theorem pair_step (a b : Word)
    (hashCache : both.prim.QueryCache) (lineCache : (Table ByteArray drawing.Seed).QueryCache) :
    (fun result => (result.1.1, both.carry (result.1.2, result.2))) <$>
        (simulateQ (tableWorld (drawsAnd both.prim.randomOracle) (fun _ s => s))
          ((both.handler ⟨node a b, rfl⟩).run ())).run (hashCache, lineCache) =
      ((both.model.world.narrow both.model.asked_provided).handler ⟨node a b, rfl⟩).run
        (both.carry ((), (hashCache, lineCache))) :=
  both.step installed _ (fun _ _ => rfl) (node a b) rfl hashCache lineCache

end QuodLibraryTests.Commitment.Premises.Two

end
