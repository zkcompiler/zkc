module

import QuodLibraryTests.Tree.Spec
import QuodLibrary.Tree.Law
import Demonstrandum.Theory.Provider.Tree
import Demonstrandum.Semantics.Spec.Eval
import DemonstrandumTests.Support.KernelRfl

/-! The run of the check of a path in code against the theory's check of an opening
(`checkOpening`), on concrete openings, with no probability.

The library holds the tree's unit alone, at digests of one byte
(`QuodLibraryTests.Tree.Spec.narrow`), and the leaves are Booleans, hashed at their bytes in the
format of the profile zero. The hash is answered by a fixed function: of a leaf, one more than
the sum of its bytes, and of a node, three times the left byte, the right byte and seven, each
below 256. A handler answers each operation by that function and notes what it is asked at;
the theory's check is run against the same function and noted the same way. The code's
opening lists the siblings from the leaf up, and the theory's from the root down, so the
theory reads the code's opening with its siblings reversed.

At each position of a tree of depth two, at the root that the theory's path gives, the two
accept and ask the same inputs in the same order; at a root that is not that one, both reject
after the same queries; at a position outside the tree both reject and nothing is asked. The
control: the same opening with its siblings from the root down is rejected by the code, which
reads them from the leaf up.

The law of the check (`pathCheck_meaning`) is instantiated at the library of the unit alone
(`installed`), and its two sides, run against the fixed function, give the same verdict after
the same queries; the control: the law's side with the siblings not reversed disagrees with the
code. The control of the installation: a library whose comparison of an opened position says yes
at every position is valid, answers its other functions as the unit does, and is no installation
(`loose_uninstalled`). -/

namespace QuodLibraryTests.Tree.Run

open Demonstrandum Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodLibraryTests.Tree.Spec (narrow N oneByte digestOf)

/-! ## The fixed function -/

/-- What a hash is asked at, by bytes: the bytes of a leaf, or the bytes of two children. -/
abbrev Noted := List Nat ⊕ Nat × Nat

def leafByte (bytes : List UInt8) : Fin 256 :=
  ⟨(bytes.foldl (fun sum byte => sum + byte.toNat) 1) % 256, Nat.mod_lt _ (by decide)⟩

def nodeByte (left right : Nat) : Fin 256 :=
  ⟨(3 * left + right + 7) % 256, Nat.mod_lt _ (by decide)⟩

/-- The fixed function at what the theory's hash is asked, and what is noted. -/
def fixed : Asked 1 → Digest 1 × Noted
  | .inl bytes => (digestOf (leafByte bytes.data.toList), .inl (bytes.data.toList.map (·.toNat)))
  | .inr (left, right) =>
    (digestOf (nodeByte (left 0).val (right 0).val), .inr ((left 0).val, (right 0).val))

/-! ## The code's side -/

/-- The fixed function at an operation of the code, the reply in the universal form. -/
def answer (operation : Operation N) : Option (Noted × El N.carrier operation.reply) :=
  if operation.declaration.key = (leafHash 1).key then
    match encodeAll N.carrier _ operation.arguments with
    | [.bytes bytes] =>
      (decode N.carrier operation.reply (oneByte (leafByte bytes.data.toList).val)).map
        (.inl (bytes.data.toList.map (·.toNat)), ·)
    | _ => none
  else if operation.declaration.key = (nodeHash 1).key then
    match encodeAll N.carrier _ operation.arguments with
    | [.sequence left, .sequence right] =>
      match left.toList, right.toList with
      | [.nat left], [.nat right] =>
        (decode N.carrier operation.reply (oneByte (nodeByte left right).val)).map
          (.inr (left, right), ·)
      | _, _ => none
    | _ => none
  else none

/-- A process run against the fixed function, noting what each hash is asked at. An exit ends
the run as its outcome, and any other operation is a fault. -/
def runFixed {α : Type} : Process N α → StateM (List Noted) (Except Ending α) :=
  OracleComp.construct (C := fun _ => StateM (List Noted) (Except Ending α))
    (fun value => pure (.ok value))
    fun node _ after =>
      match node, after with
      | .inl operation, after =>
        match answer operation with
        | some (noted, reply) => modify (· ++ [noted]) *> after reply
        | none => pure (.error .fault)
      | .inr which, _ => pure (.error which)

/-- The bytes of a Boolean leaf. -/
def leafBytes (leaf : Bool) : ByteArray := ⟨(writeValue N.formats 0 .bool leaf).toArray⟩

/-- The code's verdict on a root and an opening of a tree of a depth, and what it asked. -/
def code (depth position : Nat) (leaf : Bool) (siblings : List (Fin 256)) (root : Fin 256) :
    Except Ending (Val N.carrier) × List Noted :=
  (runFixed (meaning N (pathCheckAt 0 1 .bool) [depth] [oneByte root.val,
    .tuple [.nat position, .bool leaf,
      .sequence (siblings.map fun byte => oneByte byte.val).toArray]])).run []

/-! ## The theory's side -/

/-- The theory's opening as it is: no reading. -/
def plainFormat : OpeningFormat (TreeOpening ByteArray (Digest 1)) ByteArray (Digest 1) :=
  ⟨id, some, fun _ => rfl⟩

/-- The fixed function as the theory's hash, noting what it is asked at. -/
def noting : QueryImpl (TreeHash ByteArray (Digest 1)) (StateM (List Noted)) := ⟨fun asked => do
  modify (· ++ [(fixed asked).2])
  pure (fixed asked).1⟩

/-- The theory's verdict on the code's opening, its siblings reversed, and what it asked. -/
def theory (depth position : Nat) (leaf : Bool) (siblings : List (Fin 256)) (root : Fin 256) :
    Option PUnit × List Noted :=
  (simulateQ noting (checkOpening plainFormat depth (digestOf root)
    ⟨position, leafBytes leaf, (siblings.map digestOf).reverse⟩).run).run []

/-- The root that the theory's path gives at a position, a leaf and siblings from the leaf up. -/
def rootOf (position : Nat) (leaf : Bool) (siblings : List (Fin 256)) : Fin 256 :=
  ((simulateQ noting (pathRoot (leafBytes leaf) (siblings.map digestOf).reverse position)).run []
    |>.1) 0

/-- The two agree: the code gives the Boolean that says whether the theory accepts, and the two
ask the same inputs in the same order. -/
def agree (depth position : Nat) (leaf : Bool) (siblings : List (Fin 256)) (root : Fin 256) :
    Bool :=
  match code depth position leaf siblings root, theory depth position leaf siblings root with
  | (.ok (.bool verdict), asked), (accepted, noted) =>
    verdict == accepted.isSome && asked == noted
  | _, _ => false

/-- The code's verdict alone. -/
def verdict (depth position : Nat) (leaf : Bool) (siblings : List (Fin 256)) (root : Fin 256) :
    Option Bool :=
  match (code depth position leaf siblings root).1 with
  | .ok (.bool verdict) => some verdict
  | _ => none

/-! ## The runs -/

/-- Two siblings of a tree of depth two, from the leaf up. -/
def siblings : List (Fin 256) := [40, 200]

-- At every position of the tree and its own root, both accept after the same queries.
example : agree 2 0 true siblings (rootOf 0 true siblings) = true := by decide +kernel
example : agree 2 1 false siblings (rootOf 1 false siblings) = true := by decide +kernel
example : agree 2 2 true siblings (rootOf 2 true siblings) = true := by decide +kernel
example : agree 2 3 true siblings (rootOf 3 true siblings) = true := by decide +kernel
example : verdict 2 2 true siblings (rootOf 2 true siblings) = some true := by decide +kernel

-- What the climb asks at position two: the leaf, then the node with the computed digest on the
-- left at the level of the leaves, then the node with it on the right one level up.
example : (code 2 2 true siblings (rootOf 2 true siblings)).2 =
    [.inl (writeValue N.formats 0 .bool true |>.map (·.toNat)),
     .inr ((leafByte (writeValue N.formats 0 .bool true)).val, 40),
     .inr (200, (nodeByte (leafByte (writeValue N.formats 0 .bool true)).val 40).val)] := by
  decide +kernel

-- At another root both reject, after the same queries.
example : agree 2 2 true siblings (rootOf 2 true siblings + 1) = true := by decide +kernel
example : verdict 2 2 true siblings (rootOf 2 true siblings + 1) = some false := by
  decide +kernel

-- At a position outside the tree both reject, and nothing is asked.
example : agree 2 4 true siblings (rootOf 4 true siblings) = true := by decide +kernel
example : verdict 2 4 true siblings (rootOf 4 true siblings) = some false := by decide +kernel
example : (code 2 4 true siblings (rootOf 4 true siblings)).2 = [] := by decide +kernel

-- At depth zero the leaf is the root.
example : agree 0 0 true [] (rootOf 0 true []) = true := by decide +kernel

/-! ## The law of the check of a path, at these runs -/

theorem leafAdmitted : admits (vocabulary 1) (leafHash 1) [] [] = true := by decide +kernel
theorem nodeAdmitted : admits (vocabulary 1) (nodeHash 1) [] [] = true := by decide +kernel

/-- The library of the unit alone is an installation of the unit. -/
theorem installed : TreeInstallation N 1 :=
  TreeInstallation.ofLibrary narrow (by decide +kernel) (List.mem_singleton_self _)
    (by decide +kernel) leafAdmitted nodeAdmitted

-- The instance of the law: at the library of the unit alone, the check's meaning at an opening
-- of position two is what the law says.
example : meaning N (pathCheckAt 0 1 .bool) [2]
      [encode N.carrier (digestType 1) (digestOf (rootOf 2 true siblings)),
        openingValue (width := 1) 2 (encode N.carrier .bool true) (siblings.map digestOf)] =
    pathTheory N leafAdmitted nodeAdmitted 0 2 .bool true 2 (siblings.map digestOf)
      (digestOf (rootOf 2 true siblings)) :=
  pathCheck_meaning installed 0 .bool true 2 (siblings.map digestOf) _

/-! ## The control of the installation: a library that compares positions otherwise -/

/-- The unit with its comparison of an opened position answering yes at every position. -/
def looseEntry : UnitSpec narrow.carrier :=
  { entry narrow.carrier 1 with
    functions := ((entry narrow.carrier 1).functions.1, (entry narrow.carrier 1).functions.2.1,
      (entry narrow.carrier 1).functions.2.2.1,
      (.total fun _ _ => true : FunctionMeaning narrow.carrier opened), ()) }

/-- The library of that unit alone. -/
def loose : Library (vocabulary 1) where
  checked := by decide +kernel
  carrier := narrow.carrier
  inhabited := narrow.inhabited
  units := [looseEntry]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

-- It is a valid library of the unit's vocabulary, and its other functions answer as the unit's.
example : Ownership.valid (vocabulary 1) loose.declarations = true := by decide +kernel
example : loose.interpretation.apply bit.key ⟨[], []⟩ [.nat 5, .nat 1] = .ok (.bool false) := by
  kernel_rfl
example : loose.interpretation.apply inside.key ⟨[], []⟩ [.nat 4, .nat 2] = .ok (.bool false) := by
  kernel_rfl

-- The unit's comparison says that position zero is not position one below two.
example : N.apply opened.key ⟨[2], []⟩ [.nat 0, .nat 1] = .ok (.bool false) := by kernel_rfl

/-- **The control**: the library that says yes at every position is no installation of the unit,
by the law of the comparison alone. -/
theorem loose_uninstalled : ¬ TreeInstallation loose.interpretation 1 := fun installation => by
  have law := installation.opened 2 0 ⟨1, by decide⟩
  have ran : loose.interpretation.apply opened.key ⟨[2], []⟩ [.nat 0, .nat 1] =
      .ok (.bool true) := by kernel_rfl
  exact absurd (Val.bool.inj (Except.ok.inj (law.symm.trans ran))) (by decide)

/-- What the law says the check gives (`pathTheory`), run against the same fixed function. -/
def law (depth position : Nat) (leaf : Bool) (siblings : List (Fin 256)) (root : Fin 256) :
    Except Ending (Val N.carrier) × List Noted :=
  (runFixed (pathTheory N leafAdmitted nodeAdmitted 0 depth .bool leaf position
    (siblings.map digestOf) (digestOf root))).run []

/-- The law's side and the code agree: the same verdict, the same queries in the same order. -/
def lawful (depth position : Nat) (leaf : Bool) (siblings : List (Fin 256)) (root : Fin 256) :
    Bool :=
  match code depth position leaf siblings root, law depth position leaf siblings root with
  | (.ok (.bool verdict), asked), (.ok (.bool stated), noted) =>
    verdict == stated && asked == noted
  | _, _ => false

-- The law's two sides at these runs, against the fixed function: the same verdict and the same
-- queries in the same order, at a root that the path gives, at one that it does not and at a
-- position outside the tree.
example : lawful 2 0 true siblings (rootOf 0 true siblings) = true := by decide +kernel
example : lawful 2 3 false siblings (rootOf 3 false siblings) = true := by decide +kernel
example : lawful 2 2 true siblings (rootOf 2 true siblings + 1) = true := by decide +kernel
example : lawful 2 4 true siblings (rootOf 4 true siblings) = true := by decide +kernel
example : lawful 0 0 true [] (rootOf 0 true []) = true := by decide +kernel

-- The control: the law's side with the siblings in the order of the opening, not reversed,
-- disagrees with the code at position two.
example : (match code 2 2 true siblings (rootOf 2 true siblings),
    (runFixed (pathTheory N leafAdmitted nodeAdmitted 0 2 .bool true 2
      (siblings.map digestOf).reverse (digestOf (rootOf 2 true siblings)))).run [] with
    | (.ok (.bool verdict), _), (.ok (.bool stated), _) => verdict == stated
    | _, _ => true) = false := by
  decide +kernel

-- The control: the opening with its siblings from the root down is rejected at the root of
-- the path from the leaf up.
example : verdict 2 2 true siblings.reverse (rootOf 2 true siblings) = some false := by
  decide +kernel

end QuodLibraryTests.Tree.Run
