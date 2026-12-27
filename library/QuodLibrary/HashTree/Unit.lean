module

public import QuodLibrary.HashTree.Spec
public import Demonstrandum.Statement.Catalogue

/-!
# The tree of hashes in the catalogue

The meaning of the tree's unit at a use of its record (`QuodLibrary.HashTree.record`). There the
unit supplies the type of a digest that is said with its two functions (`QuodLibrary.Digest`), and
the hashes of the leaves and of the nodes as one random function, installed under the key of the
use, the queries of both counted together under that key (`Quod.Datum.Key.counted`). To each kind of
vectors whose length has a layout it is the commitment that the tree is
(`QuodLibrary.HashTree.commitmentUnit`), whose check asks these two hashes and nothing else
(`asks_of_commits`).
-/

namespace QuodLibrary.HashTree

open Quod.Datum Demonstrandum
open QuodLibrary.Digest (digest digest_values functionsAt)

@[expose] public section

/-- What the tree supplies at the key of a use, for digests of a number of bytes. -/
def placed (width : Nat) (key : Key) : PlacedUnit where
  declarations := declarations key width
  types := [Digest.supplied (names key) width]
  functions _ held := functionsAt (held _ List.mem_cons_self)
  services {v} I :=
    if found : v.operationInScope? (leafHash key width).key = some (leafHash key width) ∧
        v.operationInScope? (nodeHash key width).key = some (nodeHash key width) then
      some [oracle I found.1 found.2 key (key.counted hashClass)]
    else none
  commits format := commitmentUnit.code? key format [width]

/-- **The meaning of the unit** at a use: none for digests of no bytes, which are all the same. -/
def meaning (use : UnitUse) (_ : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [width] => if width = 0 then none else some (placed width use.key)
  | _ => none

/-- What the tree supplies at a use is of the bytes of a digest that the use gives. -/
theorem placed_of_meaning {capacity : Nat} {use : UnitUse} {supplied : PlacedUnit}
    (means : meaning use capacity = some supplied) :
    ∃ width, use.arguments = [width] ∧ width ≠ 0 ∧ supplied = placed width use.key := by
  unfold meaning at means
  split at means
  · next width given =>
    split at means <;> cases means
    exact ⟨width, given, ‹_›, rfl⟩
  · cases means

/-- The check of the tree asks its two hashes. -/
theorem asks_of_commits {width format : Nat} {key : Key} {types : List TypeDecl}
    {functions : List FunctionDecl} {kind : KindDecl} {code : CommitmentCode}
    (gives : (placed width key).commits format types functions kind = some code) :
    ∀ asked ∈ code.check.signature.interface.keys, asked ∈ (placed width key).operations := by
  have declared : (placed width key).operations = [(leafHash key width).key,
    (nodeHash key width).key] := rfl
  rw [declared]
  simp only [placed, commitmentUnit] at gives
  cases shaped : shape? kind with
  | none => simp [shaped] at gives
  | some layout =>
    simp only [shaped] at gives
    split at gives <;> cases gives
    intro asked among
    simpa [HashTree.code, Resolved.closed, Resolved.signature, Signature.atInstance, Interface.at,
      HashTree.asks] using among

section Hash

variable {v : Vocabulary} (I : Interpretation v) {use : Key} {width : Nat}

/-- What the unit gives as its services is the one random function of its hashes. -/
theorem services_of_placed {services : List (Ideal.Recipe I)}
    (served : (placed width use).services I = some services) :
    ∃ (leaf : v.operationInScope? (leafHash use width).key = some (leafHash use width))
      (node : v.operationInScope? (nodeHash use width).key = some (nodeHash use width)),
      services = [oracle I leaf node use (use.counted hashClass)] := by
  simp only [placed] at served
  split at served <;> cases served
  exact ⟨And.left ‹_›, And.right ‹_›, rfl⟩

/-- **No two operations of the tree ask its function at one input**: a leaf is asked at bytes and a
node at two digests. -/
theorem treePort_apart
    (leafFound : v.operationInScope? (leafHash use width).key = some (leafHash use width))
    (nodeFound : v.operationInScope? (nodeHash use width).key = some (nodeHash use width))
    (first second : {operation : Operation I //
      within [(leafHash use width).key, (nodeHash use width).key] operation = true})
    (same : ((treePort I leafFound nodeFound).project first).val =
      ((treePort I leafFound nodeFound).project second).val) : first = second := by
  let port := treePort I leafFound nodeFound
  have asked (operation : Operation I)
      (inside : within [(leafHash use width).key, (nodeHash use width).key] operation = true) :
      (∃ (admitted : _) (bytes : ByteArray),
        operation = ⟨leafHash use width, [], [], admitted, (bytes, ())⟩ ∧
          (port.project ⟨operation, inside⟩).val = .inl bytes.data.toList) ∨
      ∃ (admitted : _) (left right : El I.carrier ((digest width).eval [] [] [])),
        operation = ⟨nodeHash use width, [], [], admitted, (left, right, ())⟩ ∧
          (port.project ⟨operation, inside⟩).val =
            .inr (cast (digest_values I.carrier width [] _).symm left,
              cast (digest_values I.carrier width [] _).symm right) := by
    by_cases leaf : within [(leafHash use width).key] operation = true
    · have joined : port.project ⟨operation, inside⟩ =
          (leafAsked I leafFound).project ⟨operation, leaf⟩ := dite_eq_left leaf
      rw [joined]
      obtain ⟨admitted, ⟨bytes, ⟨⟩⟩, rfl⟩ := exists_arguments rfl leafFound _ leaf
      exact .inl ⟨admitted, bytes, rfl, rfl⟩
    · have node : within [(nodeHash use width).key] operation = true := by
        simp only [within, List.contains_cons, List.contains_nil, Bool.or_false,
          Bool.or_eq_true] at inside leaf ⊢
        exact inside.resolve_left leaf
      have joined : port.project ⟨operation, inside⟩ =
          (nodeAsked I nodeFound).project ⟨operation, node⟩ := dite_eq_right leaf
      rw [joined]
      obtain ⟨admitted, ⟨left, right, ⟨⟩⟩, rfl⟩ := exists_arguments rfl nodeFound _ node
      exact .inr ⟨admitted, left, right, rfl, rfl⟩
  obtain ⟨_, inside⟩ := first
  obtain ⟨_, inside'⟩ := second
  rcases asked _ inside with ⟨_, _, rfl, one⟩ | ⟨_, _, _, rfl, one⟩ <;>
    rcases asked _ inside' with ⟨_, _, rfl, two⟩ | ⟨_, _, _, rfl, two⟩ <;>
      have is := one.symm.trans (same.trans two)
  · cases ByteArray.ext (Array.toList_inj.mp (Sum.inl.inj is))
    rfl
  · cases is
  · cases is
  · have both := Prod.ext_iff.mp (Sum.inr.inj is)
    cases (cast_inj _).mp both.1
    cases (cast_inj _).mp both.2
    rfl

end Hash

/-- What the unit supplies is what is asked beside its record. -/
theorem lawful_placed {width capacity : Nat} {use : UnitUse} (given : use.arguments = [width])
    (positive : width ≠ 0) : (placed width use.key).Lawful record use capacity where
  declared := by
    simp only [record, given]
    exact ite_eq_right positive
  counted I _ served := by
    obtain ⟨_, _, rfl⟩ := services_of_placed I served
    rfl
  provided I _ served _ declared := by
    obtain ⟨_, _, rfl⟩ := services_of_placed I served
    exact declared
  apart I _ served _ inside := by
    obtain ⟨leaf, node, rfl⟩ := services_of_placed I served
    obtain rfl := List.mem_singleton.mp inside
    exact treePort_apart I leaf node
  checks _ _ _ _ _ gives := asks_of_commits gives

/-- The unit with its meaning. -/
def unit : CatalogueUnit where
  record := record
  meaning := meaning
  lawful use capacity placed means := by
    obtain ⟨width, given, positive, rfl⟩ := placed_of_meaning means
    exact lawful_placed given positive

end

end QuodLibrary.HashTree
