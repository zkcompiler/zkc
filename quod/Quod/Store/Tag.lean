module

public import Quod.Datum.Scheme
public import Quod.Store.Link
import Quod.Bytes.Natural.Laws

/-!
# The tag of a scheme

A tag digests the names reached from one checked verifier entry and the scheme's
naturals. The verifier's key belongs on the transcript. The prover, key generator, goals
and other roots of an archive have their own checks. The tag alone establishes neither
their presence nor a calling convention for the entry.

The statement of a goal uses code in hand and needs no store or digest.
-/

namespace Quod.Datum

public section

variable {v : Vocabulary}

/-- The bytes hashed for a verifier tag. Each list is framed with its length. -/
@[expose] def verifierBytes (reached : List Digest) (naturals : List Nat) : ByteArray :=
  Bytes.encode
    (fun out => Bytes.writeList Bytes.writeNat (Bytes.writeList Digest.write out reached))
    naturals

/-- Compute the tag from a verifier that has already been linked. -/
def Resolution.tag (verifier : Resolution v false) (naturals : List Nat) : Digest :=
  .of "scheme.tag" (verifierBytes verifier.reached naturals)

/-- Link the verifier in program mode before deriving its tag. To use the code as well,
take a single `Store.link` result and use `Resolution.code` and `Resolution.tag`. -/
def Scheme.tag (store : Store) (vocabulary : Vocabulary) (scheme : Scheme Digest) : Option Digest :=
  (store.link vocabulary scheme.verify).toOption.map (·.tag scheme.naturals)

variable {store : Store} {scheme : Scheme Digest}

/-- A raw walk cannot give a tag to a verifier that fails to link. -/
theorem Scheme.tag_isSome (store : Store) (vocabulary : Vocabulary) (scheme : Scheme Digest) :
    (scheme.tag store vocabulary).isSome = (store.resolve vocabulary scheme.verify).isSome := by
  simp only [tag, Store.resolve, Option.isSome_map]

/-- On a successful link the tag has exactly the original encoding of first visits and
naturals. -/
theorem Scheme.tag_of_link {result : Resolution v false}
    (linked : store.link v scheme.verify = .ok result) :
    scheme.tag store v = (store.reach scheme.verify).map fun reached =>
      .of "scheme.tag" (verifierBytes reached scheme.naturals) := by
  rw [tag, linked, Store.reach_of_link linked]
  rfl

/-- A structural characterization of the tag independent of the walk and the linker.
The store still supplies the association of each digest with its item. -/
theorem Scheme.tag_eq_some_iff {digest : Digest} :
    scheme.tag store v = some digest ↔
      v.check = .ok () ∧
      (∃ code, store.Defines scheme.verify code ∧ code.checked v false = true) ∧
      ∃ names, store.FirstVisits [scheme.verify] [] names ∧
        Digest.of "scheme.tag" (verifierBytes names scheme.naturals) = digest := by
  constructor
  · intro found
    cases linked : store.link v scheme.verify with
    | error => simp [tag, linked, Except.toOption] at found
    | ok result =>
      have reached := Store.reach_of_link linked
      refine ⟨result.valid, ⟨result.code, Store.defines_of_link linked, result.checked⟩,
        result.reached, Store.first_visits reached, ?_⟩
      rw [tag_of_link linked, reached, Option.map_some, Option.some.injEq] at found
      exact found
  · rintro ⟨valid, ⟨_, bound, checks⟩, names, visits, rfl⟩
    obtain ⟨result, linked, _⟩ := Store.link_complete valid bound checks
    have reached := Store.reach_of_link linked
    rw [tag_of_link linked, reached, (Store.first_visits reached).unique visits]
    rfl

/-- Prover-only dependencies or unrelated components may change independently of the tag. -/
theorem Scheme.tag_eq_of_agrees {left right : Store} (scheme : Scheme Digest)
    (same : left.Agrees right scheme.verify) (vocabulary : Vocabulary) :
    scheme.tag left vocabulary = scheme.tag right vocabulary := by
  rw [tag, tag, Store.link_eq same]

theorem Scheme.tag_perm {left right : Store} (order : left.items.Perm right.items)
    (vocabulary : Vocabulary) (scheme : Scheme Digest) :
    scheme.tag left vocabulary = scheme.tag right vocabulary := by
  rw [tag, tag, Store.link_perm order]

theorem Scheme.tag_eq {other : Scheme Digest} (entry : scheme.verify = other.verify)
    (arguments : scheme.naturals = other.naturals) (store : Store) (vocabulary : Vocabulary) :
    scheme.tag store vocabulary = other.tag store vocabulary := by
  rw [tag, tag, entry, arguments]

/-! ## Recovering the two lists before hashing -/

private def Separates {α : Type} (bytes : α → List UInt8) : Prop :=
  ∀ {a b : α} {xs ys : List UInt8}, bytes a ++ xs = bytes b ++ ys → a = b ∧ xs = ys

private theorem separatesNat : Separates Bytes.writeNatural := by
  intro a b xs ys eq
  have read := Bytes.readNatural_writeNatural a xs
  rw [eq, Bytes.readNatural_writeNatural] at read
  exact Prod.mk.inj (Option.some.inj read.symm)

private theorem separatesDigest : Separates (fun d : Digest => d.bytes.data.toList) := by
  intro a b xs ys eq
  have size : a.bytes.data.toList.length = b.bytes.data.toList.length := by
    rw [Array.length_toList, Array.length_toList]
    exact a.size.trans b.size.symm
  refine ⟨Digest.ext ?_, List.append_inj_right eq size⟩
  exact ByteArray.ext (Array.toList_inj.mp (List.append_inj_left eq size))

private def listBytes {α : Type} (bytes : α → List UInt8) (items : List α) : List UInt8 :=
  Bytes.writeNatural items.length ++ items.flatMap bytes

private theorem separatesList {α : Type} {bytes : α → List UInt8}
    (one : Separates bytes) : Separates (listBytes bytes) := by
  intro a b xs ys same
  simp only [listBytes, List.append_assoc] at same
  obtain ⟨count, rest⟩ := separatesNat same
  clear same
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, rest⟩
    | cons => cases count
  | cons item items ih =>
    cases b with
    | nil => cases count
    | cons other others =>
      simp only [List.flatMap_cons, List.append_assoc] at rest
      obtain ⟨rfl, later⟩ := one rest
      obtain ⟨rfl, rfl⟩ := ih (Nat.succ.inj count) later
      exact ⟨rfl, rfl⟩

private theorem natBytes (out : ByteArray) (n : Nat) :
    (Bytes.writeNat out n).data.toList = out.data.toList ++ Bytes.writeNatural n := by
  unfold Bytes.writeNat
  induction Bytes.writeNatural n generalizing out with
  | nil => simp
  | cons b bs ih => simp [ih]

private theorem writtenList {α : Type} {write : ByteArray → α → ByteArray}
    {bytes : α → List UInt8}
    (step : ∀ out a, (write out a).data.toList = out.data.toList ++ bytes a)
    (out : ByteArray) (items : List α) :
    (Bytes.writeList write out items).data.toList = out.data.toList ++ listBytes bytes items := by
  have fold (start : ByteArray) : (items.foldl write start).data.toList =
      start.data.toList ++ items.flatMap bytes := by
    induction items generalizing start with
    | nil => simp
    | cons item rest ih => simp only [List.foldl_cons, ih, step, List.flatMap_cons, List.append_assoc]
  rw [Bytes.writeList, fold, natBytes, List.append_assoc, listBytes]

/-- Equal inputs to the tag hash recover the exact ordered names and naturals. -/
theorem verifierBytes_injective {left right : List Digest} {xs ys : List Nat}
    (same : verifierBytes left xs = verifierBytes right ys) : left = right ∧ xs = ys := by
  have eq := congrArg (fun out => out.data.toList) same
  have write (out : ByteArray) (d : Digest) :
      (Digest.write out d).data.toList = out.data.toList ++ d.bytes.data.toList :=
    ByteArray.toList_data_append
  simp only [verifierBytes, Bytes.encode, writtenList natBytes, writtenList write,
    List.append_assoc, List.append_cancel_left_eq] at eq
  obtain ⟨first, rest⟩ := separatesList separatesDigest eq
  have eqNat := separatesList separatesNat (a := xs) (b := ys) (xs := []) (ys := [])
  exact ⟨first, (eqNat (by rw [rest])).1⟩

/-! ## Comparing tags across stores -/

/-- For two successful verifier links in one vocabulary, an equal tag has only three
explanations. Either the entry, the naturals and the entire resolution agree, the tag
hash identifies two different inputs, or a common reached name has two different
contents. The last case can occur in raw stores without any hash collision. -/
theorem Resolution.eq_or_conflict_of_tag_eq
    {left right : Store} {a b : Digest} {first second : Resolution v false}
    {xs ys : List Nat} (one : left.link v a = .ok first)
    (two : right.link v b = .ok second) (same : first.tag xs = second.tag ys) :
    (a = b ∧ xs = ys ∧ first = second) ∨
    (verifierBytes first.reached xs ≠ verifierBytes second.reached ys ∧
      Digest.of "scheme.tag" (verifierBytes first.reached xs) =
      Digest.of "scheme.tag" (verifierBytes second.reached ys)) ∨
    ∃ name ∈ first.reached, name ∈ second.reached ∧
      ∃ x y, left.find name = some x ∧ right.find name = some y ∧ x ≠ y := by
  by_cases inputs : verifierBytes first.reached xs = verifierBytes second.reached ys
  · obtain ⟨names, arguments⟩ := verifierBytes_injective inputs
    have fromLeft := Store.reach_of_link one
    have fromRight := Store.reach_of_link two
    have roots : a = b := by
      have head := Store.reach_head fromLeft
      rw [names, Store.reach_head fromRight] at head
      exact (Option.some.inj head).symm
    subst b
    rw [← names] at fromRight
    rcases Store.agrees_or_conflict fromLeft fromRight with agrees | ⟨name, member, pair⟩
    · rw [Store.link_eq agrees, two] at one
      exact .inl ⟨rfl, arguments, (Except.ok.inj one).symm⟩
    · exact .inr (.inr ⟨name, member, names ▸ member, pair⟩)
  · exact .inr (.inl ⟨inputs, same⟩)

end

end Quod.Datum
