module

public import Quod.Datum.Vocabulary
public import Demonstrandum.Semantics.Spec.Format
public import Demonstrandum.Probability

/-!
# The primitive types that units supply

A unit that declares a primitive type supplies it (`SuppliedType`): the type of Lean that stands at
its key, the decision of equality, the bytes of a value with the two laws of a format, and, of a
type that coins are drawn from, its values ranked. What the unit declares of the type follows
(`SuppliedType.declaration`): its key, and that it is a coin type exactly where it is ranked. A
type whose values are written as lists of bytes is supplied from that format
(`SuppliedType.ofLists`).

The types of all the units of a deployment together are one family of carriers (`carriers`): each
type at its key, and the type of one value at every other key. Everything that a library asks of its
carriers is there for any list of types: that each has a value, that equality is decided, formats
that read back what they write and accept nothing else (`formats_readsBack`, `formats_canonical`),
the ranks, and a uniform draw of each ranked type, which is the value at a uniform rank (`draw`). So
a coin that the ideal line draws and one that is reduced from bytes go by one ranking.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- A ranked type with a value has a uniform draw: the value at a uniform rank. -/
@[instance_reducible] def Ranked.sampleable {α : Type} (ranked : Ranked α) (some : Nonempty α) :
    SampleableType α :=
  haveI : NeZero ranked.size := ⟨some.elim fun value none =>
    absurd (ranked.rank value).isLt (by omega)⟩
  .ofEquiv ⟨ranked.value, ranked.rank, ranked.rank_value, ranked.value_rank⟩

/-- **A primitive type that a unit supplies.** -/
structure SuppliedType where
  key : Key
  carrier : Type
  inhabited : Nonempty carrier
  equal : DecidableEq carrier
  /-- The bytes of a value at a profile. -/
  write : (profile : Nat) → carrier → ByteArray
  /-- The value that bytes begin with at a profile, and the bytes after it. -/
  read : (profile : Nat) → ByteArray → Option (carrier × ByteArray)
  /-- What is written reads back, whatever follows it. -/
  readsBack : ∀ profile value rest, read profile (write profile value ++ rest) = some (value, rest)
  /-- What reads was written so. -/
  canonical : ∀ profile bytes value rest, read profile bytes = some (value, rest) →
    bytes = write profile value ++ rest
  /-- The values ranked, of a type that coins are drawn from. -/
  ranked : Option (Ranked carrier)

/-- The carriers where no unit supplies a primitive type: the type of one value at every key. -/
abbrev plainCarriers : Carriers := fun _ => Unit

namespace SuppliedType

/-- **A type supplied from a format over lists of bytes**, one at every profile: how a value is
written, what is read at the front of bytes with the bytes after it, and the two laws. -/
def ofLists (key : Key) (carrier : Type) [inhabited : Nonempty carrier]
    [equal : DecidableEq carrier] (write : carrier → List UInt8)
    (read : List UInt8 → Option (carrier × List UInt8))
    (readsBack : ∀ value rest, read (write value ++ rest) = some (value, rest))
    (canonical : ∀ bytes value rest, read bytes = some (value, rest) → bytes = write value ++ rest)
    (ranked : Option (Ranked carrier)) : SuppliedType where
  key := key
  carrier := carrier
  inhabited := inhabited
  equal := equal
  write _ value := ⟨(write value).toArray⟩
  read _ bytes := (read bytes.data.toList).map fun (value, after) => (value, ⟨after.toArray⟩)
  readsBack _ value after := by simp [ByteArray.data_append, readsBack]
  canonical _ bytes value after reads := by
    obtain ⟨⟨found, left⟩, front, same⟩ := Option.map_eq_some_iff.mp reads
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    apply ByteArray.ext
    simpa [← Array.toList_inj, ByteArray.data_append] using canonical _ _ _ front
  ranked := ranked

/-- What a unit declares of a type that it supplies: a coin type is one whose values are ranked. -/
def declaration (type : SuppliedType) : TypeDecl := ⟨type.key, type.ranked.isSome⟩

/-- The carriers of types supplied: each at its key, the first where a key is there twice, and the
type of one value at every other key. -/
def carriers : List SuppliedType → Carriers
  | [] => plainCarriers
  | type :: rest => fun key => if key = type.key then type.carrier else carriers rest key

theorem carriers_here (type : SuppliedType) (rest : List SuppliedType) {key : Key}
    (same : key = type.key) : type.carrier = carriers (type :: rest) key := by
  simp [carriers, same]

theorem carriers_there (type : SuppliedType) (rest : List SuppliedType) {key : Key}
    (other : key ≠ type.key) : carriers rest key = carriers (type :: rest) key := by
  simp [carriers, other]

/-- Where no key is there twice, each type stands at its key. -/
theorem carriers_key : (types : List SuppliedType) → (types.map (·.key)).Nodup →
    ∀ type ∈ types, type.carrier = carriers types type.key
  | [], _, _, inside => absurd inside List.not_mem_nil
  | first :: rest, distinct, type, inside => by
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp inside with rfl | later
    · exact carriers_here type rest rfl
    · have other : type.key ≠ first.key := fun same =>
        distinct.1 (same ▸ List.mem_map_of_mem later)
      exact (carriers_key rest distinct.2 type later).trans (carriers_there first rest other)

theorem inhabited_carriers : (types : List SuppliedType) → (key : Key) →
    Nonempty (carriers types key)
  | [], _ => ⟨()⟩
  | type :: rest, key => by
    by_cases same : key = type.key
    · exact carriers_here type rest same ▸ type.inhabited
    · exact carriers_there type rest same ▸ inhabited_carriers rest key

/-- Equality at each key is decided: that of the type there, and of the type of one value. -/
def equals : (types : List SuppliedType) → (key : Key) → DecidableEq (carriers types key)
  | [], _ => (inferInstance : DecidableEq Unit)
  | type :: rest, key =>
    if same : key = type.key then
      cast (congrArg DecidableEq (carriers_here type rest same)) type.equal
    else cast (congrArg DecidableEq (carriers_there type rest same)) (equals rest key)

/-- The formats: that of the type at each key, and no bytes for the type of one value. -/
def formats : (types : List SuppliedType) → Formats (carriers types)
  | [] => ⟨fun _ _ _ => .empty, fun _ _ bytes => some ((), bytes)⟩
  | type :: rest => {
      write := fun profile key value =>
        if same : key = type.key then
          type.write profile (cast (carriers_here type rest same).symm value)
        else (formats rest).write profile key (cast (carriers_there type rest same).symm value)
      read := fun profile key bytes =>
        if same : key = type.key then (type.read profile bytes).map fun (value, after) =>
          (cast (carriers_here type rest same) value, after)
        else ((formats rest).read profile key bytes).map fun (value, after) =>
          (cast (carriers_there type rest same) value, after) }

/-- The ranks: those of the type at each key, and none of the type of one value. -/
def ranks : (types : List SuppliedType) → Ranks (carriers types)
  | [], _ => none
  | type :: rest, key =>
    if same : key = type.key then
      type.ranked.map (cast (congrArg Ranked (carriers_here type rest same)))
    else (ranks rest key).map (cast (congrArg Ranked (carriers_there type rest same)))

/-- Where no key is there twice, a ranked type is ranked at its key. -/
theorem isSome_ranks : (types : List SuppliedType) → (types.map (·.key)).Nodup →
    ∀ type ∈ types, type.ranked.isSome = true → (ranks types type.key).isSome = true
  | [], _, _, inside, _ => absurd inside List.not_mem_nil
  | first :: rest, distinct, type, inside, ranked => by
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp inside with rfl | later
    · simpa [ranks] using ranked
    · have other : type.key ≠ first.key := fun same =>
        distinct.1 (same ▸ List.mem_map_of_mem later)
      simpa [ranks, other] using isSome_ranks rest distinct.2 type later ranked

/-- **The draw at a key that is ranked**: the value at a uniform rank. -/
@[instance_reducible] def draw (types : List SuppliedType) (key : Key)
    (ranked : (ranks types key).isSome = true) : SampleableType (carriers types key) :=
  ((ranks types key).get ranked).sampleable (inhabited_carriers types key)

end SuppliedType

end

/-! ## The laws of the formats -/

public section

namespace SuppliedType

/-- **The formats of types supplied read back what they write**, at every profile. -/
theorem formats_readsBack : (types : List SuppliedType) → (profile : Nat) →
    (formats types).readsBack profile
  | [], _ => fun _ _ rest =>
    congrArg (fun after => some ((), after)) (ByteArray.empty_append (b := rest))
  | type :: rest, profile => fun key value after => by
    by_cases same : key = type.key
    · simp [formats, same, type.readsBack]
    · have there := formats_readsBack rest profile key
        (cast (carriers_there type rest same).symm value) after
      simp [formats, same, there]

/-- **The formats of types supplied accept nothing but what they write**, at every profile. -/
theorem formats_canonical : (types : List SuppliedType) → (profile : Nat) →
    (formats types).canonical profile
  | [], _ => fun _ _ _ _ reads =>
    (congrArg Prod.snd (Option.some.inj reads)).trans ByteArray.empty_append.symm
  | type :: rest, profile => fun key bytes value after reads => by
    by_cases same : key = type.key
    · simp only [formats, same, ↓reduceDIte, Option.map_eq_some_iff] at reads ⊢
      obtain ⟨⟨found, left⟩, reads, both⟩ := reads
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
      simpa using type.canonical profile bytes found left reads
    · simp only [formats, same, ↓reduceDIte, Option.map_eq_some_iff] at reads ⊢
      obtain ⟨⟨found, left⟩, reads, both⟩ := reads
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
      simpa using formats_canonical rest profile key bytes found left reads

end SuppliedType

end

end Demonstrandum
