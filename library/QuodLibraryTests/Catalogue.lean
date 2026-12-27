module

import Demonstrandum.Statement.Catalogue.Verifier
import QuodLibrary.Catalogue
import QuodLibraryTests.Commitment.Datum
import QuodLibraryTests.Transport.Programs

/-!
# What is asked of a unit, one part at a time

What a unit of the library supplies at a use has each part of what is asked beside its record
(`PlacedUnit.Lawful`). Here a supply differs from one of these in one thing, and the part that
speaks of this thing is false of it:

- `declared`: it declares its hash at 32 bytes, and the use says 16;
- `counted`: its queries are counted under a class that the record does not name;
- `provided`: it has no service, beside a record that names no class;
- `apart`: its one service asks the function at no bytes, whatever the payload is;
- `checks`: it declares nothing, and the check of the commitment asks the hashes of a tree;
- `kept`: a transport finds no programs in the verifiers that it makes;
- `told`: a transport starts every line at no purpose, writes every line in the first format, or
  checks no commitment;
- `asks`: it declares nothing, and as a transport it makes verifiers that ask the hash of a line.

Each part is asked at one capacity. A transport that takes the bytes of a purpose in the other order
at every capacity but one has all the parts at each (`turning`), and two deployments at two
capacities, at two purposes, carry one verifier of it. So a verifier tells the purpose of its
deployment among the deployments at its capacity (`Catalogue.carries_told`), and no further.
-/

namespace QuodLibraryTests.Catalogue

open Quod.Datum Demonstrandum QuodLibrary
open QuodLibraryTests.Commitment.Datum (maskKind)
open QuodLibraryTests.Transport.Programs (heardType hearing decision)

/-- A use of the flat hash with digests of 32 bytes. -/
def use : UnitUse := ⟨key% "mask", Flat.record.name, [32], [.named key% "sha2-256"]⟩

/-- What the unit supplies there. -/
def flat : PlacedUnit := Flat.placed 32 use.key

theorem flat_lawful : flat.Lawful Flat.record use 1 := Flat.lawful_placed rfl (by decide)

/-! ## What it declares -/

example : ¬ flat.Lawful Flat.record { use with arguments := [16] } 1 := fun lawful =>
  absurd lawful.declared (by decide +kernel)

/-! ## Its services -/

theorem together : PlacedUnit.Together [] [flat] := .of_found (by decide +kernel)

/-- The interpretation of the library of the unit alone, where its hash is found. -/
abbrev I : Interpretation (PlacedUnit.vocabulary [] [flat]) :=
  (PlacedUnit.library together).interpretation

theorem found : (PlacedUnit.vocabulary [] [flat]).operationInScope?
    (Flat.payloadHash use.key 32).key = some (Flat.payloadHash use.key 32) := by decide +kernel

/-- The hash, its queries counted under another class of the use. -/
noncomputable def miscounted : PlacedUnit := { flat with
  services := fun {v} I =>
    if found : v.operationInScope? (Flat.payloadHash use.key 32).key =
        some (Flat.payloadHash use.key 32) then
      some [Flat.oracle I found use.key (use.key.counted key% "others")]
    else none }

example : ¬ miscounted.Lawful Flat.record use 1 := fun lawful => by
  have served : miscounted.services I =
      some [Flat.oracle I found use.key (use.key.counted key% "others")] := by
    simp only [miscounted]
    exact dite_eq_left found
  have charged := lawful.counted I _ served
  exact absurd (List.cons.inj charged).1 (by decide +kernel)

/-- The unit with no service. -/
def unserved : PlacedUnit := { flat with services := fun _ => some [] }

example : ¬ unserved.Lawful { Flat.record with classes := [] } use 1 := fun lawful =>
  absurd (lawful.provided I [] rfl (Flat.payloadHash use.key 32).key (by decide +kernel))
    List.not_mem_nil

/-- The hash as a random function that is asked at no bytes, whatever the payload is. -/
noncomputable def constant {v : Vocabulary} (I : Interpretation v)
    (found : v.operationInScope? (Flat.payloadHash use.key 32).key =
      some (Flat.payloadHash use.key 32)) : Ideal.Recipe I :=
  .oracle (X := List UInt8) (Y := HashTree.Digest 32) use.key (use.key.counted Flat.hashClass)
    [Flat.payloadPort flat.declarations.name use.key 32]
    ⟨fun asked => ⟨[], ((Flat.port I found).project asked).property⟩⟩

/-- The unit with that service. -/
noncomputable def confused : PlacedUnit := { flat with
  services := fun {v} I =>
    if found : v.operationInScope? (Flat.payloadHash use.key 32).key =
        some (Flat.payloadHash use.key 32) then some [constant I found]
    else none }

/-- The hash of a payload. -/
def hashing (payload : ByteArray) : {operation : Operation I //
    within [(Flat.payloadHash use.key 32).key] operation = true} :=
  ⟨⟨Flat.payloadHash use.key 32, [], [], rfl, (payload, ())⟩, rfl⟩

example : ¬ confused.Lawful Flat.record use 1 := fun lawful => by
  have served : confused.services I = some [constant I found] := by
    simp only [confused]
    exact dite_eq_left found
  have same : hashing ⟨#[1]⟩ = hashing ⟨#[2]⟩ :=
    lawful.apart I _ served _ (List.mem_singleton.mpr rfl) _ _ rfl
  have bytes : ([1] : List UInt8) = [2] :=
    congrArg (fun asked => ((Flat.port I found).project asked).val) same
  exact absurd bytes (by decide)

/-! ## The check of a commitment -/

/-- The payload in the clear, which declares nothing, with the code of a tree. -/
def undeclared : PlacedUnit := { Clear.placed maskKind.key with
  commits := (HashTree.placed 32 maskKind.key).commits }

example : ¬ undeclared.Lawful Clear.record ⟨maskKind.key, Clear.record.name, [], []⟩ 1 :=
  fun lawful => by
    have asks : (undeclared.commits 0 [] [] maskKind).map (·.check.signature.interface.keys) =
      some [(HashTree.leafHash maskKind.key 32).key, (HashTree.nodeHash maskKind.key 32).key] := by
      decide +kernel
    obtain ⟨code, gives, keys⟩ := Option.map_eq_some_iff.mp asks
    exact absurd (lawful.checks _ _ _ _ code gives _ (keys ▸ List.mem_cons_self)) List.not_mem_nil

/-! ## What a transport makes -/

/-- A use of the transport with slots of one byte. -/
def lineUse : UnitUse := ⟨key% "line", Transport.record.name, [1], [.named key% "shake128"]⟩

/-- A hearing program and a decision. -/
def programs : Programs :=
  ⟨0, .bool, heardType, Core.unit, .mk hearing 0 [] [] [] [], .mk decision 0 [] [] [] []⟩

/-- The transport, where it finds no programs in the verifiers that it makes. -/
def blind : PlacedUnit := { Transport.placed 1 1 lineUse.key with
  wraps := some { Transport.wraps 1 1 with inside := fun _ => none } }

example : ¬ blind.Lawful Transport.record lineUse 1 := fun lawful =>
  nomatch lawful.kept _ rfl .none [] [] 0 programs _ rfl

/-- The transport, where it makes the verifiers of a line from what a function gives of the uses,
the purpose and the format. -/
def forgetful (what : List Use → List UInt8 → Nat → List Use × List UInt8 × Nat) : PlacedUnit :=
  { Transport.placed 1 1 lineUse.key with
    wraps := some { Transport.wraps 1 1 with
      verifier := fun whole uses purpose format programs =>
        let kept := what uses purpose format
        Transport.wrapped 1 1 whole kept.1 kept.2.1 kept.2.2 programs } }

/-- The payload in the clear as a commitment, at the kind of the masks. -/
def clear : Use :=
  ⟨maskKind, ((Clear.placed maskKind.key).commits 0 [] [] maskKind).get (by decide +kernel)⟩

example : ¬ (forgetful fun uses _ format => (uses, [], format)).Lawful Transport.record
    lineUse 1 := fun lawful => absurd
    (lawful.told _ rfl .none [] [1] 0 programs .none [] [2] 0 programs _ rfl rfl).1 (by decide)

example : ¬ (forgetful fun uses purpose _ => (uses, purpose, 0)).Lawful Transport.record
    lineUse 1 := fun lawful => absurd
    (lawful.told _ rfl .none [] [] 0 programs .none [] [] 1 programs _ rfl rfl).2.1 (by decide)

example : ¬ (forgetful fun _ purpose format => ([], purpose, format)).Lawful Transport.record
    lineUse 1 := fun lawful =>
  List.cons_ne_nil _ _
    (lawful.told _ rfl .none [clear] [] 0 programs .none [] [] 0 programs _ rfl rfl).2.2

/-- The payload in the clear, which declares nothing, as a transport too. -/
def silent : PlacedUnit := { Clear.placed key% "line" with
  wraps := some (Transport.wraps 1 1) }

example : ¬ silent.Lawful Clear.record ⟨key% "line", Clear.record.name, [], []⟩ 1 :=
  fun lawful => by
    rcases lawful.asks _ rfl .none [] [] 0 programs _ rfl (Transport.hash 1 1).key
      (by decide +kernel) with own | ⟨_, checked, _⟩
    · cases own
    · cases checked

/-! ## At one capacity -/

/-- The bytes of a purpose, in the other order at every capacity but one. -/
def turned (capacity : Nat) (purpose : List UInt8) : List UInt8 :=
  if capacity = 1 then purpose else purpose.reverse

theorem turned_injective (capacity : Nat) : Function.Injective (turned capacity) := by
  unfold turned
  split
  · exact fun _ _ => id
  · exact List.reverse_injective

/-- What the transport supplies where it makes a line at the purpose turned. -/
def turnedLine (capacity : Nat) (key : Key) : PlacedUnit :=
  { Transport.placed 1 1 key with
    wraps := some { Transport.wraps 1 1 with
      verifier := fun whole uses purpose =>
        Transport.wrapped 1 1 whole uses (turned capacity purpose) } }

/-- That transport, with slots of one byte and blocks of one coin at every capacity. -/
def turning : CatalogueUnit where
  record := { Transport.record with
    declares := fun _ arguments _ =>
      if arguments = [1] then some (Transport.declarations 1 1) else none }
  meaning use capacity :=
    if use.arguments = [1] then some (turnedLine capacity use.key) else none
  lawful use capacity placed means := by
    split at means <;> cases means
    next given =>
    have lawful := Transport.lawful_placed (capacity := 1) (use := use) given one_ne_zero
    exact {
      declared := ite_eq_left given
      counted := lawful.counted
      provided := lawful.provided
      apart := lawful.apart
      kept := by
        rintro _ ⟨⟩ _ _ _ _ _ _ makes
        exact Transport.unwrapped_of_wraps makes
      told := by
        rintro _ ⟨⟩ _ _ _ _ _ _ _ _ _ _ _ makes again
        exact (Transport.told_of_wraps makes again).imp_left (turned_injective capacity ·)
      asks := by
        rintro _ ⟨⟩ _ _ _ _ _ _ makes key asked
        exact lawful.asks _ rfl _ _ _ _ _ _ makes key asked }

/-- A deployment over that transport, at a purpose. -/
def lineAt (purpose : List UInt8) : DeploymentChoices := ⟨0, .line purpose lineUse, [], []⟩

/-- At one capacity no verifier is that of two purposes. -/
example {capacity : Nat} {verifier : Resolved}
    (carried : Catalogue.carries [turning] (lineAt [1, 2]) capacity verifier = true) :
    Catalogue.carries [turning] (lineAt [2, 1]) capacity verifier = false :=
  Bool.eq_false_iff.mpr fun other =>
    absurd (Catalogue.carries_told rfl rfl carried other).1 (by decide)

/-- At two capacities one is. -/
example : (Catalogue.verifier [turning] (lineAt [1, 2]) 1 programs).any (fun verifier =>
    Catalogue.carries [turning] (lineAt [1, 2]) 1 verifier &&
      Catalogue.carries [turning] (lineAt [2, 1]) 2 verifier) = true := by decide +kernel

end QuodLibraryTests.Catalogue
