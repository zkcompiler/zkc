module

public import QuodLibrary.Flat.Programs
public import QuodLibrary.Flat.Spec
public import Demonstrandum.Bridge.World.Worlds
import QuodLibrary.Digest.Supplied
import Demonstrandum.Semantics.Checked.Function

/-!
# What the laws of the flat code ask of a library and of fixed functions

A library that holds the unit of the flat hash at the key of a use packs and unpacks the digests
that are said by the two functions that the unit declares (`packs_of_valid`).

The laws are stated at fixed functions whose answers at the hash are the answers of the theory's
hash (`Answers`). This module gives that premise at every width of a digest. Where the vocabulary of
the flat code holds, the hash is admitted (`admitted`). The port of the hash (`port`) asks it at its
bytes (`port_hash`). So fixed functions that answer the hash by the port are the theory's answers
(`Answers.ofPort`), whatever they give at other operations. Those of the port alone
(`QuodLibrary.Commitment.portAnswers`) are such (`portAnswers_same`), and they give nothing at an
operation of the interaction, since the hash is none (`hash_plain`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Flat

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.Digest (Packs digestType digest_values)

variable {v : Vocabulary} (I : Interpretation v) {use : Key} {width : Nat}

/-- **A valid library that holds the flat hash's unit at the key of a use packs and unpacks its
digests** by the two functions that the unit declares there. -/
theorem packs_of_valid (library : Library v)
    (valid : Ownership.valid v library.declarations = true)
    (held : Digest width = library.carrier (names use).type)
    (supplied : entry library.carrier use width held ∈ library.units) :
    Packs library.interpretation (names use) width :=
  Digest.packs_of_valid library valid supplied (by decide +kernel) held fun _ => rfl

include I in
/-- Where the vocabulary of the flat code holds, the hash is admitted at no static value. -/
theorem admitted {types : List TypeDecl} {functions : List FunctionDecl}
    (holds : v.holds (space use width types functions) = true) :
    admits v (payloadHash use width) [] [] = true := by
  have whole : v.holds ⟨[], [], [payloadHash use width], []⟩ = true := by
    simp only [Vocabulary.holds, Digest.joined, vocabulary, List.all_nil, Bool.and_true,
      Bool.true_and, Bool.and_eq_true] at holds ⊢
    exact holds.2
  have value : (digestType width).hasValue = true :=
    hasValue_of_El (carrier := I.carrier) _ (cast (digest_values I.carrier width [] [])
      (fun _ => 0))
  have found : v.operationInScope? (payloadHash use width).key = some (payloadHash use width) :=
    Vocabulary.operationInScope?_of_check I.checked whole (by simp) rfl
  rw [admits, found, beq_self_eq_true]
  exact value

variable (found : v.operationInScope? (payloadHash use width).key = some (payloadHash use width))

/-- The hash asked at bytes, as an operation of the unit. -/
def hashAt (admitted : admits v (payloadHash use width) [] [] = true) (bytes : ByteArray) :
    Operation I :=
  ⟨payloadHash use width, [], [], admitted, (bytes, ())⟩

/-- The hash at bytes, read off the code's values, is the unit's operation. -/
theorem ofValues_hash (admitted : admits v (payloadHash use width) [] [] = true)
    (bytes : ByteArray) :
    Operation.ofValues I (payloadHash use width).key [] [] [.bytes bytes] =
      .ok (hashAt I admitted bytes) := by
  unfold Operation.ofValues
  rw [found_of_admits admitted]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true admitted)]
  rfl

/-- The hash is an operation of the port. -/
theorem hash_within (admitted : admits v (payloadHash use width) [] [] = true)
    (bytes : ByteArray) :
    within [(payloadHash use width).key] (hashAt I admitted bytes) = true := by
  simp only [within, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq]
  rfl

/-- The port asks the hash at its bytes. -/
theorem port_hash (admitted : admits v (payloadHash use width) [] [] = true)
    (bytes : ByteArray) :
    ((port I found).project ⟨hashAt I admitted bytes, hash_within I admitted bytes⟩).val =
      bytes.data.toList := rfl

/-- The key of the hash is not of the interaction. -/
theorem hash_plain (use : Key) (width : Nat) :
    ∀ key ∈ [(payloadHash use width).key], Core.isInteraction key = false := by
  intro key inside
  rw [List.mem_singleton.mp inside]
  exact Core.isInteraction_within use _

/-- **Fixed functions that answer the hash by the port are the theory's answers**, whatever they
give at other operations. -/
theorem Answers.ofPort (admitted : admits v (payloadHash use width) [] [] = true)
    {fixed : (operation : Operation I) → Option (El I.carrier operation.reply)}
    (answers : QueryImpl (List UInt8 →ₒ Digest width) Id)
    (ported : ∀ (operation : Operation I)
      (inside : within [(payloadHash use width).key] operation = true),
      fixed operation = some (cast ((port I found).project ⟨operation, inside⟩).property
        (answers ((port I found).project ⟨operation, inside⟩).val))) :
    Answers I use width fixed answers := by
  intro bytes
  have asked := port_hash I found admitted bytes
  have given := ported _ (hash_within I admitted bytes)
  generalize (port I found).project
    ⟨hashAt I admitted bytes, hash_within I admitted bytes⟩ = projected at asked given
  obtain ⟨input, same⟩ := projected
  dsimp only at asked given
  subst asked
  unfold askAt
  rw [ofValues_hash I admitted]
  dsimp only
  rw [simulateQ_map, simulateQ_perform]
  change encode I.carrier _ <$> fixed (hashAt I admitted bytes) = _
  rw [given]
  rfl

/-- The fixed functions of the port's answers are the theory's answers. -/
theorem portAnswers_same (admitted : admits v (payloadHash use width) [] [] = true)
    (answers : QueryImpl (List UInt8 →ₒ Digest width) Id) :
    Answers I use width (portAnswers I (port I found) answers) answers :=
  Answers.ofPort I found admitted answers fun _ inside =>
    dite_eq_left_of_eq_true (eq_true inside)

end QuodLibrary.Flat
