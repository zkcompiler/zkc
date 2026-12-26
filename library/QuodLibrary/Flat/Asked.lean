module

public import QuodLibrary.Flat.Programs
public import Demonstrandum.Bridge.World.Worlds

/-!
# Fixed functions that answer the flat hash as the theory's

The laws of the flat code are stated at fixed functions whose answers at the hash are the answers
of the theory's hash (`Answers`). This module gives that premise at every width of a digest. Where
the vocabulary of the flat code holds, the hash is admitted (`admitted`). The port of the hash
asks it at its bytes (`port`, `port_hash`). So fixed functions that answer the hash by the port,
as `portAnswers` does, are the theory's answers (`Answers.ofPort`, `portAnswers_same`), and those
of `portAnswers` give nothing at an operation of the interaction (`portAnswers_quiet`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Flat

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibrary.HashTree (Digest digestType D digestIs digest_values)

variable {v : Vocabulary} (I : Interpretation v) {use : Key} {width : Nat}

include I in
/-- Where the vocabulary of the flat code holds, the hash is admitted at no static value. -/
theorem admitted {types : List TypeDecl} {functions : List FunctionDecl}
    (holds : v.holds (vocabulary use width types functions) = true) :
    admits v (payloadHash use width) [] [] = true := by
  have whole : v.holds ⟨[], [], [payloadHash use width], []⟩ = true := by
    simp only [Vocabulary.holds, vocabulary, List.all_nil, Bool.and_true, Bool.true_and,
      Bool.and_eq_true] at holds ⊢
    exact holds.2
  have value : (digestType width).hasValue = true :=
    hasValue_of_El (carrier := I.carrier) _ (cast (digest_values I.carrier width [] [])
      (fun _ => 0))
  have found : v.operationInScope? (payloadHash use width).key = some (payloadHash use width) :=
    Vocabulary.operationInScope?_of_check I.checked whole (by simp) rfl
  rw [admits, found, beq_self_eq_true]
  exact value

variable (found : v.operationInScope? (payloadHash use width).key = some (payloadHash use width))

/-- **The port of the flat hash**: the hash of a payload, asked at its bytes. -/
def port : Ideal.Port I [(payloadHash use width).key] (List UInt8) (Digest width) where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key (payloadHash use width) d ns ts admitted found inside
    subst d
    exact ⟨(show ByteArray × Unit from args).1.data.toList, digest_values I.carrier width ns _⟩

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

/-- The fixed functions of answers of the hash: the hash has the answer at what the port asks,
and no other operation has one. -/
def portAnswers (answers : QueryImpl (List UInt8 →ₒ Digest width) Id) (operation : Operation I) :
    Option (El I.carrier operation.reply) :=
  if inside : within [(payloadHash use width).key] operation = true then
    let asked := (port I found).project ⟨operation, inside⟩
    some (cast asked.property (answers asked.val))
  else none

/-- Those fixed functions give nothing at an operation of the interaction. -/
theorem portAnswers_quiet (answers : QueryImpl (List UInt8 →ₒ Digest width) Id)
    (operation : Operation I) (is : Core.isInteraction operation.declaration.key = true) :
    portAnswers I found answers operation = none := by
  unfold portAnswers
  refine dite_eq_right_of_eq_false (eq_false fun inside => ?_)
  rw [within, List.contains_iff_mem] at inside
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rw [inside, show Core.isInteraction (payloadHash use width).key = false from
    Core.isInteraction_within use _] at is
  cases is

/-- **Fixed functions that answer the hash by the port are the theory's answers.** -/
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

/-- The fixed functions of answers of the hash are the theory's answers. -/
theorem portAnswers_same (admitted : admits v (payloadHash use width) [] [] = true)
    (answers : QueryImpl (List UInt8 →ₒ Digest width) Id) :
    Answers I use width (portAnswers I found answers) answers :=
  Answers.ofPort I found admitted answers fun _ inside =>
    dite_eq_left_of_eq_true (eq_true inside)

end QuodLibrary.Flat
