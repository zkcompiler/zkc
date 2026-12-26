module

public import Demonstrandum.Bridge.World.Held
public import QuodLibrary.Hash.Spec
public import QuodLibrary.HashTree.Spec
public import QuodLibrary.MessageHash.Spec
public import QuodLibraryTests.Hash.Shared

/-!
# Which random functions of the library remember

A random function remembers what it answered, and nothing else, where no two operations ask it at
one input, and nowhere else (`Ideal.Port.remembers_iff`). These of the library do:

- the hash of a line (`QuodLibrary.Transport.linePort_apart`);
- the hash of a claim and a commitment (`hash_remembers`);
- the hash of a group element and a message (`message_remembers`);
- the two hashes of a tree on one function (`tree_remembers`): a leaf is asked at bytes and a node
  at two digests, so no input is of both.

The function of the assembly `Shared.shared` does not (`shared_does_not`): two operations ask it at
the same bytes. Once it answered one of them it holds that answer for the other too, which nobody
asked.
-/

namespace QuodLibraryTests.Hash.Remembers

open Quod.Datum Demonstrandum OracleSpec OracleComp

public section

section

variable {v : Vocabulary} {I : Interpretation v}

/-- An operation of a declaration that takes no naturals and no types is given by its arguments. -/
private theorem exists_arguments {declaration : OperationDecl}
    (none : declaration.statics = ⟨0, []⟩)
    (found : v.operationInScope? declaration.key = some declaration) (operation : Operation I)
    (inside : within [declaration.key] operation = true) :
    ∃ (admitted : _) (arguments : _), operation = ⟨declaration, [], [], admitted, arguments⟩ := by
  obtain ⟨given, naturals, types, admitted, arguments⟩ := operation
  obtain rfl := declaration_of_key declaration given naturals types admitted found inside
  have sizes := admitted
  simp only [admits, Bool.and_eq_true, beq_iff_eq, none] at sizes
  obtain rfl := List.eq_nil_of_length_eq_zero sizes.1.1.2
  obtain rfl := List.eq_nil_of_length_eq_zero (length_of_admitsTypes _ _ sizes.1.2)
  exact ⟨admitted, arguments, rfl⟩

open QuodLibrary.Hash in
/-- The hash of a claim and a commitment remembers. -/
theorem hash_remembers [DecidableEq (Element I)] [SampleableType (Element I)]
    (found : v.operationInScope? challenge.key = some challenge) :
    (port I found).world.Remembers :=
  (port I found).remembers fun ⟨_, inside⟩ ⟨_, inside'⟩ same => by
    obtain ⟨_, ⟨⟨_, _, _, _, ⟨⟩⟩, ⟨_, _, ⟨⟩⟩, ⟨⟩⟩, rfl⟩ := exists_arguments rfl found _ inside
    obtain ⟨_, ⟨⟨_, _, _, _, ⟨⟩⟩, ⟨_, _, ⟨⟩⟩, ⟨⟩⟩, rfl⟩ := exists_arguments rfl found _ inside'
    cases same
    rfl

open QuodLibrary.MessageHash in
/-- The hash of a group element and a message remembers. -/
theorem message_remembers [DecidableEq (Element I)] [SampleableType (Scalar I)]
    (found : v.operationInScope? challenge.key = some challenge) :
    (port I found).world.Remembers :=
  (port I found).remembers fun ⟨_, inside⟩ ⟨_, inside'⟩ same => by
    obtain ⟨_, ⟨_, _, ⟨⟩⟩, rfl⟩ := exists_arguments rfl found _ inside
    obtain ⟨_, ⟨_, _, ⟨⟩⟩, rfl⟩ := exists_arguments rfl found _ inside'
    cases same
    rfl

open QuodLibrary.HashTree in
/-- The two hashes of a tree remember as one random function. -/
theorem tree_remembers {use : Key} {width : Nat}
    (leafFound : v.operationInScope? (leafHash use width).key = some (leafHash use width))
    (nodeFound : v.operationInScope? (nodeHash use width).key = some (nodeHash use width)) :
    (treePort I leafFound nodeFound).world.Remembers := by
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
  refine port.remembers fun ⟨_, inside⟩ ⟨_, inside'⟩ same => ?_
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

end

/-- **The services of `Shared.shared` do not remember**: two operations ask its function at one
input. -/
theorem shared_does_not :
    ¬ ∀ service ∈ Shared.shared.model.ideals, service.world.Remembers := fun remembers => by
  have apart := Shared.paired.remembers_iff.mp (remembers _ (List.mem_singleton.mpr rfl))
  have same := apart ⟨Shared.one .empty, rfl⟩ ⟨Shared.two .empty, rfl⟩ rfl
  exact absurd (congrArg (·.val.declaration.key) same) (by decide)

end

end QuodLibraryTests.Hash.Remembers
