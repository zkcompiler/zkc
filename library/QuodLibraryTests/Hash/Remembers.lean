module

public import Demonstrandum.Bridge.World.Held
public import QuodLibrary.Hash.Spec
public import QuodLibrary.MessageHash.Spec
public import QuodLibraryTests.Hash.Shared

/-!
# Which random functions of the library remember

A random function remembers what it answered, and nothing else, where no two operations ask it at
one input, and nowhere else (`Ideal.Port.remembers_iff`). Those of the units of the catalogue do,
which is a part of what is asked of a unit (`PlacedUnit.Lawful`). So do two hashes that no unit of
it declares: that of a claim and a commitment (`hash_remembers`), and that of a group element and a
message (`message_remembers`).

The function of the assembly `Shared.shared` does not (`shared_does_not`): two operations ask it at
the same bytes. Once it answered one of them it holds that answer for the other too, which nobody
asked.
-/

namespace QuodLibraryTests.Hash.Remembers

open Quod.Datum Demonstrandum OracleSpec OracleComp

public section

section

variable {v : Vocabulary} {I : Interpretation v}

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
