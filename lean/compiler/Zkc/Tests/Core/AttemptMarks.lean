import Zkc.Core.Projection.AtAttempt
import Zkc.Tests.Core.Shapes
import Zkc.Core.Program.Conditions

/-!
The marks of an attempt, on a typed protocol whose body reads the attempt's number.

The protocol is the attempt of `Shapes.lean`, as the only definition of a program of two roles:
the first role's attempt asks a service with the attempt's number and aborts unless the answer
is below the number; the second role takes no part. Its marked process begins the attempt as an
event, and at every number the request carries that number (`number_reaches_request`); so does
the owner's program (`number_reaches_owner`). Both roles are projections of the marked process
(`owner_projects`, `other_projects`), and resolved as written it is the protocol's meaning
(`resolved_as_written`). Resolved at the attempt `j`, the request carries `j` (`request_at`), the
owner's attempt `j` is its projection (`owner_at`) and so is the other role (`other_at`).
-/

namespace Zkc.Core.AttemptMarksTests
open Zkc.Core Zkc.Core.Shapes

unseal Zkc.Core.roleMeaning Zkc.Core.protocolMeaning

abbrev header : ProtocolHeader plain := ⟨⟨0⟩, 2, [], [nat [0]], shapeOf attempt⟩

def defs : Defs plain ⟨[], [header]⟩ :=
  .protocol header .nil attempt
    ⟨by simp [Within, ProtocolOp.Within, attempt, header],
     by decide,
     by simp [Enclosed, attempt],
     (Term.repeatedAddress_eq_none _).mp (by decide +kernel),
     rfl,
     by unfold Term.UsedOnce; decide +kernel,
     by decide +kernel,
     (Term.rebound_eq_none _ _).mp (by decide +kernel)⟩
    .nil

def program : Typed plain := ⟨⟨[], [header]⟩, defs, by decide⟩

/-- **The number reaches the body, in the protocol's marked process**: the first effect is the
beginning of the first role's attempt, and at every number the body's request to the service
carries that number. -/
theorem number_reaches_request (n : Nat) :
    ∃ k k', protocolMarked plainModel program Member.head [] .nil =
        .call (.begin 0 ⟨[], ⟨1⟩⟩) k ∧
      k n = .call (.event (.given (.request ⟨9⟩) 0 [] ⟨[], ⟨2⟩⟩ [.nat] (.cons n .nil) .nat)) k' :=
  ⟨_, _, rfl, rfl⟩

/-- And in the owner's program: it begins the attempt, and at every number it asks the service
with that number. -/
theorem number_reaches_owner (n : Nat) :
    ∃ k k', roleMeaning plainModel program Member.head 0 [] .nil = .call (.begin ⟨[], ⟨1⟩⟩) k ∧
      k n = .call (.own (.request ⟨9⟩) [] ⟨[], ⟨2⟩⟩ [.nat] (.cons n .nil) .nat) k' :=
  ⟨_, _, rfl, rfl⟩

/-- **The projection theorem with marks, applied**: the owner's program is a projection of the
marked process, the two beginnings related at every number. -/
theorem owner_projects :
    MProj plainModel 0 (fun out mine => mine = hideAll plainModel 0 out)
      (protocolMarked plainModel program Member.head [] .nil)
      (roleMeaning plainModel program Member.head 0 [] .nil) :=
  projectionMarked plainModel program Member.head 0 [] .nil

/-- The role that takes no part is a projection of it as well. -/
theorem other_projects :
    MProj plainModel 1 (fun out mine => mine = hideAll plainModel 1 out)
      (protocolMarked plainModel program Member.head [] .nil)
      (roleMeaning plainModel program Member.head 1 [] .nil) :=
  projectionMarked plainModel program Member.head 1 [] .nil

/-- **Resolved as the protocol as written does, the marked process is the protocol's meaning**:
the request then carries the number `0`. -/
theorem resolved_as_written :
    Marked.plain plainModel (protocolMarked plainModel program Member.head [] .nil) =
      (protocolMeaning plainModel program Member.head [] .nil).map Prod.fst :=
  protocolMarked_plain plainModel program Member.head [] .nil

/-- The site of the attempt. -/
def site : Site := ⟨[], ⟨1⟩⟩

/-- **The protocol at the attempt `j`**: the marks of the attempt resolved at `j`, its first
event is the request with the number `j`. -/
theorem request_at (j : Nat) :
    ∃ k, Marked.atAttempt plainModel site 0 j
        (protocolMarked plainModel program Member.head [] .nil) =
      .call (.given (.request ⟨9⟩) 0 [] ⟨[], ⟨2⟩⟩ [.nat] (.cons j .nil) .nat) k :=
  ⟨_, rfl⟩

/-- **The owner's attempt `j` is a projection of the protocol at the attempt `j`**, for this
body that reads its number, at every `j`. -/
theorem owner_at (j : Nat) :
    Proj plainModel 0 (fun out mine => mine = hideAll plainModel 0 out)
      (Marked.atAttempt plainModel site 0 j
        (protocolMarked plainModel program Member.head [] .nil))
      (once plainModel site j (roleMeaning plainModel program Member.head 0 [] .nil)) :=
  projectionAt plainModel program Member.head site 0 j [] .nil

/-- And the role that takes no part, as it is. -/
theorem other_at (j : Nat) :
    Proj plainModel 1 (fun out mine => mine = hideAll plainModel 1 out)
      (Marked.atAttempt plainModel site 0 j
        (protocolMarked plainModel program Member.head [] .nil))
      (roleMeaning plainModel program Member.head 1 [] .nil) :=
  projectionAtOther plainModel program Member.head site (by decide) j [] .nil

#print axioms request_at
#print axioms owner_at
#print axioms other_at
#print axioms number_reaches_request
#print axioms number_reaches_owner
#print axioms owner_projects
#print axioms other_projects
#print axioms resolved_as_written

end Zkc.Core.AttemptMarksTests
