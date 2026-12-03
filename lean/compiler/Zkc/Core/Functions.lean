module

public import Zkc.Core.Run.Run
public import Zkc.Core.Scheme.Resolve
public import Zkc.Core.Format.Canonical

@[expose] public section

/-!
The functions of the core, with their types, as a record: what the statements of
`Statements.lean` are about. For a program of functions, elaboration, admission and the check of
one definition are built as definitions (`Admission/`), as are the canonical format, the
resolution of a scheme, its identity and the executor of a process; the erasure of a role's
code and the scheduler are still to be built. An
admitted program and a scheme's lines are data, and what is said of them is defined over that
data in the other modules of the core.
-/

namespace Zkc.Core

/-! ## The functions to be built -/

/-- The functions of elaboration, admission, the resolution of a scheme and execution. The erased form of a
typed program is the definition `erase`. The named elaborator is
`elaborateProgram`. The definition checks and admission use the function analysis. -/
structure Functions (V : Vocabulary) where
  /-- The typed program of a program by names, of functions and protocols; the refusals of
  elaboration. -/
  elaborate : NamedProgram V → Except (List (DefinitionRefusal V)) (Typed V)
  /-- The erased form of a role's code, in a context of names. -/
  eraseRole : ∀ {hs : Headers V} (r : Role) {Γ : Ctx (LTy V)} {outs : List (LTy V)},
    Term (roleDialect V hs r) Γ outs → Region (RoleRaw V) (List Role)
  /-- The canonical format of a type, in bytes: the composition over the canonical natural and
  the formats of the nominal carriers that a model with codecs gives. -/
  format : ∀ (M : Model V), Codecs M → ∀ τ : V.Ty, Format CanonicalRefusal Nat (M.Val τ)
  /-- Admission: elaboration, then the check of facts. -/
  admit : NamedProgram V → Association → Except (List (AdmissionRefusal V)) (Admitted V)
  /-- The check of one definition against the headers of those before it: what `admit` does
  for each definition, and what a frontend calls while a program is being written. It gives
  the headers with the definition's. -/
  check : Headers V → Definition V → Except (List (AdmissionRefusal V)) (Headers V)
  /-- The resolution of a scheme's declaration against an admitted program: its lines, none
  for an interactive scheme, or the check that refuses it. -/
  resolve : Admitted V → Declaration → Except Resolution.Refusal (Option (Lines V))
  /-- The identity of a scheme: what its proofs and its transcript are bound to. -/
  identity : Admitted V → Declaration → List Nat
  /-- The executor: a role's process in a world, to a limit of steps. It reports how the run
  ended and what the role did. A deployed role of a scheme is such a process. -/
  run : ∀ (M : Model V), Role → ∀ {B : Type}, Process (RSig M) Stop B → Source M →
    Nat → Outcome B × List (Happened M)
  /-- The scheduler: the roles of a protocol together, each on its part of the inputs, over
  the network, to a limit of steps. It reports the record of the execution and, for each role,
  how it ended. -/
  schedule : ∀ (p : Typed V) (M : Model V) (hdr : ProtocolHeader V)
    (_ : Member p.headers.protocols hdr), (∀ r, HList (RV M r) hdr.ins) → Source M → Nat →
      List (Happened M) × (∀ r, Outcome (HList (RV M r) hdr.outs))

end Zkc.Core
