module

public import Zkc.Core.Admission.Admit
public import Zkc.Core.Meaning.Program
import Zkc.Core.Admission.Theorems

@[expose] public section

/-!
A program that extends another: the definitions of the first, and more after them.

The tables of a program's definitions recur on the definitions before each one
(`Meaning/Program.lean`), so a definition that is added to a program does not change the
meaning of a definition that the program already has. A program that elaborates from another
by further definitions therefore holds each definition of the other with the same header and
the same meaning (`Typed.Extends`).

The program that admission returns for a stored program is what the rest of its definitions
elaborate to after the program of the first (`admitted_continues`), so it extends that program
(`admitted_extends`): a statement about the header or a meaning of one of the first
definitions (`roleMeaning`, `protocolMeaning`, `protocolMarked`, `fnMeaning`), proved of their
elaboration alone, holds of the same definition in the program of the admission.

What `Typed.Extends` does not carry: the bounds of loops and the annotation that admission
returns, a definition's body, entry, notes and what it reaches, and what admission decides of
the whole program. Those start from `admitted_continues`, with which the stored form of the
admitted program is that of the first definitions and then the rest
(`erase_elaborateFrom`).

A definition's meaning is unchanged by definitions *after* it. That a meaning depends only on
what the definition reaches is not stated here.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-! ## Extension -/

/-- **A program that extends another.** Each protocol and each function of `p` is a definition
of `q` with the same header and, under every model, the same meaning: the program of each
role, the process of all roles with the record of its run, the process with the marks of its
attempts, and the process of a function. -/
structure Typed.Extends (p q : Typed V) : Prop where
  protocol : ∀ {hdr : ProtocolHeader V} (x : Member p.headers.protocols hdr),
    ∃ y : Member q.headers.protocols hdr,
      (∀ M : Model V, roleMeaning M q y = roleMeaning M p x) ∧
      (∀ M : Model V, protocolMeaning M q y = protocolMeaning M p x) ∧
      (∀ M : Model V, protocolMarked M q y = protocolMarked M p x)
  fn : ∀ {hdr : FnHeader V} (x : Member p.headers.fns hdr),
    ∃ y : Member q.headers.fns hdr, ∀ M : Model V, fnMeaning M q y = fnMeaning M p x

/-- A program extends itself. -/
theorem Typed.Extends.refl (p : Typed V) : p.Extends p :=
  ⟨fun x => ⟨x, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun x => ⟨x, fun _ => rfl⟩⟩

/-- An extension of an extension. -/
theorem Typed.Extends.trans {p q r : Typed V} (first : p.Extends q) (second : q.Extends r) :
    p.Extends r where
  protocol x := by
    obtain ⟨y, role, whole, marked⟩ := first.protocol x
    obtain ⟨z, role', whole', marked'⟩ := second.protocol y
    exact ⟨z, fun M => (role' M).trans (role M), fun M => (whole' M).trans (whole M),
      fun M => (marked' M).trans (marked M)⟩
  fn x := by
    obtain ⟨y, same⟩ := first.fn x
    obtain ⟨z, same'⟩ := second.fn y
    exact ⟨z, fun M => (same' M).trans (same M)⟩

unseal roleMeaning protocolMeaning protocolMarked fnMeaning in
/-- **A program with one more definition extends it**: a table of the longer program at a
definition before the added one is the shorter program's table. -/
theorem Typed.extends_add (p : Typed V) (elaborated : Elaborated V p.headers) :
    p.Extends (p.add elaborated) := by
  cases elaborated with
  | fn hdr inputs body ok fresh notes =>
      exact ⟨fun x => ⟨x, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
        fun x => ⟨.tail x, fun _ => rfl⟩⟩
  | protocol hdr inputs body ok fresh =>
      exact ⟨fun x => ⟨.tail x, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
        fun x => ⟨x, fun _ => rfl⟩⟩

/-- The program that further definitions elaborate to, after a program, extends it. -/
theorem Typed.extends_of_elaborateFrom : ∀ (definitions : List (Definition V)) {p q : Typed V},
    elaborateFrom p definitions = .ok q → p.Extends q
  | [], p, q, elaborates => by
      cases (Except.ok.inj elaborates : p = q)
      exact .refl p
  | definition :: rest, p, q, elaborates => by
      simp only [elaborateFrom] at elaborates
      cases first : elaborateDefinition p.headers definition with
      | error refusals => simp [first, Except.bind] at elaborates
      | ok elaborated =>
          rw [first] at elaborates
          exact (p.extends_add elaborated).trans (extends_of_elaborateFrom rest elaborates)

/-- Definitions that elaborate one after another, from a program to a program, extend it. -/
theorem ElaboratedFrom.toExtends {p q : Typed V} {definitions : List (Definition V)}
    (chain : ElaboratedFrom p definitions q) : p.Extends q :=
  Typed.extends_of_elaborateFrom definitions chain.elaborates

/-- **The program of an admission is what the rest of the stored definitions elaborate to,
after the program of the first.** The first `count` definitions of the stored program elaborate
to `installed`; the definitions after them elaborate, from `installed`, to the program that
admission returns. -/
theorem admitted_continues {named : NamedProgram V} {assoc : Association} {a : Admitted V}
    {count : Nat} {installed : Typed V} (accepted : admit named assoc = .ok a)
    (same : ElaboratedFrom .empty (named.definitions.take count) installed) :
    elaborateFrom installed (named.definitions.drop count) = .ok a.program := by
  have found : elaborateFrom .empty named.definitions = .ok a.program :=
    admitFrom_elaborates _ _ _ _ _ _ (admit_ok accepted).1
  rw [← List.take_append_drop count named.definitions, elaborateFrom_append, same.elaborates]
    at found
  exact found

/-- **The program of an admission extends the program that its first definitions elaborate
to.** A module that elaborates the first definitions of a stored program by names states,
of every admission of the whole, each of those definitions with its header and its meanings. -/
theorem admitted_extends {named : NamedProgram V} {assoc : Association} {a : Admitted V}
    {count : Nat} {installed : Typed V} (accepted : admit named assoc = .ok a)
    (same : ElaboratedFrom .empty (named.definitions.take count) installed) :
    installed.Extends a.program :=
  Typed.extends_of_elaborateFrom _ (admitted_continues accepted same)

end

end Zkc.Core
