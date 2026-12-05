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
by further definitions therefore holds each definition of the other with the same meaning
(`Typed.Extends`), and so does every program that admission returns for a stored program whose
first definitions elaborate to the other (`admitted_extends`): a statement about the first
definitions of a stored program, proved of their elaboration alone, holds of the program that
admission returns for the whole.

A definition's meaning is unchanged by definitions *after* it. That a meaning depends only on
what the definition reaches is not stated here.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-! ## A definition found by its own key -/

/-- The protocols of a program have distinct keys. -/
theorem Typed.distinctProtocols (p : Typed V) : (p.headers.protocols.map (·.key)).Nodup :=
  (List.nodup_append.mp p.distinct).2.1

/-- The functions of a program have distinct keys. -/
theorem Typed.distinctFns (p : Typed V) : (p.headers.fns.map (·.key)).Nodup :=
  (List.nodup_append.mp p.distinct).1

/-- A protocol of a program is the protocol found with its key. -/
theorem Typed.findProtocol_member (p : Typed V) {hdr : ProtocolHeader V}
    (x : Member p.headers.protocols hdr) : p.findProtocol hdr.key = some ⟨hdr, x⟩ := by
  unfold Typed.findProtocol
  rw [Member.withKey_key (fun hdr : ProtocolHeader V => hdr.key) x p.distinctProtocols]
  rfl

/-- A function of a program is the definition found with its key. -/
theorem Typed.find_fn (p : Typed V) {hdr : FnHeader V} (x : Member p.headers.fns hdr) :
    p.find hdr.key = some (.fn x) := by
  have absent : hdr.key ∉ p.headers.protocols.map (·.key) := fun among =>
    (List.nodup_append.mp p.distinct).2.2 _
      (Member.key_mem (fun hdr : FnHeader V => hdr.key) x) _ among rfl
  unfold Typed.find Headers.find
  rw [Member.withKey_key (fun hdr : FnHeader V => hdr.key) x p.distinctFns,
    Member.withKey_absent (fun hdr : ProtocolHeader V => hdr.key) hdr.key absent]
  rfl

/-- A protocol of a program is the definition found with its key. -/
theorem Typed.find_protocol (p : Typed V) {hdr : ProtocolHeader V}
    (x : Member p.headers.protocols hdr) : p.find hdr.key = some (.protocol x) := by
  have absent : hdr.key ∉ p.headers.fns.map (·.key) := fun among =>
    (List.nodup_append.mp p.distinct).2.2 _ among _
      (Member.key_mem (fun hdr : ProtocolHeader V => hdr.key) x) rfl
  unfold Typed.find Headers.find
  rw [Member.withKey_key (fun hdr : ProtocolHeader V => hdr.key) x p.distinctProtocols,
    Member.withKey_absent (fun hdr : FnHeader V => hdr.key) hdr.key absent]
  rfl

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

/-- **The program of an admission extends the program that its first definitions elaborate
to.** A module that elaborates the first definitions of a stored program by names states,
of every admission of the whole, each of those definitions with its meaning. -/
theorem admitted_extends {named : NamedProgram V} {assoc : Association} {a : Admitted V}
    {count : Nat} {installed : Typed V} (accepted : admit named assoc = .ok a)
    (same : ElaboratedFrom .empty (named.definitions.take count) installed) :
    installed.Extends a.program := by
  have found : elaborateFrom .empty named.definitions = .ok a.program :=
    admitFrom_elaborates _ _ _ _ _ _ (admit_ok accepted).1
  rw [← List.take_append_drop count named.definitions, elaborateFrom_append, same.elaborates]
    at found
  exact Typed.extends_of_elaborateFrom _ found

end

end Zkc.Core
