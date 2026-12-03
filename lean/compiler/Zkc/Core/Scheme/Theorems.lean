module

public import Zkc.Core.Statements
import Zkc.Core.Scheme.Identity
import Zkc.Core.Scheme.Resolve

public section

/-!
The statements about a scheme's identity and resolution that are proved.

`schemeIdentity` meets `Statements.identityReads`: it reads the declaration and the erased
definitions that the entry and the declaration reach. `Declaration.resolve` meets
`Statements.resolveKeeps`: the record that it gives holds the program and the declaration that
it was given, and its entry is the protocol that the declaration names.
-/

namespace Zkc.Core

variable {V : Vocabulary}

/-- `schemeIdentity` satisfies `Statements.identityReads`. -/
theorem schemeIdentity_identityReads (enc : VocabEncoder V) (c : Functions V)
    (hid : c.identity = schemeIdentity enc) : Statements.identityReads c := by
  intro a a' declaration same
  rw [hid]
  unfold schemeIdentity
  rw [same]

/-- A record that passed its checks holds the data that was checked. -/
theorem Lines.Data.checked_toData {D : Lines.Data V} {L : Lines V}
    (checked : D.checked = .ok L) : L.toData = D := by
  unfold Lines.Data.checked at checked
  split at checked
  · split at checked
    · split at checked
      · simp [Resolution.refuse] at checked
      · split at checked
        · split at checked
          · cases checked; rfl
          · simp [Resolution.refuse] at checked
        · simp [Resolution.refuse] at checked
    · simp [Resolution.refuse] at checked
  · simp [Resolution.refuse] at checked

/-- The record of a scheme with a proof holds the program, the declaration and the entry that
it was resolved from. -/
theorem resolveProved_data (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (entry : ProtocolHeader V) (callee : Member a.program.headers.protocols entry)
    (tag : Option (ModuleRef × Option (List Nat) × List (Key × Nat))) {L : Lines V}
    (resolved : resolveProved enc a declaration entry callee tag = .ok L) :
    L.admitted = a ∧ L.declaration = declaration ∧ L.entry = entry := by
  unfold resolveProved at resolved
  simp only [bind, Except.bind, Resolution.refuse] at resolved
  repeat' split at resolved
  all_goals first
    | (cases resolved; done)
    | (rw [Lines.Data.checked_toData resolved]; exact ⟨rfl, rfl, rfl⟩)

/-- `Declaration.resolve` satisfies `Statements.resolveKeeps`. -/
theorem declarationResolve_resolveKeeps (enc : VocabEncoder V) (c : Functions V)
    (hres : c.resolve = Declaration.resolve enc) : Statements.resolveKeeps c := by
  intro a declaration L resolved
  rw [hres] at resolved
  unfold Declaration.resolve at resolved
  split at resolved
  · simp [Resolution.refuse] at resolved
  · rename_i entry callee found
    have key : entry.key = declaration.entry := Typed.findProtocol_key found
    have proved : ∀ tag,
        (resolveProved enc a declaration entry callee tag).map some = .ok (some L) →
        L.admitted = a ∧ L.declaration = declaration ∧ L.entry.key = declaration.entry := by
      intro tag mapped
      cases given : resolveProved enc a declaration entry callee tag with
      | error refusal => rw [given] at mapped; simp [Except.map] at mapped
      | ok L' =>
          rw [given] at mapped
          simp only [Except.map, Except.ok.injEq, Option.some.injEq] at mapped
          subst mapped
          obtain ⟨sameProgram, sameDeclaration, sameEntry⟩ :=
            resolveProved_data enc a declaration entry callee tag given
          exact ⟨sameProgram, sameDeclaration, sameEntry ▸ key⟩
    split at resolved
    · simp [Resolution.refuse] at resolved
    · split at resolved
      · split at resolved
        · simp [Resolution.refuse] at resolved
        · split at resolved
          · simp [Resolution.refuse] at resolved
          · simp at resolved
      · split at resolved
        · simp [Resolution.refuse] at resolved
        · exact proved _ resolved
      · exact proved _ resolved

end Zkc.Core
