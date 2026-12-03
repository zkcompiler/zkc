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
it was given, and its entry is the protocol that the declaration names. Every record meets
`Statements.completeOnARun` (`lines_completeOnARun`, by `Lines.complete_on_run`) and
`Statements.completeOnEveryPath` (`lines_completeOnEveryPath`, by `Lines.complete`).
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
  · simp [Resolution.refuse] at checked
  · split at checked
    · split at checked
      · cases checked; rfl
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

/-- The entry of a declaration that is made into a scheme with a proof is the protocol that
the declaration names. -/
theorem Declaration.made_proved_key {a : Admitted V} {declaration : Declaration}
    {entry : ProtocolHeader V} {callee : Member a.program.headers.protocols entry}
    {transcript : Option (ModuleRef × Option (List Nat) × List (Key × Nat))}
    (made : declaration.made a = .ok (.proved entry callee transcript)) :
    entry.key = declaration.entry := by
  unfold Declaration.made at made
  split at made
  · simp [Resolution.refuse] at made
  · rename_i found callee' located
    have key := Typed.findProtocol_key located
    split at made
    · simp [Resolution.refuse] at made
    · split at made
      · split at made
        · simp [Resolution.refuse] at made
        · split at made
          · simp [Resolution.refuse] at made
          · cases made
      · split at made
        · simp [Resolution.refuse] at made
        · cases made; exact key
      · cases made; exact key

/-- `Declaration.resolve` satisfies `Statements.resolveKeeps`. -/
theorem declarationResolve_resolveKeeps (enc : VocabEncoder V) (c : Functions V)
    (hres : c.resolve = Declaration.resolve enc) : Statements.resolveKeeps c := by
  intro a declaration L resolved
  rw [hres] at resolved
  unfold Declaration.resolve at resolved
  split at resolved
  · cases resolved
  · cases resolved
  · rename_i entry callee transcript made
    cases given : resolveProved enc a declaration entry callee transcript with
    | error refusal => rw [given] at resolved; simp [Except.map] at resolved
    | ok L' =>
        rw [given] at resolved
        simp only [Except.map, Except.ok.injEq, Option.some.injEq] at resolved
        subst resolved
        obtain ⟨sameProgram, sameDeclaration, sameEntry⟩ :=
          resolveProved_data enc a declaration entry callee transcript given
        exact ⟨sameProgram, sameDeclaration, sameEntry ▸ Declaration.made_proved_key made⟩

/-- **Every resolved scheme is complete on a run**: `Lines.complete_on_run` holds of every
record, so `Statements.completeOnARun` holds of whatever resolves declarations into
records. -/
theorem lines_completeOnARun (c : Functions V) : Statements.completeOnARun c :=
  fun _ _ L _ plain M world values source k lawful within once aborts _ _ run crosses
      recovers =>
    L.complete_on_run M world values source k plain lawful within once aborts run crosses
      recovers

/-- **Every resolved scheme with no samples ends in one of the three ways of `Lines.Outcome`
where its protocol is complete on every path at each number of its attempts**:
`Lines.complete` holds of every record. -/
theorem lines_completeOnEveryPath (c : Functions V) : Statements.completeOnEveryPath c :=
  fun _ _ L _ plain M values source post lawful once statement complete =>
    L.complete M plain lawful once values source post statement complete

end Zkc.Core
