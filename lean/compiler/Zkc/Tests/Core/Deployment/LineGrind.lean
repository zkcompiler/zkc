import Zkc.Core.Scheme.Lines

/-!
A grind line used by the line-composition and retry tests (`LineLists`, `LineRetries`): before a
guarded coin of the verifier that the prover hears, the prover draws a coin of its own and gives
it to the verifier, both at the coin's occurrence under the line's key. Kept in its own leaf
module so test modules sharing `Grind` do not depend on the heavier `Lines`/`LineShapes` chain.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

section
variable {V : Vocabulary} {M : Model V}

/-- **The grind on the protocol**: before a guarded coin of the verifier that the prover hears,
the prover owns a nonce that nobody hears and gives it to the verifier, both under the line's
frame at the coin's occurrence. -/
def Grind.onProtocol (guarded : Site → Bool) (nonceLaw : V.LawKey) (nonceTy : V.Ty) (key : Key)
    (prover verifier : Role) : Channel (GSig M) (GSig M) (List Role × Stop) Unit where
  clause
    | .given (.coin law) owner hearers at_ ins payload τ, u =>
        if owner = verifier ∧ prover ∈ hearers ∧ guarded at_.site = true then
          .call (.given (.coin nonceLaw) prover [] (at_.under (.line key)) [] .nil nonceTy)
            fun n =>
          .call (.flow .message prover [verifier] (at_.under (.line key)) nonceTy n) fun _ =>
          .call (.given (.coin law) owner hearers at_ ins payload τ) fun v => .done (v, u)
        else .call (.given (.coin law) owner hearers at_ ins payload τ) fun v => .done (v, u)
    | .given (.request s) owner hearers at_ ins payload τ, u =>
        .call (.given (.request s) owner hearers at_ ins payload τ) fun v => .done (v, u)
    | .flow kind giver getters at_ τ x, u =>
        .call (.flow kind giver getters at_ τ x) fun r => .done (r, u)

/-- **On the prover**: before hearing a guarded coin of the verifier, it owns the nonce and
gives it to the verifier. -/
def Grind.onProver (guarded : Site → Bool) (nonceLaw : V.LawKey) (nonceTy : V.Ty) (key : Key)
    (verifier : Role) : Channel (RSig M) (RSig M) Stop Unit where
  clause
    | .hear (.coin law) owner at_ τ, u =>
        if owner = verifier ∧ guarded at_.site = true then
          .call (.own (.coin nonceLaw) [] (at_.under (.line key)) [] .nil nonceTy) fun n =>
          .call (.give .message [verifier] (at_.under (.line key)) nonceTy n) fun _ =>
          .call (.hear (.coin law) owner at_ τ) fun v => .done (v, u)
        else .call (.hear (.coin law) owner at_ τ) fun v => .done (v, u)
    | .hear (.request s) owner at_ τ, u =>
        .call (.hear (.request s) owner at_ τ) fun v => .done (v, u)
    | .give kind getters at_ τ x, u => .call (.give kind getters at_ τ x) fun r => .done (r, u)
    | .get kind giver at_ τ, u => .call (.get kind giver at_ τ) fun x => .done (x, u)
    | .own kind hearers at_ ins payload τ, u =>
        .call (.own kind hearers at_ ins payload τ) fun v => .done (v, u)
    | .begin at_, u => .call (.begin at_) fun n => .done (n, u)
    | .settle at_, u => .call (.settle at_) fun r => .done (r, u)

/-- **On the verifier**: before a guarded coin of its own that the prover hears, it gets the
nonce from the prover. -/
def Grind.onVerifier (guarded : Site → Bool) (nonceTy : V.Ty) (key : Key) (prover : Role) :
    Channel (RSig M) (RSig M) Stop Unit where
  clause
    | .own (.coin law) hearers at_ ins payload τ, u =>
        if prover ∈ hearers ∧ guarded at_.site = true then
          .call (.get .message prover (at_.under (.line key)) nonceTy) fun _ =>
          .call (.own (.coin law) hearers at_ ins payload τ) fun v => .done (v, u)
        else .call (.own (.coin law) hearers at_ ins payload τ) fun v => .done (v, u)
    | .own (.request s) hearers at_ ins payload τ, u =>
        .call (.own (.request s) hearers at_ ins payload τ) fun v => .done (v, u)
    | .give kind getters at_ τ x, u => .call (.give kind getters at_ τ x) fun r => .done (r, u)
    | .get kind giver at_ τ, u => .call (.get kind giver at_ τ) fun x => .done (x, u)
    | .hear kind owner at_ τ, u => .call (.hear kind owner at_ τ) fun v => .done (v, u)
    | .begin at_, u => .call (.begin at_) fun n => .done (n, u)
    | .settle at_, u => .call (.settle at_) fun r => .done (r, u)

theorem Grind.onProver_marks (guarded : Site → Bool) (nonceLaw : V.LawKey) (nonceTy : V.Ty)
    (key : Key) (verifier : Role) :
    (Grind.onProver (M := M) guarded nonceLaw nonceTy key verifier).PassesMarks :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Grind.onVerifier_marks (guarded : Site → Bool) (nonceTy : V.Ty) (key : Key)
    (prover : Role) : (Grind.onVerifier (M := M) guarded nonceTy key prover).PassesMarks :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The grind's pair meets the law for the prover.** -/
theorem Grind.projects_prover (guarded : Site → Bool) (nonceLaw : V.LawKey) (nonceTy : V.Ty)
    (key : Key) {prover verifier : Role} (apart : prover ≠ verifier) :
    Projects M prover (fun u : Unit => u)
      (Grind.onProtocol guarded nonceLaw nonceTy key prover verifier).marked
      (Grind.onProver guarded nonceLaw nonceTy key verifier) :=
  Projects.ofEvents (Grind.onProver_marks guarded nonceLaw nonceTy key verifier)
    (gave := by
      intro kind getters at_ τ x u notGetter
      exact .gave notGetter (.done rfl))
    (got := by
      intro kind giver getters at_ τ x u giverNe mem
      exact .got giverNe mem (.done ⟨rfl, rfl⟩))
    (passed := by
      intro kind giver getters at_ τ x u giverNe notMem
      exact .passed giverNe notMem (.done rfl))
    (owned := by
      intro kind hearers at_ ins payload τ u
      cases kind with
      | request s => exact .owned fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if prover = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => apart h.1)]
          exact .owned fun _ => .done ⟨rfl, rfl⟩)
    (heard := by
      intro kind owner hearers at_ ins payload τ u ownerNe mem
      cases kind with
      | request s => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _))
            (if owner = verifier ∧ _ then _ else _)
          by_cases c : owner = verifier ∧ guarded at_.site = true
          · rw [ite_eq_left ⟨c.1, mem, c.2⟩, ite_eq_left c]
            exact .owned fun _ =>
              .gave (by simpa using apart) (.heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩)
          · rw [ite_eq_right (fun h => c ⟨h.1, h.2.2⟩), ite_eq_right c]
            exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩)
    (unheard := by
      intro kind owner hearers at_ ins payload τ u ownerNe notMem
      cases kind with
      | request s => exact .unheard ownerNe notMem fun _ => .done rfl
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => notMem h.2.1)]
          exact .unheard ownerNe notMem fun _ => .done rfl)

/-- **And for the verifier.** -/
theorem Grind.projects_verifier (guarded : Site → Bool) (nonceLaw : V.LawKey) (nonceTy : V.Ty)
    (key : Key) {prover verifier : Role} (apart : prover ≠ verifier) :
    Projects M verifier (fun u : Unit => u)
      (Grind.onProtocol guarded nonceLaw nonceTy key prover verifier).marked
      (Grind.onVerifier guarded nonceTy key prover) :=
  Projects.ofEvents (Grind.onVerifier_marks guarded nonceTy key prover)
    (gave := by
      intro kind getters at_ τ x u notGetter
      exact .gave notGetter (.done rfl))
    (got := by
      intro kind giver getters at_ τ x u giverNe mem
      exact .got giverNe mem (.done ⟨rfl, rfl⟩))
    (passed := by
      intro kind giver getters at_ τ x u giverNe notMem
      exact .passed giverNe notMem (.done rfl))
    (owned := by
      intro kind hearers at_ ins payload τ u
      cases kind with
      | request s => exact .owned fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M verifier _
            (Marked.ofProtocol M (if verifier = verifier ∧ prover ∈ hearers ∧ _ then _ else _))
            (if prover ∈ hearers ∧ _ then _ else _)
          by_cases c : prover ∈ hearers ∧ guarded at_.site = true
          · rw [ite_eq_left ⟨rfl, c⟩, ite_eq_left c]
            exact .unheard apart List.not_mem_nil fun _ =>
              .got apart (List.mem_singleton.mpr rfl) (.owned fun _ => .done ⟨rfl, rfl⟩)
          · rw [ite_eq_right (fun h => c h.2), ite_eq_right c]
            exact .owned fun _ => .done ⟨rfl, rfl⟩)
    (heard := by
      intro kind owner hearers at_ ins payload τ u ownerNe mem
      cases kind with
      | request s => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M verifier _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => ownerNe h.1)]
          exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩)
    (unheard := by
      intro kind owner hearers at_ ins payload τ u ownerNe notMem
      cases kind with
      | request s => exact .unheard ownerNe notMem fun _ => .done rfl
      | coin law =>
          show MProj M verifier _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => ownerNe h.1)]
          exact .unheard ownerNe notMem fun _ => .done rfl)

/-- **The grind never stops.** -/
theorem Grind.blames (guarded : Site → Bool) (nonceLaw : V.LawKey) (nonceTy : V.Ty) (key : Key)
    (prover verifier : Role) (roles : List Role) :
    (Grind.onProtocol (M := M) guarded nonceLaw nonceTy key prover verifier).marked.Blames
      roles := by
  intro op u
  cases op with
  | «begin» o at_ => exact ⟨trivial, fun _ _ => trivial⟩
  | settle o at_ => exact ⟨trivial, fun _ _ => trivial⟩
  | event op =>
      cases op with
      | flow kind giver getters at_ τ x => exact ⟨trivial, fun _ _ => trivial⟩
      | given kind owner hearers at_ ins payload τ =>
          cases kind with
          | request s => exact ⟨trivial, fun _ _ => trivial⟩
          | coin law =>
              show Process.Each _ _ _ _ (Marked.ofProtocol M (if _ then _ else _))
              split
              · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
              · exact ⟨trivial, fun _ _ => trivial⟩

/-- **The grind as a line of a scheme**: no state, nothing told, and its three laws. -/
def Grind.line (guarded : Site → Bool) (nonceLaw : V.LawKey) (nonceTy : V.Ty) (key : Key)
    {prover verifier : Role} (apart : prover ≠ verifier) : Line M prover verifier where
  σ := Unit
  start := .ok ()
  onProtocol := (Grind.onProtocol guarded nonceLaw nonceTy key prover verifier).marked
  onProver := ⟨Unit, .ok (), Grind.onProver guarded nonceLaw nonceTy key verifier⟩
  onVerifier := ⟨Unit, .ok (), Grind.onVerifier guarded nonceTy key prover⟩
  viewP := fun u => u
  viewV := fun u => u
  startP := rfl
  startV := rfl
  proverLaw := Grind.projects_prover guarded nonceLaw nonceTy key apart
  verifierLaw := Grind.projects_verifier guarded nonceLaw nonceTy key apart
  blames := Grind.blames guarded nonceLaw nonceTy key prover verifier [prover, verifier]

end

end Zkc.Core.Tests.Deployment
