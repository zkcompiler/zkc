module

public import Zkc.Core.Projection.Channels

@[expose] public section

/-!
The transcript of a derived construction, as a pair of channels.

On the protocol the transcript is one value. A message of the prover that the verifier gets is
absorbed into it where the scheme absorbs its site; a coin of the verifier that the prover
hears is derived from it, with no event of the coin, and told to the lines below: each of the
two roles gives it to nobody, at the coin's occurrence under the role's key of the line. On a
role it is the role's own value, and the role's part of the same event is answered in the same
way. A line below may write a told coin into the proof or compare it with one read from the
proof; one that does neither sends it on. So one transcript serves every layout.

A value that the line adds is told apart from every event of the program by its occurrence: no
occurrence of a typed program's meaning is under the frame of a line
(`protocolMeaning_occsOfProgram`, `Occurrence.under_ne_ofProgram`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- What a transcript does, at a model, on a state `T`: which messages it absorbs, by the slot,
the kind and the type; how a value is absorbed; how a coin of a law is derived, with the state
after. An absorption or a derivation that fails gives the stop. -/
structure Transcript (T : Type) where
  absorbs : Slot → FlowKind → V.Ty → Bool
  absorb : T → Slot → (τ : V.Ty) → M.Val τ → Except Stop T
  derive : T → Slot → V.LawKey → (τ : V.Ty) → Except Stop (M.Val τ × T)

variable {M} {T : Type}

/-- The state after a message, or the stop of its absorption, as the rest of a clause. -/
def Transcript.absorbed {S : Sig} {H A : Type} (t : Transcript M T) (blame : Stop → H)
    (s : T) (slot : Slot) (τ : V.Ty) (x : M.Val τ) (a : A) : Process S H (A × T) :=
  match t.absorb s slot τ x with
  | .ok next => .done (a, next)
  | .error why => .halt (blame why)

/-- **The transcript on the protocol.** A message from the prover that the verifier gets is
given and then absorbed where the scheme absorbs it. A coin of the verifier that the prover
hears is derived, and each of the two roles tells it to nobody under its key of the line. A
stop of an absorption or of a derivation names both roles: each computes it. -/
def Transcript.onProtocol (t : Transcript M T) (prover verifier : Role) (tellP tellV : Key) :
    Channel (GSig M) (GSig M) (List Role × Stop) T where
  clause
    | .flow kind giver getters at_ τ x, s =>
        .call (.flow kind giver getters at_ τ x) fun u =>
          if giver = prover ∧ verifier ∈ getters ∧ t.absorbs at_.slot kind τ = true then
            t.absorbed (fun why => ([prover, verifier], why)) s at_.slot τ x u
          else .done (u, s)
    | .given (.coin law) owner hearers at_ ins payload τ, s =>
        if owner = verifier ∧ prover ∈ hearers then
          match t.derive s at_.slot law τ with
          | .ok out =>
              .call (.flow .message prover [] (at_.under (.line tellP)) τ out.1) fun _ =>
              .call (.flow .message verifier [] (at_.under (.line tellV)) τ out.1) fun _ =>
              .done out
          | .error why => .halt ([prover, verifier], why)
        else .call (.given (.coin law) owner hearers at_ ins payload τ) fun v => .done (v, s)
    | .given (.request service) owner hearers at_ ins payload τ, s =>
        .call (.given (.request service) owner hearers at_ ins payload τ) fun v => .done (v, s)

/-- **The transcript on the prover**: its own message to the verifier is given and absorbed; a
coin of the verifier that it hears is derived and told under the prover's key. -/
def Transcript.onProver (t : Transcript M T) (verifier : Role) (tell : Key) :
    Channel (RSig M) (RSig M) Stop T where
  clause
    | .give kind getters at_ τ x, s =>
        .call (.give kind getters at_ τ x) fun u =>
          if verifier ∈ getters ∧ t.absorbs at_.slot kind τ = true then
            t.absorbed id s at_.slot τ x u
          else .done (u, s)
    | .hear (.coin law) owner at_ τ, s =>
        if owner = verifier then
          match t.derive s at_.slot law τ with
          | .ok out =>
              .call (.give .message [] (at_.under (.line tell)) τ out.1) fun _ => .done out
          | .error why => .halt why
        else .call (.hear (.coin law) owner at_ τ) fun v => .done (v, s)
    | .hear (.request service) owner at_ τ, s =>
        .call (.hear (.request service) owner at_ τ) fun v => .done (v, s)
    | .get kind giver at_ τ, s => .call (.get kind giver at_ τ) fun x => .done (x, s)
    | .own kind hearers at_ ins payload τ, s =>
        .call (.own kind hearers at_ ins payload τ) fun v => .done (v, s)
    | .begin at_, s => .call (.begin at_) fun n => .done (n, s)
    | .settle at_, s => .call (.settle at_) fun u => .done (u, s)

/-- **The transcript on the verifier**: a message that it gets from the prover is absorbed; its
own coin that the prover hears is derived and told under the verifier's key. -/
def Transcript.onVerifier (t : Transcript M T) (prover : Role) (tell : Key) :
    Channel (RSig M) (RSig M) Stop T where
  clause
    | .get kind giver at_ τ, s =>
        .call (.get kind giver at_ τ) fun x =>
          if giver = prover ∧ t.absorbs at_.slot kind τ = true then
            t.absorbed id s at_.slot τ x x
          else .done (x, s)
    | .own (.coin law) hearers at_ ins payload τ, s =>
        if prover ∈ hearers then
          match t.derive s at_.slot law τ with
          | .ok out =>
              .call (.give .message [] (at_.under (.line tell)) τ out.1) fun _ => .done out
          | .error why => .halt why
        else .call (.own (.coin law) hearers at_ ins payload τ) fun v => .done (v, s)
    | .own (.request service) hearers at_ ins payload τ, s =>
        .call (.own (.request service) hearers at_ ins payload τ) fun v => .done (v, s)
    | .give kind getters at_ τ x, s => .call (.give kind getters at_ τ x) fun u => .done (u, s)
    | .hear kind owner at_ τ, s => .call (.hear kind owner at_ τ) fun v => .done (v, s)
    | .begin at_, s => .call (.begin at_) fun n => .done (n, s)
    | .settle at_, s => .call (.settle at_) fun u => .done (u, s)

theorem Transcript.onProver_marks (t : Transcript M T) (verifier : Role) (tell : Key) :
    (t.onProver verifier tell).PassesMarks := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Transcript.onVerifier_marks (t : Transcript M T) (prover : Role) (tell : Key) :
    (t.onVerifier prover tell).PassesMarks := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The rest of a clause after an absorption, on the protocol and on a role that the stop
names: related, with the same state. -/
theorem Transcript.absorbed_related (t : Transcript M T) {me : Role} {who : List Role}
    (named : me ∈ who) {A B : Type} {post : A × T → B × T → Prop} (s : T) (slot : Slot)
    (τ : V.Ty) (x : M.Val τ) (a : A) (b : B) (same : ∀ next, post (a, next) (b, next)) :
    MProj M me post
      (Marked.ofProtocol M (t.absorbed (fun why => (who, why)) s slot τ x a))
      (t.absorbed id s slot τ x b) := by
  unfold Transcript.absorbed
  cases t.absorb s slot τ x with
  | ok next => exact .done (same next)
  | error why => exact .stopsHere named

/-- **The transcript's pair meets the law for the prover**, the whole state its view. -/
theorem Transcript.projects_prover (t : Transcript M T) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV : Key) :
    Projects M prover (fun s : T => s) (t.onProtocol prover verifier tellP tellV).marked
      (t.onProver verifier tellP) :=
  Projects.ofEvents (t.onProver_marks verifier tellP)
    (gave := by
      intro kind getters at_ τ x s notGetter
      refine .gave notGetter ?_
      show MProj M prover _
        (Marked.ofProtocol M (if prover = prover ∧ verifier ∈ getters ∧ _ then _ else _))
        (if verifier ∈ getters ∧ _ then _ else _)
      by_cases c : verifier ∈ getters ∧ t.absorbs at_.slot kind τ = true
      · rw [ite_eq_left ⟨rfl, c⟩, ite_eq_left c]
        exact t.absorbed_related (by simp) s at_.slot τ x () () fun _ => rfl
      · rw [ite_eq_right (fun h => c h.2), ite_eq_right c]
        exact .done rfl)
    (got := by
      intro kind giver getters at_ τ x s giverNe mem
      refine .got giverNe mem ?_
      show MProj M prover _ (Marked.ofProtocol M (if giver = prover ∧ _ then _ else _)) _
      rw [ite_eq_right (fun h => giverNe h.1)]
      exact .done ⟨rfl, rfl⟩)
    (passed := by
      intro kind giver getters at_ τ x s giverNe notMem
      refine .passed giverNe notMem ?_
      show MProj M prover _ (Marked.ofProtocol M (if giver = prover ∧ _ then _ else _)) _
      rw [ite_eq_right (fun h => giverNe h.1)]
      exact .done rfl)
    (owned := by
      intro kind hearers at_ ins payload τ s
      cases kind with
      | request service => exact .owned fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if prover = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => apart h.1)]
          exact .owned fun _ => .done ⟨rfl, rfl⟩)
    (heard := by
      intro kind owner hearers at_ ins payload τ s ownerNe mem
      cases kind with
      | request service => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _))
            (if owner = verifier then _ else _)
          by_cases isV : owner = verifier
          · rw [ite_eq_left ⟨isV, mem⟩, ite_eq_left isV]
            cases t.derive s at_.slot law τ with
            | error why => exact .stopsHere (by simp)
            | ok out =>
                exact .gave List.not_mem_nil
                  (.passed (Ne.symm apart) List.not_mem_nil (.done ⟨rfl, rfl⟩))
          · rw [ite_eq_right (fun h => isV h.1), ite_eq_right isV]
            exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩)
    (unheard := by
      intro kind owner hearers at_ ins payload τ s ownerNe notMem
      cases kind with
      | request service => exact .unheard ownerNe notMem fun _ => .done rfl
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => notMem h.2)]
          exact .unheard ownerNe notMem fun _ => .done rfl)

/-- **And for the verifier**, the whole state its view. -/
theorem Transcript.projects_verifier (t : Transcript M T) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV : Key) :
    Projects M verifier (fun s : T => s) (t.onProtocol prover verifier tellP tellV).marked
      (t.onVerifier prover tellV) :=
  Projects.ofEvents (t.onVerifier_marks prover tellV)
    (gave := by
      intro kind getters at_ τ x s notGetter
      refine .gave notGetter ?_
      show MProj M verifier _ (Marked.ofProtocol M (if verifier = prover ∧ _ then _ else _)) _
      rw [ite_eq_right (fun h => apart h.1.symm)]
      exact .done rfl)
    (got := by
      intro kind giver getters at_ τ x s giverNe mem
      refine .got giverNe mem ?_
      show MProj M verifier _
        (Marked.ofProtocol M (if giver = prover ∧ verifier ∈ getters ∧ _ then _ else _))
        (if giver = prover ∧ _ then _ else _)
      by_cases c : giver = prover ∧ t.absorbs at_.slot kind τ = true
      · rw [ite_eq_left ⟨c.1, mem, c.2⟩, ite_eq_left c]
        exact t.absorbed_related (by simp) s at_.slot τ x () x fun _ => ⟨rfl, rfl⟩
      · rw [ite_eq_right (fun h => c ⟨h.1, h.2.2⟩), ite_eq_right c]
        exact .done ⟨rfl, rfl⟩)
    (passed := by
      intro kind giver getters at_ τ x s giverNe notMem
      refine .passed giverNe notMem ?_
      show MProj M verifier _
        (Marked.ofProtocol M (if giver = prover ∧ verifier ∈ getters ∧ _ then _ else _)) _
      rw [ite_eq_right (fun h => notMem h.2.1)]
      exact .done rfl)
    (owned := by
      intro kind hearers at_ ins payload τ s
      cases kind with
      | request service => exact .owned fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M verifier _
            (Marked.ofProtocol M (if verifier = verifier ∧ prover ∈ hearers then _ else _))
            (if prover ∈ hearers then _ else _)
          by_cases m : prover ∈ hearers
          · rw [ite_eq_left ⟨rfl, m⟩, ite_eq_left m]
            cases t.derive s at_.slot law τ with
            | error why => exact .stopsHere (by simp)
            | ok out =>
                exact .passed apart List.not_mem_nil
                  (.gave List.not_mem_nil (.done ⟨rfl, rfl⟩))
          · rw [ite_eq_right (fun h => m h.2), ite_eq_right m]
            exact .owned fun _ => .done ⟨rfl, rfl⟩)
    (heard := by
      intro kind owner hearers at_ ins payload τ s ownerNe mem
      cases kind with
      | request service => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M verifier _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => ownerNe h.1)]
          exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩)
    (unheard := by
      intro kind owner hearers at_ ins payload τ s ownerNe notMem
      cases kind with
      | request service => exact .unheard ownerNe notMem fun _ => .done rfl
      | coin law =>
          show MProj M verifier _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => ownerNe h.1)]
          exact .unheard ownerNe notMem fun _ => .done rfl)

/-- **The transcript blames the two roles**: its stops, a failed absorption or derivation, name
the prover and the verifier. -/
theorem Transcript.blames (t : Transcript M T) (prover verifier : Role) (tellP tellV : Key)
    {roles : List Role} (hasP : prover ∈ roles) (hasV : verifier ∈ roles) :
    (t.onProtocol prover verifier tellP tellV).marked.Blames roles := by
  intro op s
  cases op with
  | «begin» o at_ => exact ⟨trivial, fun _ _ => trivial⟩
  | settle o at_ => exact ⟨trivial, fun _ _ => trivial⟩
  | event op =>
      cases op with
      | flow kind giver getters at_ τ x =>
          refine ⟨trivial, fun u _ => ?_⟩
          show Process.Each _ _ _ _ (Marked.ofProtocol M (if _ then _ else _))
          split
          · unfold Transcript.absorbed
            cases t.absorb s at_.slot τ x with
            | ok next => exact trivial
            | error why =>
                exact ⟨by simp, fun r m => by
                  rcases List.mem_cons.mp m with rfl | m
                  · exact hasP
                  · rcases List.mem_cons.mp m with rfl | m
                    · exact hasV
                    · cases m⟩
          · exact trivial
      | given kind owner hearers at_ ins payload τ =>
          cases kind with
          | request service => exact ⟨trivial, fun _ _ => trivial⟩
          | coin law =>
              show Process.Each _ _ _ _ (Marked.ofProtocol M (if _ then _ else _))
              split
              · cases t.derive s at_.slot law τ with
                | ok out => exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩
                | error why =>
                    exact ⟨by simp, fun r m => by
                      rcases List.mem_cons.mp m with rfl | m
                      · exact hasP
                      · rcases List.mem_cons.mp m with rfl | m
                        · exact hasV
                        · cases m⟩
              · exact ⟨trivial, fun _ _ => trivial⟩

end

end Zkc.Core
