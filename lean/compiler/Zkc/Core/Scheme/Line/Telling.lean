module

public import Zkc.Core.Scheme.Line

@[expose] public section

/-!
The line that tells a public coin, as a pair of channels.

A scheme with a proof has no coin of the verifier that the prover hears as an event: the line
obtains the coin by a step of its own and tells it to the lines below. Each of the two roles
gives the value to nobody, at the coin's occurrence under the role's key of the line. A line
below may write a told coin into the proof or compare it with one read from the proof; one
that does neither sends it on. So one telling line serves every layout.

The step is one of two (`Telling.Step`). Derived: the coin is a function of the line's state,
which is what was absorbed so far, with the state after it; a message of the prover that the
verifier gets is absorbed into the state where the scheme absorbs its slot. This is the
transcript of a derived construction. Asked: the coin is the answer of a service of the world,
asked at the coin's occurrence. This is the ideal transcript. The two differ in the step and in
nothing else, so the line's law is proved once, and both are one line with one pair of keys.

The request of the asked step carries no operand: the service is asked at the occurrence
alone, and what was sent before is not part of the question. Three things follow, and with
them no statement of soundness is to rest on the asked step as it is. A role's attempt that is
run again asks at the same occurrence, so a prover that begins again meets the challenge that
it has seen. Nothing ties the answer to a message, under any layout: a prover that asks the
service at the coin's occurrence before it sends its commitment knows the challenge that the
verifier will meet and can choose the commitment for it. And under a layout that recovers a
message from the challenge, the verifier's equation holds by the recovery and the answer does
not depend on what was recovered, so the verifier accepts every response with the world's
challenge. All go when the request carries a state of the line's own, the path of what was
sent and drawn. The coin's law is not in the request either: coins of every law go to the one
service.

A value that the line adds is told apart from every event of the program by its occurrence: no
occurrence of a typed program's meaning is under the frame of a line
(`protocolMeaning_occsOfProgram`, `Occurrence.under_ne_ofProgram`).

From a start, a telling line is a line of a scheme (`Telling.line`), each role's side made by
the role (`Telling.proverLine`, `Telling.verifierLine`): the whole state is each role's view.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- How a telling line obtains a coin of the verifier that the prover hears, on a state `σ`:
derived from the state, by the slot, the law and the type, with the state after, or the stop;
or asked of a service of the world, the state unchanged. -/
inductive Telling.Step (σ : Type) where
  | derived (derive : σ → Slot → V.LawKey → (τ : V.Ty) → Except Stop (M.Val τ × σ))
  | asked (service : Key)

/-- What a telling line does, at a model, on a state `σ`: which messages it absorbs, by the
slot, the kind and the type; how a value is absorbed; and its step. An absorption that fails
gives the stop. -/
structure Telling (σ : Type) where
  absorbs : Slot → FlowKind → V.Ty → Bool
  absorb : σ → Slot → (τ : V.Ty) → M.Val τ → Except Stop σ
  step : Telling.Step M σ

variable {M} {σ : Type}

/-- The state after a message, or the stop of its absorption, as the rest of a clause. -/
def Telling.absorbed {S : Sig} {H A : Type} (t : Telling M σ) (blame : Stop → H)
    (s : σ) (slot : Slot) (τ : V.Ty) (x : M.Val τ) (a : A) : Process S H (A × σ) :=
  match t.absorb s slot τ x with
  | .ok next => .done (a, next)
  | .error why => .halt (blame why)

/-- **The step on the protocol**, at a coin of the verifier that the prover hears: the value
derived, or the answer of the request; then each of the two roles tells it to nobody under its
key of the line. A derivation that fails names both roles: each computes it. -/
def Telling.Step.onProtocol (step : Telling.Step M σ) (prover verifier : Role)
    (tellP tellV : Key) (s : σ) (law : V.LawKey) (hearers : List Role) (at_ : Occurrence)
    (ins : List V.Ty) (payload : HList M.Val ins) (τ : V.Ty) :
    Process (GSig M) (List Role × Stop) (M.Val τ × σ) :=
  match step with
  | .derived derive =>
      match derive s at_.slot law τ with
      | .ok out =>
          .call (.flow .message prover [] (at_.under (.line tellP)) τ out.1) fun _ =>
          .call (.flow .message verifier [] (at_.under (.line tellV)) τ out.1) fun _ =>
          .done out
      | .error why => .halt ([prover, verifier], why)
  | .asked service =>
      .call (.given (.request service) verifier hearers at_ ins payload τ) fun v =>
      .call (.flow .message prover [] (at_.under (.line tellP)) τ v) fun _ =>
      .call (.flow .message verifier [] (at_.under (.line tellV)) τ v) fun _ =>
      .done (v, s)

/-- **The prover's part of the step**: the value derived, or the hearing of the request; then
told under the prover's key. -/
def Telling.Step.onProver (step : Telling.Step M σ) (verifier : Role) (tell : Key) (s : σ)
    (law : V.LawKey) (at_ : Occurrence) (τ : V.Ty) : Process (RSig M) Stop (M.Val τ × σ) :=
  match step with
  | .derived derive =>
      match derive s at_.slot law τ with
      | .ok out =>
          .call (.give .message [] (at_.under (.line tell)) τ out.1) fun _ => .done out
      | .error why => .halt why
  | .asked service =>
      .call (.hear (.request service) verifier at_ τ) fun v =>
      .call (.give .message [] (at_.under (.line tell)) τ v) fun _ => .done (v, s)

/-- **The verifier's part of the step**: the value derived, or its request to the service;
then told under the verifier's key. -/
def Telling.Step.onVerifier (step : Telling.Step M σ) (tell : Key) (s : σ) (law : V.LawKey)
    (hearers : List Role) (at_ : Occurrence) (ins : List V.Ty) (payload : HList M.Val ins)
    (τ : V.Ty) : Process (RSig M) Stop (M.Val τ × σ) :=
  match step with
  | .derived derive =>
      match derive s at_.slot law τ with
      | .ok out =>
          .call (.give .message [] (at_.under (.line tell)) τ out.1) fun _ => .done out
      | .error why => .halt why
  | .asked service =>
      .call (.own (.request service) hearers at_ ins payload τ) fun v =>
      .call (.give .message [] (at_.under (.line tell)) τ v) fun _ => .done (v, s)

/-- **The telling line on the protocol.** A message from the prover that the verifier gets is
given and then absorbed where the line absorbs it. A coin of the verifier that the prover
hears is obtained by the step and told by each of the two roles. A stop of an absorption names
both roles: each computes it. -/
def Telling.onProtocol (t : Telling M σ) (prover verifier : Role) (tellP tellV : Key) :
    Channel (GSig M) (GSig M) (List Role × Stop) σ where
  clause
    | .flow kind giver getters at_ τ x, s =>
        .call (.flow kind giver getters at_ τ x) fun u =>
          if giver = prover ∧ verifier ∈ getters ∧ t.absorbs at_.slot kind τ = true then
            t.absorbed (fun why => ([prover, verifier], why)) s at_.slot τ x u
          else .done (u, s)
    | .given (.coin law) owner hearers at_ ins payload τ, s =>
        if owner = verifier ∧ prover ∈ hearers then
          t.step.onProtocol prover verifier tellP tellV s law hearers at_ ins payload τ
        else .call (.given (.coin law) owner hearers at_ ins payload τ) fun v => .done (v, s)
    | .given (.request service) owner hearers at_ ins payload τ, s =>
        .call (.given (.request service) owner hearers at_ ins payload τ) fun v => .done (v, s)

/-- **The telling line on the prover**: its own message to the verifier is given and absorbed;
a coin of the verifier that it hears is the prover's part of the step. -/
def Telling.onProver (t : Telling M σ) (verifier : Role) (tell : Key) :
    Channel (RSig M) (RSig M) Stop σ where
  clause
    | .give kind getters at_ τ x, s =>
        .call (.give kind getters at_ τ x) fun u =>
          if verifier ∈ getters ∧ t.absorbs at_.slot kind τ = true then
            t.absorbed id s at_.slot τ x u
          else .done (u, s)
    | .hear (.coin law) owner at_ τ, s =>
        if owner = verifier then t.step.onProver verifier tell s law at_ τ
        else .call (.hear (.coin law) owner at_ τ) fun v => .done (v, s)
    | .hear (.request service) owner at_ τ, s =>
        .call (.hear (.request service) owner at_ τ) fun v => .done (v, s)
    | .get kind giver at_ τ, s => .call (.get kind giver at_ τ) fun x => .done (x, s)
    | .own kind hearers at_ ins payload τ, s =>
        .call (.own kind hearers at_ ins payload τ) fun v => .done (v, s)
    | .begin at_, s => .call (.begin at_) fun n => .done (n, s)
    | .settle at_, s => .call (.settle at_) fun u => .done (u, s)

/-- **The telling line on the verifier**: a message that it gets from the prover is absorbed;
its own coin that the prover hears is the verifier's part of the step. -/
def Telling.onVerifier (t : Telling M σ) (prover : Role) (tell : Key) :
    Channel (RSig M) (RSig M) Stop σ where
  clause
    | .get kind giver at_ τ, s =>
        .call (.get kind giver at_ τ) fun x =>
          if giver = prover ∧ t.absorbs at_.slot kind τ = true then
            t.absorbed id s at_.slot τ x x
          else .done (x, s)
    | .own (.coin law) hearers at_ ins payload τ, s =>
        if prover ∈ hearers then t.step.onVerifier tell s law hearers at_ ins payload τ
        else .call (.own (.coin law) hearers at_ ins payload τ) fun v => .done (v, s)
    | .own (.request service) hearers at_ ins payload τ, s =>
        .call (.own (.request service) hearers at_ ins payload τ) fun v => .done (v, s)
    | .give kind getters at_ τ x, s => .call (.give kind getters at_ τ x) fun u => .done (u, s)
    | .hear kind owner at_ τ, s => .call (.hear kind owner at_ τ) fun v => .done (v, s)
    | .begin at_, s => .call (.begin at_) fun n => .done (n, s)
    | .settle at_, s => .call (.settle at_) fun u => .done (u, s)

theorem Telling.onProver_marks (t : Telling M σ) (verifier : Role) (tell : Key) :
    (t.onProver verifier tell).PassesMarks := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Telling.onVerifier_marks (t : Telling M σ) (prover : Role) (tell : Key) :
    (t.onVerifier prover tell).PassesMarks := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The rest of a clause after an absorption, on the protocol and on a role that the stop
names: related, with the same state. -/
theorem Telling.absorbed_related (t : Telling M σ) {me : Role} {who : List Role}
    (named : me ∈ who) {A B : Type} {post : A × σ → B × σ → Prop} (s : σ) (slot : Slot)
    (τ : V.Ty) (x : M.Val τ) (a : A) (b : B) (same : ∀ next, post (a, next) (b, next)) :
    MProj M me post
      (Marked.ofProtocol M (t.absorbed (fun why => (who, why)) s slot τ x a))
      (t.absorbed id s slot τ x b) := by
  unfold Telling.absorbed
  cases t.absorb s slot τ x with
  | ok next => exact .done (same next)
  | error why => exact .stopsHere named

/-- **The step's law for the prover**: its part is a projection of the step on the protocol,
with the same value and the same state. -/
theorem Telling.Step.projects_prover (step : Telling.Step M σ) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV : Key) (s : σ) (law : V.LawKey)
    {hearers : List Role} (mem : prover ∈ hearers) (at_ : Occurrence) (ins : List V.Ty)
    (payload : HList M.Val ins) (τ : V.Ty) :
    MProj M prover (fun a b => (show M.Val τ from a.1) = b.1 ∧ a.2 = b.2)
      (Marked.ofProtocol M
        (step.onProtocol prover verifier tellP tellV s law hearers at_ ins payload τ))
      (step.onProver verifier tellP s law at_ τ) := by
  cases step with
  | derived derive =>
      dsimp only [Telling.Step.onProtocol, Telling.Step.onProver]
      cases derive s at_.slot law τ with
      | error why => exact .stopsHere (by simp)
      | ok out =>
          exact .gave List.not_mem_nil
            (.passed (Ne.symm apart) List.not_mem_nil (.done ⟨rfl, rfl⟩))
  | asked service =>
      exact .heard (Ne.symm apart) mem fun _ =>
        .gave List.not_mem_nil (.passed (Ne.symm apart) List.not_mem_nil (.done ⟨rfl, rfl⟩))

/-- **And for the verifier.** -/
theorem Telling.Step.projects_verifier (step : Telling.Step M σ) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV : Key) (s : σ) (law : V.LawKey)
    (hearers : List Role) (at_ : Occurrence) (ins : List V.Ty) (payload : HList M.Val ins)
    (τ : V.Ty) :
    MProj M verifier (fun a b => (show M.Val τ from a.1) = b.1 ∧ a.2 = b.2)
      (Marked.ofProtocol M
        (step.onProtocol prover verifier tellP tellV s law hearers at_ ins payload τ))
      (step.onVerifier tellV s law hearers at_ ins payload τ) := by
  cases step with
  | derived derive =>
      dsimp only [Telling.Step.onProtocol, Telling.Step.onVerifier]
      cases derive s at_.slot law τ with
      | error why => exact .stopsHere (by simp)
      | ok out =>
          exact .passed apart List.not_mem_nil (.gave List.not_mem_nil (.done ⟨rfl, rfl⟩))
  | asked service =>
      exact .owned fun _ =>
        .passed apart List.not_mem_nil (.gave List.not_mem_nil (.done ⟨rfl, rfl⟩))

/-- **The line's pair meets the law for the prover**, the whole state its view. -/
theorem Telling.projects_prover (t : Telling M σ) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV : Key) :
    Projects M prover (fun s : σ => s) (t.onProtocol prover verifier tellP tellV).marked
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
            exact t.step.projects_prover apart tellP tellV s law mem at_ ins payload τ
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
theorem Telling.projects_verifier (t : Telling M σ) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV : Key) :
    Projects M verifier (fun s : σ => s) (t.onProtocol prover verifier tellP tellV).marked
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
            exact t.step.projects_verifier apart tellP tellV s law hearers at_ ins payload τ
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

/-- The two roles, in a list that holds both. -/
theorem Telling.blame_both {prover verifier : Role} {roles : List Role} (hasP : prover ∈ roles)
    (hasV : verifier ∈ roles) (why : Stop) : Blame roles ([prover, verifier], why) :=
  ⟨by simp, fun r m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact hasP
    · rcases List.mem_cons.mp m with rfl | m
      · exact hasV
      · cases m⟩

/-- **The telling line blames the two roles**: its stops, a failed absorption or derivation,
name the prover and the verifier. An asked step never stops. -/
theorem Telling.blames (t : Telling M σ) (prover verifier : Role) (tellP tellV : Key)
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
          · unfold Telling.absorbed
            cases t.absorb s at_.slot τ x with
            | ok next => exact trivial
            | error why => exact Telling.blame_both hasP hasV why
          · exact trivial
      | given kind owner hearers at_ ins payload τ =>
          cases kind with
          | request service => exact ⟨trivial, fun _ _ => trivial⟩
          | coin law =>
              show Process.Each _ _ _ _ (Marked.ofProtocol M (if _ then _ else _))
              split
              · cases hstep : t.step with
                | derived derive =>
                    dsimp only [Telling.Step.onProtocol]
                    cases derive s at_.slot law τ with
                    | ok out => exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩
                    | error why => exact Telling.blame_both hasP hasV why
                | asked service =>
                    exact ⟨trivial, fun _ _ =>
                      ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
              · exact ⟨trivial, fun _ _ => trivial⟩

/-- **What the prover runs of a telling line**, from a start: it tells under one key. -/
def Telling.proverLine (t : Telling M σ) (verifier : Role) (tell : Key)
    (start : Except Stop σ) : RoleLine M where
  ρ := σ
  start := start
  channel := t.onProver verifier tell
  tells := [tell]

/-- **What the verifier runs of a telling line**, from a start. -/
def Telling.verifierLine (t : Telling M σ) (prover : Role) (tell : Key)
    (start : Except Stop σ) : RoleLine M where
  ρ := σ
  start := start
  channel := t.onVerifier prover tell
  tells := [tell]

/-- **A telling line as a line of a scheme**, from a start that the two roles share: the whole
state is each role's view, and the laws are the telling line's. -/
def Telling.line (t : Telling M σ) {prover verifier : Role} (apart : prover ≠ verifier)
    (tellP tellV : Key) (start : Except Stop σ) : Line M prover verifier where
  σ := σ
  start := start
  onProtocol := (t.onProtocol prover verifier tellP tellV).marked
  onProver := t.proverLine verifier tellP start
  onVerifier := t.verifierLine prover tellV start
  viewP := fun s => s
  viewV := fun s => s
  startP := by cases start <;> rfl
  startV := by cases start <;> rfl
  proverLaw := t.projects_prover apart tellP tellV
  verifierLaw := t.projects_verifier apart tellP tellV
  blames := t.blames prover verifier tellP tellV (by simp) (by simp)

end

end Zkc.Core
