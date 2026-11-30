module

public import Zkc.Core.Projection.Channels

@[expose] public section

/-!
The line of the ideal transcript, as a pair of channels.

Under the ideal transcript a public coin is not computed from what was sent: it is the answer
of a service of the world. The line sits above the transcript of the scheme. On the protocol a
coin of the verifier that the prover hears becomes a request to the service at the coin's
occurrence, and its answer is told to the lines below as the transcript tells a coin that it
derives: each of the two roles gives it to nobody, at the occurrence under the role's key. On
the verifier the coin is its request and on the prover the hearing of that request, each
followed by the role's told value. The transcript below passes a request as it is and derives
nothing for such a coin, so the keys are the transcript's: one line answers a given coin, and
a transport that carries a told coin carries this one.

The line has no state and never stops. Its request carries no operand: the service is asked at
the occurrence alone, and what was sent before is not part of the question. Two things follow,
and with them no statement of soundness is to rest on this line as it is. A role's attempt
that is run again asks at the same occurrence, so a prover that begins again meets the
challenge that it has seen. And nothing ties the answer to a message, under any layout: a
prover that asks the service at the coin's occurrence before it sends its commitment knows the
challenge that the verifier will meet and can choose the commitment for it; and under a layout
that recovers a message from the challenge, the verifier's equation holds by the recovery and
the answer does not depend on what was recovered, so the verifier accepts every response with
the world's challenge. All go when the request carries what the transcript absorbed. The coin's
law is not in the request either: coins of every law go to the one service.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V}

/-- **The ideal transcript's line on the protocol**: a coin of the verifier that the prover
hears is a request to the service, whose answer each of the two roles tells to nobody under
its key. -/
def Ideal.onProtocol (service : Key) (prover verifier : Role) (tellP tellV : Key) :
    Channel (GSig M) (GSig M) (List Role × Stop) Unit where
  clause
    | .given (.coin law) owner hearers at_ ins payload τ, u =>
        if owner = verifier ∧ prover ∈ hearers then
          .call (.given (.request service) owner hearers at_ ins payload τ) fun v =>
          .call (.flow .message prover [] (at_.under (.line tellP)) τ v) fun _ =>
          .call (.flow .message verifier [] (at_.under (.line tellV)) τ v) fun _ =>
          .done (v, u)
        else .call (.given (.coin law) owner hearers at_ ins payload τ) fun v => .done (v, u)
    | .given (.request other) owner hearers at_ ins payload τ, u =>
        .call (.given (.request other) owner hearers at_ ins payload τ) fun v => .done (v, u)
    | .flow kind giver getters at_ τ x, u =>
        .call (.flow kind giver getters at_ τ x) fun r => .done (r, u)

/-- **On the prover**: a coin of the verifier that it hears is the hearing of the request, told
under the prover's key. -/
def Ideal.onProver (service : Key) (verifier : Role) (tell : Key) :
    Channel (RSig M) (RSig M) Stop Unit where
  clause
    | .hear (.coin law) owner at_ τ, u =>
        if owner = verifier then
          .call (.hear (.request service) owner at_ τ) fun v =>
          .call (.give .message [] (at_.under (.line tell)) τ v) fun _ => .done (v, u)
        else .call (.hear (.coin law) owner at_ τ) fun v => .done (v, u)
    | .hear (.request other) owner at_ τ, u =>
        .call (.hear (.request other) owner at_ τ) fun v => .done (v, u)
    | .give kind getters at_ τ x, u => .call (.give kind getters at_ τ x) fun r => .done (r, u)
    | .get kind giver at_ τ, u => .call (.get kind giver at_ τ) fun x => .done (x, u)
    | .own kind hearers at_ ins payload τ, u =>
        .call (.own kind hearers at_ ins payload τ) fun v => .done (v, u)
    | .begin at_, u => .call (.begin at_) fun n => .done (n, u)
    | .settle at_, u => .call (.settle at_) fun r => .done (r, u)

/-- **On the verifier**: its coin that the prover hears is its request to the service, told
under the verifier's key. -/
def Ideal.onVerifier (service : Key) (prover : Role) (tell : Key) :
    Channel (RSig M) (RSig M) Stop Unit where
  clause
    | .own (.coin law) hearers at_ ins payload τ, u =>
        if prover ∈ hearers then
          .call (.own (.request service) hearers at_ ins payload τ) fun v =>
          .call (.give .message [] (at_.under (.line tell)) τ v) fun _ => .done (v, u)
        else .call (.own (.coin law) hearers at_ ins payload τ) fun v => .done (v, u)
    | .own (.request other) hearers at_ ins payload τ, u =>
        .call (.own (.request other) hearers at_ ins payload τ) fun v => .done (v, u)
    | .give kind getters at_ τ x, u => .call (.give kind getters at_ τ x) fun r => .done (r, u)
    | .get kind giver at_ τ, u => .call (.get kind giver at_ τ) fun x => .done (x, u)
    | .hear kind owner at_ τ, u => .call (.hear kind owner at_ τ) fun v => .done (v, u)
    | .begin at_, u => .call (.begin at_) fun n => .done (n, u)
    | .settle at_, u => .call (.settle at_) fun r => .done (r, u)

theorem Ideal.onProver_marks (service : Key) (verifier : Role) (tell : Key) :
    (Ideal.onProver (M := M) service verifier tell).PassesMarks :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Ideal.onVerifier_marks (service : Key) (prover : Role) (tell : Key) :
    (Ideal.onVerifier (M := M) service prover tell).PassesMarks :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The line's pair meets the law for the prover.** -/
theorem Ideal.projects_prover (service : Key) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV : Key) :
    Projects M prover (fun u : Unit => u)
      (Ideal.onProtocol service prover verifier tellP tellV).marked
      (Ideal.onProver service verifier tellP) :=
  Projects.ofEvents (Ideal.onProver_marks service verifier tellP)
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
      | request other => exact .owned fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if prover = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => apart h.1)]
          exact .owned fun _ => .done ⟨rfl, rfl⟩)
    (heard := by
      intro kind owner hearers at_ ins payload τ u ownerNe mem
      cases kind with
      | request other => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _))
            (if owner = verifier then _ else _)
          by_cases isV : owner = verifier
          · rw [ite_eq_left ⟨isV, mem⟩, ite_eq_left isV]
            exact .heard ownerNe mem fun _ =>
              .gave List.not_mem_nil (.passed (Ne.symm apart) List.not_mem_nil (.done ⟨rfl, rfl⟩))
          · rw [ite_eq_right (fun h => isV h.1), ite_eq_right isV]
            exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩)
    (unheard := by
      intro kind owner hearers at_ ins payload τ u ownerNe notMem
      cases kind with
      | request other => exact .unheard ownerNe notMem fun _ => .done rfl
      | coin law =>
          show MProj M prover _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => notMem h.2)]
          exact .unheard ownerNe notMem fun _ => .done rfl)

/-- **And for the verifier.** -/
theorem Ideal.projects_verifier (service : Key) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV : Key) :
    Projects M verifier (fun u : Unit => u)
      (Ideal.onProtocol service prover verifier tellP tellV).marked
      (Ideal.onVerifier service prover tellV) :=
  Projects.ofEvents (Ideal.onVerifier_marks service prover tellV)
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
      | request other => exact .owned fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M verifier _
            (Marked.ofProtocol M (if verifier = verifier ∧ prover ∈ hearers then _ else _))
            (if prover ∈ hearers then _ else _)
          by_cases m : prover ∈ hearers
          · rw [ite_eq_left ⟨rfl, m⟩, ite_eq_left m]
            exact .owned fun _ =>
              .passed apart List.not_mem_nil (.gave List.not_mem_nil (.done ⟨rfl, rfl⟩))
          · rw [ite_eq_right (fun h => m h.2), ite_eq_right m]
            exact .owned fun _ => .done ⟨rfl, rfl⟩)
    (heard := by
      intro kind owner hearers at_ ins payload τ u ownerNe mem
      cases kind with
      | request other => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
      | coin law =>
          show MProj M verifier _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => ownerNe h.1)]
          exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩)
    (unheard := by
      intro kind owner hearers at_ ins payload τ u ownerNe notMem
      cases kind with
      | request other => exact .unheard ownerNe notMem fun _ => .done rfl
      | coin law =>
          show MProj M verifier _ (Marked.ofProtocol M (if owner = verifier ∧ _ then _ else _)) _
          rw [ite_eq_right (fun h => ownerNe h.1)]
          exact .unheard ownerNe notMem fun _ => .done rfl)

/-- **The line never stops**, so it blames within every list of roles. -/
theorem Ideal.blames (service : Key) (prover verifier : Role) (tellP tellV : Key)
    (roles : List Role) :
    (Ideal.onProtocol (M := M) service prover verifier tellP tellV).marked.Blames roles := by
  intro op u
  cases op with
  | «begin» o at_ => exact ⟨trivial, fun _ _ => trivial⟩
  | settle o at_ => exact ⟨trivial, fun _ _ => trivial⟩
  | event op =>
      cases op with
      | flow kind giver getters at_ τ x => exact ⟨trivial, fun _ _ => trivial⟩
      | given kind owner hearers at_ ins payload τ =>
          cases kind with
          | request other => exact ⟨trivial, fun _ _ => trivial⟩
          | coin law =>
              show Process.Each _ _ _ _ (Marked.ofProtocol M (if _ then _ else _))
              split
              · exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩
              · exact ⟨trivial, fun _ _ => trivial⟩

end

end Zkc.Core
