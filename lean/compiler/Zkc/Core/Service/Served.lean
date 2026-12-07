module

public import Zkc.Core.Scheme.Line.AboveRetry

@[expose] public section

/-!
A service that answers requests in place, as a line of a scheme.

On main the world of a run answers a request by its occurrence. A commitment that is computed
answers by what the request carries: a `commit` is the module's function of the data, a `check`
its function of the token, the claims and the proof. `Service` is such an answer, a function of
a request's key, its operands and the type of its result: nothing, where the request is not the
service's; a reply; or no reply, where the service stops the role that asked. A check that
fails has no reply: the role stops with reason `reject`.

`Service.onRole` is the channel under a role and `Service.onProtocol` the channel under the
protocol, which serves the requests of the roles that it is given and names the owner in a
stop. They keep no state. A request that another role hears is not served by either: it is
answered where its owner is, and the hearer's effect carries no operands by which a channel
under the hearer could know it.

The two meet the law of a pair of channels for every role that is served
(`Service.projects`), and the protocol's side names a served role in every stop
(`Service.blames`), so they are a line (`Service.line`) and the statements about a list of
lines hold of a list with it. A role under its channel asks below no request that the service
answers (`Service.onRole_unserved`).

A retry is around a role under its lines, so the service is inside it. The two properties that
a statement about the retried role asks of each line hold of a role's side: it lets attempts
through (`Service.onRole_through`), and its only stop is a rejection (`Service.onRole_stops`,
`Service.roleLine_stops`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- **How a service answers a request in place**, from the request's key, its operands and the
type of its result: `none` where the request is not the service's, `some (some reply)` a reply,
and `some none` no reply, where the service stops the role that asked. -/
structure Service where
  answer : (key : Key) → (ins : List V.Ty) → HList M.Val ins → (τ : V.Ty) →
    Option (Option (M.Val τ))

variable {M}

/-- **The service under a role**: a request of the role that nobody hears and that the service
answers is answered in place, or stops the role with reason `reject`. Every other effect is
asked below as it is. -/
def Service.onRole (service : Service M) : Channel (RSig M) (RSig M) Stop Unit where
  clause
    | .own (.request key) [] at_ ins payload τ, _ =>
        match service.answer key ins payload τ with
        | some (some reply) => .done (reply, ())
        | some none => .halt (.declared .reject at_)
        | none => .call (.own (.request key) [] at_ ins payload τ) fun v => .done (v, ())
    | op, _ => .call op fun v => .done (v, ())

/-- **The service under the protocol**, for the roles that it serves: a request of one of them
that nobody hears and that the service answers is answered in place, or stops the run naming
its owner. Every other event is asked below as it is. -/
def Service.onProtocol (service : Service M) (roles : List Role) :
    Channel (GSig M) (GSig M) (List Role × Stop) Unit where
  clause
    | .given (.request key) owner [] at_ ins payload τ, _ =>
        if owner ∈ roles then
          match service.answer key ins payload τ with
          | some (some reply) => .done (reply, ())
          | some none => .halt ([owner], .declared .reject at_)
          | none =>
              .call (.given (.request key) owner [] at_ ins payload τ) fun v => .done (v, ())
        else .call (.given (.request key) owner [] at_ ins payload τ) fun v => .done (v, ())
    | op, _ => .call op fun v => .done (v, ())

/-- The effect is a request that the service answers: nobody hears it, and the service has an
answer to what it carries. -/
def Service.Serves (service : Service M) : ROp M → Prop
  | .own (.request key) [] _ ins payload τ => (service.answer key ins payload τ).isSome
  | _ => False

/-- A role's side asks the marks of an attempt below as they are. -/
theorem Service.onRole_marks (service : Service M) : service.onRole.PassesMarks :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The law of the pair**, for a role that is served: the role under its side is a projection
of the protocol under the protocol's side. -/
theorem Service.projects (service : Service M) {roles : List Role} {me : Role}
    (served : me ∈ roles) :
    Projects M me id (service.onProtocol roles).marked service.onRole :=
  Projects.ofEvents service.onRole_marks
    (fun _ _ notGetter => .gave notGetter (.done rfl))
    (fun _ _ giverNe mem => .got giverNe mem (.done ⟨rfl, rfl⟩))
    (fun _ _ giverNe notMem => .passed giverNe notMem (.done rfl))
    (fun {kind hearers at_ ins payload τ} _ => by
      cases kind with
      | coin law => exact .owned fun _ => .done ⟨rfl, rfl⟩
      | request key =>
          cases hearers with
          | cons hearer rest => exact .owned fun _ => .done ⟨rfl, rfl⟩
          | nil =>
              show MProj M me _ (Marked.ofProtocol M (if _ then _ else _))
                (match service.answer key ins payload τ with
                  | some (some reply) => _ | some none => _ | none => _)
              split
              · cases service.answer key ins payload τ with
                | none => exact .owned fun _ => .done ⟨rfl, rfl⟩
                | some reply =>
                    cases reply with
                    | none => exact .stopsHere (by simp)
                    | some reply => exact .done ⟨rfl, rfl⟩
              · exact absurd served ‹_›)
    (fun {kind owner hearers at_ ins payload τ} _ ownerNe mem => by
      cases kind with
      | coin law => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩
      | request key =>
          cases hearers with
          | nil => exact absurd mem (by simp)
          | cons hearer rest => exact .heard ownerNe mem fun _ => .done ⟨rfl, rfl⟩)
    (fun {kind owner hearers at_ ins payload τ} _ ownerNe notMem => by
      cases kind with
      | coin law => exact .unheard ownerNe notMem fun _ => .done rfl
      | request key =>
          cases hearers with
          | cons hearer rest => exact .unheard ownerNe notMem fun _ => .done rfl
          | nil =>
              show MProj M me _ (Marked.ofProtocol M (if _ then _ else _)) _
              split
              · cases service.answer key ins payload τ with
                | none => exact .unheard ownerNe notMem fun _ => .done rfl
                | some reply =>
                    cases reply with
                    | none => exact .stopsElsewhere (by simpa using ownerNe.symm)
                    | some reply => exact .done rfl
              · exact .unheard ownerNe notMem fun _ => .done rfl)

/-- **The protocol's side names a role that it serves in every stop.** -/
theorem Service.blames (service : Service M) (roles : List Role) :
    (service.onProtocol roles).marked.Blames roles := by
  intro op s
  cases op with
  | «begin» o at_ => exact ⟨trivial, fun _ _ => trivial⟩
  | settle o at_ => exact ⟨trivial, fun _ _ => trivial⟩
  | event op =>
      cases op with
      | flow kind giver getters at_ τ x => exact ⟨trivial, fun _ _ => trivial⟩
      | given kind owner hearers at_ ins payload τ =>
          cases kind with
          | coin law => exact ⟨trivial, fun _ _ => trivial⟩
          | request key =>
              cases hearers with
              | cons hearer rest => exact ⟨trivial, fun _ _ => trivial⟩
              | nil =>
                  show Process.Each _ _ _ _ (Marked.ofProtocol M (if _ then _ else _))
                  split
                  · rename_i among
                    cases service.answer key ins payload τ with
                    | none => exact ⟨trivial, fun _ _ => trivial⟩
                    | some reply =>
                        cases reply with
                        | none => exact ⟨by simp, fun r mem => by simp at mem; exact mem ▸ among⟩
                        | some reply => exact trivial
                  · exact ⟨trivial, fun _ _ => trivial⟩

/-- **The service as a line of a scheme**, serving the prover and the verifier. It keeps no
state, and each role's view of the protocol's state is that state. -/
def Service.line (service : Service M) (prover verifier : Role) : Line M prover verifier where
  σ := Unit
  start := .ok ()
  onProtocol := (service.onProtocol [prover, verifier]).marked
  onProver := ⟨Unit, .ok (), service.onRole⟩
  onVerifier := ⟨Unit, .ok (), service.onRole⟩
  viewP := id
  viewV := id
  startP := rfl
  startV := rfl
  proverLaw := service.projects (by simp)
  verifierLaw := service.projects (by simp)
  blames := service.blames [prover, verifier]

/-- **A role's side lets attempts through**: it asks below everything but a request that it
answers, and a coin is no request. -/
theorem Service.onRole_through (service : Service M) : service.onRole.LetsAttemptsThrough where
  marks := service.onRole_marks
  coins := fun _ _ _ _ _ _ => rfl
  others := fun op s is => by
    cases op with
    | own kind hearers at_ ins payload τ =>
        cases kind with
        | coin law => exact ⟨is, fun _ _ => trivial⟩
        | request key =>
            cases hearers with
            | cons hearer rest => exact ⟨rfl, fun _ _ => trivial⟩
            | nil =>
                simp only [Service.onRole]
                cases service.answer key ins payload τ with
                | none => exact ⟨rfl, fun _ _ => trivial⟩
                | some reply => cases reply <;> exact trivial
    | give kind getters at_ τ x => exact ⟨rfl, fun _ _ => trivial⟩
    | get kind giver at_ τ => exact ⟨rfl, fun _ _ => trivial⟩
    | hear kind owner at_ τ => exact ⟨rfl, fun _ _ => trivial⟩
    | «begin» at_ => exact nomatch is
    | settle at_ => exact nomatch is

/-- **The only stop of a role's side is a rejection.** -/
theorem Service.onRole_stops (service : Service M) {outside : Stop → Prop}
    (rejects : ∀ at_, outside (.declared .reject at_)) :
    ∀ op s, (service.onRole.clause op s).Stops outside := by
  intro op s
  cases op with
  | own kind hearers at_ ins payload τ =>
      cases kind with
      | coin law => exact fun _ _ => trivial
      | request key =>
          cases hearers with
          | cons hearer rest => exact fun _ _ => trivial
          | nil =>
              simp only [Service.onRole]
              cases service.answer key ins payload τ with
              | none => exact fun _ _ => trivial
              | some reply =>
                  cases reply with
                  | none => exact rejects at_
                  | some reply => exact trivial
  | give kind getters at_ τ x => exact fun _ _ => trivial
  | get kind giver at_ τ => exact fun _ _ => trivial
  | hear kind owner at_ τ => exact fun _ _ => trivial
  | «begin» at_ => exact fun _ _ => trivial
  | settle at_ => exact fun _ _ => trivial

/-- **Every stop of a role's side of the service's line is a rejection**, so the line's stops
meet every condition that a rejection meets. -/
theorem Service.roleLine_stops (service : Service M) {outside : Stop → Prop}
    (rejects : ∀ at_, outside (.declared .reject at_)) :
    RoleLine.StopsOnly (M := M) ⟨Unit, .ok (), service.onRole⟩ outside :=
  ⟨nofun, service.onRole_stops rejects⟩

/-- **A role under the service asks below no request that the service answers.** -/
theorem Service.onRole_unserved (service : Service M) {A : Type} (p : Program M A) :
    (service.onRole.run p ()).Each (fun _ _ => True) (fun op => ¬ service.Serves op)
      (fun _ => True) (fun _ => True) := by
  refine Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok) (fun _ _ => trivial)
    (fun _ stop => stop)
    (Process.Each.under (permitted := fun _ _ => True) (here := fun _ => True)
      (onDone := fun _ => True) service.onRole (fun op s _ => ?_) p ()
      (Process.Each.of_every (Process.every_true _ p)))
  cases op with
  | own kind hearers at_ ins payload τ =>
      cases kind with
      | coin law => exact ⟨fun h => h, fun _ _ => trivial⟩
      | request key =>
          cases hearers with
          | cons hearer rest => exact ⟨fun h => h, fun _ _ => trivial⟩
          | nil =>
              simp only [Service.onRole]
              cases found : service.answer key ins payload τ with
              | none => exact ⟨fun h => by simp [Service.Serves, found] at h, fun _ _ => trivial⟩
              | some reply =>
                  cases reply with
                  | none => exact trivial
                  | some reply => exact trivial
  | give kind getters at_ τ x => exact ⟨fun h => h, fun _ _ => trivial⟩
  | get kind giver at_ τ => exact ⟨fun h => h, fun _ _ => trivial⟩
  | hear kind owner at_ τ => exact ⟨fun h => h, fun _ _ => trivial⟩
  | «begin» at_ => exact ⟨fun h => h, fun _ _ => trivial⟩
  | settle at_ => exact ⟨fun h => h, fun _ _ => trivial⟩

end

end Zkc.Core
