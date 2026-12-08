module

public import Zkc.Core.Scheme.Line.AboveRetry
public import Zkc.Core.Program.ListsLemmas

@[expose] public section

/-!
A service that answers requests in place, as a line of a scheme.

On main the world of a run answers a request by its occurrence. A commitment that is computed
answers by what the request carries: a `commit` is the module's function of the data, a `check`
its function of the token, the claims and the proof. `Service` is such an answer, a function of
a request's key, its operands, the type of its result and its occurrence: nothing, where the
request is not the service's; a reply; or a stop of the role that asked. A check that fails
has no reply: the service stops the role with reason `reject` at the request.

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

The two properties that a statement about a retried role asks of each line inside the retry
hold of a role's side: it lets attempts through (`Service.onRole_through`), and its stops are
the service's (`Service.onRole_stops`, `Service.roleLine_stops`). The service of a scheme's
commit lines (`Lines.service`) is under the deployed role, outside the retry, and does not use
them.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- **How a service answers a request in place**, from the request's key, its operands, the
type of its result and its occurrence: `none` where the request is not the service's, a reply,
or the stop of the role that asked (the stop of what the service computes, or a rejection that
the service makes at the occurrence). -/
structure Service where
  answer : (key : Key) → (ins : List V.Ty) → HList M.Val ins → (τ : V.Ty) → Occurrence →
    Option (Except Stop (M.Val τ))

variable {M}

/-- **The service under a role**: a request of the role that nobody hears and that the service
answers is answered in place, or stops the role as the answer says. Every other effect is
asked below as it is. -/
def Service.onRole (service : Service M) : Channel (RSig M) (RSig M) Stop Unit where
  clause
    | .own (.request key) [] at_ ins payload τ, _ =>
        match service.answer key ins payload τ at_ with
        | some (.ok reply) => .done (reply, ())
        | some (.error why) => .halt why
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
          match service.answer key ins payload τ at_ with
          | some (.ok reply) => .done (reply, ())
          | some (.error why) => .halt ([owner], why)
          | none =>
              .call (.given (.request key) owner [] at_ ins payload τ) fun v => .done (v, ())
        else .call (.given (.request key) owner [] at_ ins payload τ) fun v => .done (v, ())
    | op, _ => .call op fun v => .done (v, ())

/-- The effect is a request that the service answers: nobody hears it, and the service has an
answer to what it carries. -/
def Service.Serves (service : Service M) : ROp M → Prop
  | .own (.request key) [] at_ ins payload τ => (service.answer key ins payload τ at_).isSome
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
                (match service.answer key ins payload τ at_ with
                  | some (.ok reply) => _ | some (.error why) => _ | none => _)
              split
              · cases service.answer key ins payload τ at_ with
                | none => exact .owned fun _ => .done ⟨rfl, rfl⟩
                | some reply =>
                    cases reply with
                    | error why => exact .stopsHere (by simp)
                    | ok reply => exact .done ⟨rfl, rfl⟩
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
              · cases service.answer key ins payload τ at_ with
                | none => exact .unheard ownerNe notMem fun _ => .done rfl
                | some reply =>
                    cases reply with
                    | error why => exact .stopsElsewhere (by simpa using ownerNe.symm)
                    | ok reply => exact .done rfl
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
                    cases service.answer key ins payload τ at_ with
                    | none => exact ⟨trivial, fun _ _ => trivial⟩
                    | some reply =>
                        cases reply with
                        | error why => exact ⟨by simp, fun r mem => by simp at mem; exact mem ▸ among⟩
                        | ok reply => exact trivial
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
                cases service.answer key ins payload τ at_ with
                | none => exact ⟨rfl, fun _ _ => trivial⟩
                | some reply => cases reply <;> exact trivial
    | give kind getters at_ τ x => exact ⟨rfl, fun _ _ => trivial⟩
    | get kind giver at_ τ => exact ⟨rfl, fun _ _ => trivial⟩
    | hear kind owner at_ τ => exact ⟨rfl, fun _ _ => trivial⟩
    | «begin» at_ => exact nomatch is
    | settle at_ => exact nomatch is

/-- **Every stop of a service meets a condition.** -/
def Service.StopsOnly (service : Service M) (outside : Stop → Prop) : Prop :=
  ∀ key ins payload τ at_ why, service.answer key ins payload τ at_ = some (.error why) →
    outside why

/-- **The stops of a role's side are the service's.** -/
theorem Service.onRole_stops (service : Service M) {outside : Stop → Prop}
    (quiet : service.StopsOnly outside) :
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
              cases found : service.answer key ins payload τ at_ with
              | none => exact fun _ _ => trivial
              | some reply =>
                  cases reply with
                  | error why => exact quiet _ _ _ _ _ _ found
                  | ok reply => exact trivial
  | give kind getters at_ τ x => exact fun _ _ => trivial
  | get kind giver at_ τ => exact fun _ _ => trivial
  | hear kind owner at_ τ => exact fun _ _ => trivial
  | «begin» at_ => exact fun _ _ => trivial
  | settle at_ => exact fun _ _ => trivial

/-- **Every stop of a role's side of the service's line is the service's**, so the line's
stops meet every condition that the service's meet. -/
theorem Service.roleLine_stops (service : Service M) {outside : Stop → Prop}
    (quiet : service.StopsOnly outside) :
    RoleLine.StopsOnly (M := M) ⟨Unit, .ok (), service.onRole⟩ outside :=
  ⟨nofun, service.onRole_stops quiet⟩

/-! ## A service from its entries -/

/-- **One request that a service answers**: its key, the type of its one operand, the type of
its result, and the answer from the operand and the request's occurrence. -/
structure Service.Entry (M : Model V) where
  key : Key
  operand : V.Ty
  result : V.Ty
  run : M.Val operand → Occurrence → Except Stop (M.Val result)

/-- The entry's answer to a request: its own, where the request has its key, its operand's type
and its result's type; nothing otherwise. -/
def Service.Entry.answer (e : Service.Entry M) (key : Key) (ins : List V.Ty)
    (payload : HList M.Val ins) (τ : V.Ty) (at_ : Occurrence) :
    Option (Except Stop (M.Val τ)) :=
  if h : key = e.key ∧ ins = [e.operand] ∧ τ = e.result then
    match h.2.1 ▸ payload with
    | .cons v .nil => some (h.2.2 ▸ e.run v at_)
  else none

/-- **The service of a list of entries**: a request is answered by the first entry that has
its key, its operand's type and its result's type. -/
def Service.ofEntries (entries : List (Service.Entry M)) : Service M where
  answer key ins payload τ at_ := entries.findSome? fun e => e.answer key ins payload τ at_

/-- A stop of an entry's answer is a stop of what the entry computes. -/
theorem Service.Entry.answer_stops (e : Service.Entry M) {outside : Stop → Prop}
    (quiet : ∀ v at_ why, e.run v at_ = .error why → outside why)
    {key : Key} {ins : List V.Ty} {payload : HList M.Val ins} {τ : V.Ty} {at_ : Occurrence}
    {why : Stop} (stops : e.answer key ins payload τ at_ = some (.error why)) : outside why := by
  unfold Service.Entry.answer at stops
  split at stops
  · next h =>
      obtain ⟨_, rfl, rfl⟩ := h
      obtain ⟨v, rfl⟩ := HList.one payload
      exact quiet v at_ why (Option.some.inj stops)
  · cases stops

/-- **The stops of a service of entries are the stops of what its entries compute.** -/
theorem Service.ofEntries_stops (entries : List (Service.Entry M)) {outside : Stop → Prop}
    (quiet : ∀ e ∈ entries, ∀ v at_ why, e.run v at_ = .error why → outside why) :
    (Service.ofEntries entries).StopsOnly outside := by
  intro key ins payload τ at_ why stops
  obtain ⟨e, inside, answered⟩ := List.exists_of_findSome?_eq_some stops
  exact e.answer_stops (quiet e inside) answered

/-- A service with no entry answers nothing, so a role under it is the role. -/
theorem Service.ofEntries_nil_run {A : Type} :
    ∀ (p : Program M A), (Service.ofEntries (M := M) []).onRole.run p () = p.map (·, ())
  | .done _ => rfl
  | .halt _ => rfl
  | .call op k => by
      have here : (Service.ofEntries (M := M) []).onRole.clause op () =
          .call op fun v => .done (v, ()) := by
        cases op with
        | own kind hearers at_ ins payload τ =>
            cases kind with
            | coin law => rfl
            | request key => cases hearers <;> rfl
        | give kind getters at_ τ x => rfl
        | get kind giver at_ τ => rfl
        | hear kind owner at_ τ => rfl
        | «begin» at_ => rfl
        | settle at_ => rfl
      show ((Service.ofEntries (M := M) []).onRole.clause op ()).bind
          (fun out => (Service.ofEntries (M := M) []).onRole.run (k out.1) out.2) = _
      rw [here]
      show Process.call op (fun v => (Service.ofEntries (M := M) []).onRole.run (k v) ()) = _
      congr 1
      funext v
      exact Service.ofEntries_nil_run (k v)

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
              cases found : service.answer key ins payload τ at_ with
              | none => exact ⟨fun h => by simp [Service.Serves, found] at h, fun _ _ => trivial⟩
              | some reply => cases reply <;> exact trivial
  | give kind getters at_ τ x => exact ⟨fun h => h, fun _ _ => trivial⟩
  | get kind giver at_ τ => exact ⟨fun h => h, fun _ _ => trivial⟩
  | hear kind owner at_ τ => exact ⟨fun h => h, fun _ _ => trivial⟩
  | «begin» at_ => exact ⟨fun h => h, fun _ _ => trivial⟩
  | settle at_ => exact ⟨fun h => h, fun _ _ => trivial⟩

end

end Zkc.Core
