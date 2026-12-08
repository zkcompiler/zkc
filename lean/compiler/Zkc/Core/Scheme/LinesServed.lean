module

public import Zkc.Core.Scheme.Lines
public import Zkc.Core.Service.Served

@[expose] public section

/-!
The service of a scheme's commit lines, and the roles under it.

A scheme with a commit line asks three kinds of request of each line: `commit`, `opening`,
`check`. The resolution has, for each request of the entry, the member of the line's module at
the request's types (`Lines.requests`). `Lines.service` answers each of those requests in place
by that member: it gives the member the request's operand, and replies with what the member
gives; for a `check` it replies with the unit where the member gives `true` and stops the role
with the reason `reject` at the request's occurrence where it gives `false`
(`CommitForm.reply`). A stop of the member is the role's stop.

`Lines.provesServed` and `Lines.verifiesServed` are the prover and the verifier of the scheme
under its own lines (`Lines.proves`, `Lines.verifies`) with the service under them: the service
is outside the scheme's lines, its transport, its retry and its sampler, so every statement
about the roles under the scheme's own lines is about the roles that these two are made from.
For a scheme with no commit line the service has no entry and the two are `Lines.proves` and
`Lines.verifies` (`Lines.provesServed_plain`, `Lines.verifiesServed_plain`).

The rule of a line's request is `requestedAt`, and the record's check is that its table is
what the rule finds. Here is what the rule says, for the theorems that read the table: a
request with a line's key and types has the key and the types of its form
(`CommitForm.ofRequest_some`); what the rule finds at an event is a request of a line of the
declaration that nobody hears, and not the verifier's unless it is a `check`
(`requestedAt_some`); with a commit line the rule finds a request at every request that it
does not refuse (`requestedAt_request`).

Not stated here: that a run of the served roles is a run of the roles with their requests
answered below by a world that computes the same members.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- **A request with a line's key and types has the key and the types of its form**, and the
form is a request of the line. -/
theorem CommitForm.ofRequest_some {line : Commitment} {key : Key} {ins : List V.Ty} {τ : V.Ty}
    {form : CommitForm V} (found : CommitForm.ofRequest line key ins τ = some form) :
    key = form.keyOf line ∧ ins = [form.operand] ∧ τ = form.result ∧
      form.ofLine line = true := by
  unfold CommitForm.ofRequest at found
  split at found
  · next isCommit =>
      split at found
      · split at found
        · next named =>
            cases found
            exact ⟨isCommit, rfl, rfl, by simp [CommitForm.ofLine, named]⟩
        · cases found
      · cases found
  · split at found
    · next isOpening =>
        split at found
        · cases found
          exact ⟨isOpening, rfl, rfl, rfl⟩
        · cases found
    · split at found
      · next isCheck =>
          split at found
          · split at found
            · next named =>
                cases found
                obtain ⟨named, rfl⟩ := named
                exact ⟨isCheck, rfl, rfl, by simp [CommitForm.ofLine, named]⟩
            · cases found
          · cases found
      · cases found

/-- **What the rule finds at an event is a request of a line of the declaration**: nobody
hears it, it has the key of the line for its form and the form's types, the form is a request
of the line, and it is not the verifier's unless it is a `check`. -/
theorem requestedAt_some {declaration : Declaration} {verifier : Role} {e : ShapeEvent V}
    {line : Commitment} {form : CommitForm V}
    (found : requestedAt declaration verifier e = .ok (some (line, form))) :
    line ∈ declaration.commits ∧ form.ofLine line = true ∧
      ∃ owner, e.cls = .given (.request (form.keyOf line)) owner [] ∧
        e.ins = [form.operand] ∧ e.τ = form.result ∧
        (form.isCheck = true ∨ owner ≠ verifier) := by
  unfold requestedAt at found
  split at found
  · next key owner hearers cls =>
      split at found
      · cases found
      · split at found
        · cases found
        · next unheard =>
            split at found
            · cases found
            · next line' form' at_ =>
                split at found
                · next owned =>
                    cases found
                    obtain ⟨candidate, member, here⟩ := List.exists_of_findSome?_eq_some at_
                    cases request : CommitForm.ofRequest candidate key e.ins e.τ with
                    | none => rw [request] at here; cases here
                    | some form'' =>
                        rw [request] at here
                        cases here
                        obtain ⟨keyed, shape, typed, ofLine⟩ := CommitForm.ofRequest_some request
                        refine ⟨member, ofLine, owner, ?_, shape, typed, owned⟩
                        rw [cls, ← keyed, Decidable.not_not.mp unheard]
                · cases found
  · cases found

/-- **With a commit line, the rule finds a request at every request that it does not
refuse.** -/
theorem requestedAt_request {declaration : Declaration} {verifier : Role} {e : ShapeEvent V}
    {key : Key} {owner : Role} {hearers : List Role} (lines : declaration.commits ≠ [])
    (cls : e.cls = .given (.request key) owner hearers)
    (ok : (requestedAt declaration verifier e).isOk = true) :
    ∃ line form, requestedAt declaration verifier e = .ok (some (line, form)) := by
  unfold requestedAt at ok ⊢
  rw [cls] at ok ⊢
  simp only [List.isEmpty_iff, lines, ↓reduceIte] at ok ⊢
  split at ok
  · cases ok
  · next unheard =>
      split at ok
      · cases ok
      · next line form _ =>
          split at ok
          · next owned =>
              refine ⟨line, form, ?_⟩
              rw [ite_eq_right unheard]
              exact ite_eq_left owned
          · cases ok

/-- A request among those that the rule finds at events is found at one of them. -/
theorem mem_requestsOf {declaration : Declaration} {verifier : Role}
    {events : List (ShapeEvent V)} {site : Site} {line : Commitment} {form : CommitForm V} :
    (site, line, form) ∈ requestsOf declaration verifier events ↔
      ∃ e ∈ events, e.site = site ∧
        requestedAt declaration verifier e = .ok (some (line, form)) := by
  unfold requestsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, member, here⟩
    split at here
    · next line' form' found =>
        cases here
        exact ⟨e, member, rfl, found⟩
    · cases here
  · rintro ⟨e, member, rfl, found⟩
    exact ⟨e, member, by rw [found]⟩

end

namespace Lines

section
variable {V : Vocabulary} (M : Model V)

/-- **How a request of a commit line is served**: the member, on the request's operand, and
the request's reply from what it gives (`CommitForm.reply`). -/
def Request.entry {fns : List (FnHeader V)} (fnTable : FnTable M fns)
    (r : Lines.Request V fns) : Service.Entry M where
  key := r.key
  operand := r.form.operand
  result := r.form.result
  run v at_ :=
    match Local.result (r.member.eval M fnTable (r.form.args M v)) with
    | .ok (.cons out .nil) => r.form.reply M out at_
    | .error why => .error why

variable (L : Lines V)

/-- **The service of a scheme's commit lines**: each request that the resolution found a
member for, answered by that member. -/
def service : Service M :=
  Service.ofEntries (L.requests.map (Request.entry M (L.fnTable M)))

/-- **The prover of a scheme with its commit lines served**: the prover under the scheme's own
lines, with the service under it. -/
def provesServed (world : Challenge) (ins : HList (RV M L.prover) L.entry.ins) :
    Program M (HList (RV M L.prover) L.entry.outs × List (M.Val L.unitTy)) :=
  ((L.service M).onRole.run (L.proves M world ins) ()).map (·.1)

/-- **The verifier of a scheme with its commit lines served**: the verifier under the scheme's
own lines, with the service under it. -/
def verifiesServed (world : Challenge) (ins : HList (RV M L.verifier) L.entry.ins)
    (proof : List (M.Val L.unitTy)) : Program M (HList (RV M L.verifier) L.entry.outs) :=
  ((L.service M).onRole.run (L.verifies M world ins proof) ()).map (·.1)

/-- A scheme with no commit line has no request that a line serves. -/
theorem requests_nil (plain : L.declaration.commits = []) : L.requests = [] := by
  have served := L.served
  unfold Lines.Data.serves at served
  simp only [Bool.and_eq_true, decide_eq_true_eq] at served
  obtain ⟨⟨⟨⟨_, ofDeclaration⟩, _⟩, each⟩, _⟩ := served
  have lines : L.commits = [] := List.map_eq_nil_iff.mp (ofDeclaration.trans plain)
  rw [lines] at each
  cases found : L.requests with
  | nil => rfl
  | cons r rest =>
      rw [found] at each
      simp at each

/-- **A scheme with no commit line proves as under its own lines.** -/
theorem provesServed_plain (plain : L.declaration.commits = []) (world : Challenge)
    (ins : HList (RV M L.prover) L.entry.ins) :
    L.provesServed M world ins = L.proves M world ins := by
  unfold provesServed service
  rw [L.requests_nil plain, List.map_nil, Service.ofEntries_nil_run, Process.map_map]
  exact Process.map_id' _

/-- **A scheme with no commit line verifies as under its own lines.** -/
theorem verifiesServed_plain (plain : L.declaration.commits = []) (world : Challenge)
    (ins : HList (RV M L.verifier) L.entry.ins) (proof : List (M.Val L.unitTy)) :
    L.verifiesServed M world ins proof = L.verifies M world ins proof := by
  unfold verifiesServed service
  rw [L.requests_nil plain, List.map_nil, Service.ofEntries_nil_run, Process.map_map]
  exact Process.map_id' _

end

end Lines

end Zkc.Core
