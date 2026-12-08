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

Not stated here: that a run of the served roles is a run of the roles with their requests
answered below by a world that computes the same members.
-/

namespace Zkc.Core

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
  obtain ⟨⟨⟨⟨⟨_, ofDeclaration⟩, _⟩, each⟩, _⟩, _⟩ := served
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
