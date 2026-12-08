module

public import Zkc.Core.Scheme.LinesServed
public import Zkc.Core.Service.ChecksKnown
public import Zkc.Core.Meaning.ConformanceOccurrences

@[expose] public section

/-!
The openings and the tokens of a scheme's commit lines, and the checks of its verifier.

An opening is what a `check` of a commit line holds: the line's sealed name, the token, and
the rows told at positions (`Lines.Opening`, read from the check's operand by
`CommitForm.asOpening`). A request is an opening where it has the key and the operand type of
a `check` that the resolution found (`Lines.opened`). The opening's token is a sealed value of
the request's payload, at the sealed name of a line of the scheme (`Lines.opened_held`).

`Lines.tables` is what the ideal service of a commitment reads of a scheme's commit lines
(`CommitmentTables`), but for its tables. A configuration is a line's sealed name; a digest is
a token with its type; an opening is on the token that it holds; a request is an opening where
the lines open it; a check that passes is acknowledged at the unit type. Equality of the
model's values is an argument: a model has none, and the service compares tokens. What a table
is, and whether an opening agrees with one, are arguments too: a table must be a value that
the written reader's pair can hold (`CommitmentTables.Tokens.pair`), and that is decided with
the bridge from `committed` to `written`, which builds the reading of tokens in the reader's
messages. A reading that takes a line's sealed type as its token (`Lines.ReadsTokens`) has
openings on tokens that their payloads hold (`Lines.opensHeld`).

`Lines.serve` reads the resolution's check of the requests (`Lines.Data.serves`) once into its
clauses.

**The verifier's checks.** For a scheme with a commit line, of the verifier as the program has
it:

- every request of it is a `check` that the lines open, and it hears none
  (`Lines.verifier_onlyChecks`);
- on inputs whose sealed values are among a list of tokens, it checks only tokens that it was
  given or got (`Lines.verifier_checksKnown`: `CommitmentTables.Tokens.ChecksKnown` from that
  list), for any commitment's tables and reading of tokens whose openings are on tokens that
  their payloads hold; those of `Lines.tables` under `Lines.ReadsTokens` are.

Three facts give them. A role of a typed program holds no sealed value but those that it was
given or got (`roleMeaning_keepsSealed`). Every effect of the role is an event of the entry's
shape, a request with the event's operand types and result type (`roleMeaning_ofShape`). And
the resolution refused a scheme in which a request has a hearer, is not a request of a line,
or is the verifier's and no `check`: so the verifier hears no request, and a request of it is
a `check`, whose result is the unit.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- **An opening of a scheme's commit lines**: the sealed name of the line, the token, and the
rows told at positions. The name and the token say which token the opening is on; the rows and
their positions are what a table is compared with (the `agrees` of `Lines.tables`). -/
structure Lines.Opening where
  name : Key
  digest : V.Ty
  token : M.Val digest
  position : V.Ty
  row : V.Ty
  claims : List (M.Val position × M.Val row)

/-- The opening that the operand of a `check` is; none for another request. -/
def CommitForm.asOpening : (form : CommitForm V) → M.Val form.operand → Option (Lines.Opening M)
  | .check name digest position row _ _, (_, token, positions, rows, _, _) =>
      some ⟨name, digest, token, position, row,
        (positions : List (M.Val position)).zip (rows : List (M.Val row))⟩
  | .commit .., _ => none
  | .opening .., _ => none

variable {M} in
/-- **An opening is on a sealed value of its operand**: the request is a `check`, the
opening's name is the form's, and whatever holds of every sealed value of the operand holds
of the opening's token. -/
theorem CommitForm.asOpening_held {form : CommitForm V} {operand : M.Val form.operand}
    {opening : Lines.Opening M} (found : form.asOpening M operand = some opening)
    (Q : Key → (representation : V.Ty) → M.Val representation → Prop)
    (held : M.EverySealed Q form.operand operand) :
    form.isCheck = true ∧ (∀ line, form.ofLine line = true → opening.name = line.name) ∧
      Q opening.name opening.digest opening.token := by
  cases form with
  | commit => cases found
  | opening => cases found
  | check name digest position row count proof =>
      obtain ⟨key, token, positions, rows, given, rest⟩ := operand
      cases found
      exact ⟨rfl, fun line ofLine => by simpa [CommitForm.ofLine] using ofLine, held.2.1⟩

variable {M} in
/-- A `check` has an opening. -/
theorem CommitForm.asOpening_isSome {form : CommitForm V} (isCheck : form.isCheck = true)
    (operand : M.Val form.operand) : (form.asOpening M operand).isSome = true := by
  cases form with
  | commit => cases isCheck
  | opening => cases isCheck
  | check name digest position row count proof =>
      obtain ⟨key, token, positions, rows, given, rest⟩ := operand
      rfl

/-- A `check` gives the unit. -/
theorem CommitForm.result_of_check {form : CommitForm V} (isCheck : form.isCheck = true) :
    form.result = .tuple .nil := by
  cases form with
  | commit => cases isCheck
  | opening => cases isCheck
  | check => rfl

namespace Lines

variable (L : Lines V)

/-- **The opening that a request is**: of the first request that the resolution found with
the request's key and operand type, where it is a `check`. -/
def opened (service : Key) (ins : List V.Ty) (payload : HList M.Val ins) :
    Option (Lines.Opening M) :=
  L.requests.findSome? fun r =>
    if at_ : r.key = service ∧ ins = [r.form.operand] then
      match at_.2 ▸ payload with
      | .cons operand .nil => r.form.asOpening M operand
    else none

/-- **What the ideal service reads of a scheme's commit lines, but for its tables.** A
configuration is a line's sealed name; a digest is a token with its type; an opening is on the
token that it holds; a request is an opening where the lines open it, acknowledged at the unit
type. Equality of the model's values, what a table is, and whether an opening agrees with one
are arguments. -/
def tables [equal : ∀ τ : V.Ty, DecidableEq (M.Val τ)] (Table : Type) [DecidableEq Table]
    (agrees : Lines.Opening M → Table → Bool) : CommitmentTables M where
  Cfg := Key
  Digest := (τ : V.Ty) × M.Val τ
  decCfg := inferInstance
  decDigest := inferInstance
  Table := Table
  decTable := inferInstance
  Opening := Lines.Opening M
  names o := (o.name, ⟨.sealed o.name o.digest, o.token⟩)
  agrees := agrees
  opened := L.opened M
  ack τ := if unit : τ = .tuple .nil then some (cast (congrArg M.Val unit.symm) ()) else none

/-- The configuration of a type that is a token of the lines: the sealed name of a line. -/
def tokenConfig : V.Ty → Option Key
  | .sealed name _ => if name ∈ L.commits.map (·.line.name) then some name else none
  | _ => none

/-- **A reading of tokens that is the lines'**: a type has a configuration where it is a
line's sealed type, and a token's digest is the token with its type. -/
structure ReadsTokens [equal : ∀ τ : V.Ty, DecidableEq (M.Val τ)] {Table : Type}
    [DecidableEq Table] {agrees : Lines.Opening M → Table → Bool} {Ins InsW : Type}
    (I : (L.tables M Table agrees).Tokens Ins InsW) : Prop where
  config : ∀ τ, I.config τ = L.tokenConfig τ
  digest : ∀ τ (x : M.Val τ), I.digest τ x = ⟨τ, x⟩

/-- **What the resolution's check of the requests says** (`Lines.Data.serves`), in the clauses
that are read here. -/
structure Serves : Prop where
  /-- A request that the resolution found is a request of a line of the scheme. -/
  ofLine : ∀ r ∈ L.requests, r.form.ofLine r.line = true ∧ ∃ c ∈ L.commits, c.line = r.line
  /-- With a commit line, every request of the entry's shape has no hearer and has an entry
  at its key, the types of its operands and its type, and is not the verifier's unless it is
  a `check`. -/
  events : L.declaration.commits ≠ [] → ∀ e ∈ L.entry.shape.events [] id,
    ∀ key owner hearers, e.cls = .given (.request key) owner hearers →
      hearers = [] ∧ ∃ r ∈ L.requests, r.key = key ∧ e.ins = [r.form.operand] ∧
        e.τ = r.form.result ∧ (r.form.isCheck = true ∨ owner ≠ L.verifier)

/-- The clauses of the resolution's check of the requests: with a commit line the table is
the requests that the rule finds at the entry's events (`requestedAt`), and what the rule
finds is a request of a line (`requestedAt_some`). -/
theorem serve : L.Serves := by
  have served := L.served
  unfold Lines.Data.serves at served
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.isEmpty_iff] at served
  obtain ⟨⟨_, each⟩, events⟩ := served
  refine ⟨fun r member => ?_, fun lines e member key owner hearers cls => ?_⟩
  · by_cases plain : L.declaration.commits = []
    · rw [L.requests_nil plain] at member
      cases member
    · rcases events with none | ⟨_, table⟩
      · exact absurd none plain
      · have here : (r.line, r.form) ∈
            (requestsOf L.declaration L.verifier (L.entry.shape.events [] id)).map (·.2) :=
          table ▸ List.mem_map.mpr ⟨r, member, rfl⟩
        obtain ⟨⟨site, line, form⟩, asked, same⟩ := List.mem_map.mp here
        obtain ⟨e, _, _, rule⟩ := mem_requestsOf.mp asked
        obtain ⟨_, ofLine, _⟩ := requestedAt_some rule
        obtain ⟨⟨_, c, found, sameLine, _⟩, _⟩ := each r member
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
        exact ⟨ofLine, c, found, sameLine⟩
  · rcases events with none | ⟨oks, table⟩
    · exact absurd none lines
    · obtain ⟨line, form, rule⟩ := requestedAt_request lines cls (oks e member)
      obtain ⟨_, _, owner', cls', shape, typed, owned⟩ := requestedAt_some rule
      rw [cls] at cls'
      cases cls'
      have asked : (line, form) ∈ L.requests.map fun r => (r.line, r.form) := by
        rw [table]
        exact List.mem_map.mpr ⟨(e.site, line, form), mem_requestsOf.mpr ⟨e, member, rfl, rule⟩, rfl⟩
      obtain ⟨r, found, same⟩ := List.mem_map.mp asked
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ⟨rfl, r, found, rfl, shape, typed, owned⟩

variable {M} {L}

/-- **An opening of the lines is on a sealed value of the request's payload**: whatever holds
of every sealed value of the payload holds of the opening's token, and the opening's name is
the sealed name of a line of the scheme. -/
theorem opened_held {service : Key} {ins : List V.Ty} {payload : HList M.Val ins}
    {opening : Lines.Opening M} (isOpening : L.opened M service ins payload = some opening)
    (Q : Key → (representation : V.Ty) → M.Val representation → Prop)
    (held : payload.All (M.EverySealed Q)) :
    Q opening.name opening.digest opening.token ∧
      opening.name ∈ L.commits.map (·.line.name) := by
  obtain ⟨r, member, found⟩ := List.exists_of_findSome?_eq_some isOpening
  split at found
  · next at_ =>
      obtain ⟨_, shape⟩ := at_
      subst shape
      cases payload with
      | cons operand rest =>
          cases rest with
          | nil =>
              have found : r.form.asOpening M operand = some opening := found
              obtain ⟨_, named, holds⟩ := CommitForm.asOpening_held found Q held.1
              obtain ⟨ofLine, c, line, same⟩ := L.serve.ofLine r member
              refine ⟨holds, ?_⟩
              rw [named r.line ofLine, ← same]
              exact List.mem_map_of_mem line
  · cases found

/-- **The openings of the lines' tables are on tokens that their payloads hold**, for a
reading of tokens that is the lines'. -/
theorem opensHeld [equal : ∀ τ : V.Ty, DecidableEq (M.Val τ)] {Table : Type}
    [DecidableEq Table] {agrees : Lines.Opening M → Table → Bool} {Ins InsW : Type}
    {I : (L.tables M Table agrees).Tokens Ins InsW} (reads : L.ReadsTokens M I) :
    I.OpensHeld := by
  intro service ins payload opening isOpening K held
  obtain ⟨among, isLine⟩ := opened_held (L := L) isOpening _ held
  have config := among opening.name (by
    rw [reads.config]
    simp only [tokenConfig, isLine, ite_true]
    rfl)
  rw [reads.digest] at config
  exact config

variable (M L) in
/-- **The role's requests are checks of the lines**: a request that it owns is one that the
lines open, and it hears none. -/
def OnlyChecks : ROp M → Prop
  | .own (.request service) _ _ ins payload _ => (L.opened M service ins payload).isSome = true
  | .hear (.request _) .. => False
  | _ => True

/-- **With a commit line, the verifier hears no request, and a request of it is a `check`
that the lines open**, whose result is the unit. -/
theorem verifier_request (lines : L.declaration.commits ≠ []) (op : ROp M)
    (ofShape : ROp.OfEvents L.verifier (L.entry.shape.events [] id) op) :
    ROp.NoSealedReply op ∧ L.OnlyChecks M op := by
  cases op with
  | own kind hearers at_ ins payload τ =>
      cases kind with
      | coin law => exact ⟨trivial, trivial⟩
      | request service =>
          obtain ⟨e, member, _, cls, operands, result⟩ := ofShape
          obtain ⟨_, r, found, key, shape, typed, check⟩ :=
            L.serve.events lines e member service L.verifier hearers cls
          have isCheck : r.form.isCheck = true := check.resolve_right (fun apart => apart rfl)
          have unit : τ = .tuple .nil := by
            rw [← result, typed, CommitForm.result_of_check isCheck]
          refine ⟨by rw [unit]; rfl, ?_⟩
          rw [operands] at shape
          subst shape
          obtain ⟨operand, rfl⟩ := HList.one payload
          show (L.opened M service _ (.cons operand .nil)).isSome = true
          rw [opened, List.findSome?_isSome_iff]
          exact ⟨r, found, by
            rw [dite_eq_left ⟨key, rfl⟩]
            exact CommitForm.asOpening_isSome isCheck operand⟩
  | hear kind owner at_ τ =>
      cases kind with
      | coin law => exact ⟨trivial, trivial⟩
      | request service =>
          obtain ⟨e, member, _, _, hearers, cls, heard⟩ := ofShape
          obtain ⟨none, _⟩ := L.serve.events lines e member service owner hearers cls
          rw [none] at heard
          cases heard
  | give kind getters at_ τ x => exact ⟨trivial, trivial⟩
  | get kind giver at_ τ => exact ⟨trivial, trivial⟩
  | «begin» w => exact ⟨trivial, trivial⟩
  | settle w => exact ⟨trivial, trivial⟩

/-- **Every request of the verifier of a scheme with a commit line is a check**: on every
path of replies, the verifier as the program has it hears no request, and each request of it
is one that the lines open. -/
theorem verifier_onlyChecks (lines : L.declaration.commits ≠ [])
    (ins : HList (RV M L.verifier) L.entry.ins) :
    (roleMeaning M L.admitted.program L.callee L.verifier [] ins).Each (fun _ _ => True)
      (L.OnlyChecks M) (fun _ => True) (fun _ => True) :=
  Process.Each.mono (fun _ _ allowed => allowed)
    (fun op here => (verifier_request lines op here.2).2) (fun _ done => done)
    (fun _ stopped => stopped)
    (roleMeaning_ofShape L.admitted.program L.callee L.verifier []
      (fun _ found => absurd found List.not_mem_nil) ins)

/-- **The verifier of a scheme with a commit line checks only tokens that it was given or
got**: on inputs whose sealed values are among a list of tokens, every check of the verifier
as the program has it is on a token of the list or on one that it got before the check. For
any commitment's tables and reading of tokens whose openings are on tokens that their payloads
hold. -/
theorem verifier_checksKnown {S : CommitmentTables M} {Ins InsW : Type} {I : S.Tokens Ins InsW}
    (opens : I.OpensHeld) (lines : L.declaration.commits ≠ [])
    (known : List (S.Cfg × S.Digest)) (ins : HList (RV M L.verifier) L.entry.ins)
    (held : ins.All (RV.All M (M.EverySealed (I.Among (· ∈ known))) L.verifier)) :
    I.ChecksKnown known (roleMeaning M L.admitted.program L.callee L.verifier [] ins) :=
  I.checksKnown_of_each opens _ known fun _ has =>
    Process.Each.mono (fun _ _ allowed => allowed)
      (fun op here => ⟨here.1, (verifier_request lines op here.2.2).1⟩)
      (fun _ _ => trivial) (fun _ _ => trivial)
      (Process.Each.and
        (roleMeaning_keepsSealed L.admitted.program L.callee L.verifier [] ins
          (HList.All.imp (fun a _ every holds =>
            Ty.everySealed_mono (fun _ _ _ among cfg config =>
              has _ (among cfg config)) a.ty _ (every holds)) held))
        (Process.Each.mono (fun _ _ _ => trivial) (fun _ here => here) (fun _ done => done)
          (fun _ stopped => stopped)
          (roleMeaning_ofShape L.admitted.program L.callee L.verifier []
            (fun _ found => absurd found List.not_mem_nil) ins)))

end Lines

end

end Zkc.Core
