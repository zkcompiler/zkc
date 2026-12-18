module

public import Demonstrandum.Semantics.Checked.HandleOrigin
public import Demonstrandum.Semantics.Checked.EffectBound
public import Demonstrandum.Bridge.Program.Decision

/-!
# Handle issuance and access in a positioned hearing

The initial table fixes the lower bound on newly issued positions. On
any returning path each handle in the result denotes a matching message
at or above that bound. A query using such a handle can read the table.

The hearing is over messages at names whose plain part is of any type, read at each node by a
reader that keeps names (`KeepsNames`): what it reads of an allowed message holds only allowed
handles. The reader of universal values is one (`valueReader_keepsNames`), and so is a reader of
chunks whose plain values hold no handle; the results at universal values are the general ones
at that reader.
-/

namespace Demonstrandum.Provenance

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/- Plain messages must be data. Each permitted oracle message introduces its precise name. -/
section

variable {c : Carriers} {P : OracleLabel → Nat → Prop} {v : Vocabulary} {I : Interpretation v}
variable {α Plain : Type} {p : Process I α} {post : α → Prop}
variable {msg : Heard (Val I.carrier) OracleLabel (Name OracleLabel)} {xv : Val I.carrier}

abbrev Named (I : Interpretation v) := Heard (Val I.carrier) OracleLabel (Name OracleLabel)
abbrev HearingOf (I : Interpretation v) (Plain α : Type) :=
  Hearing (Heard Plain OracleLabel (Name OracleLabel)) (CoinTypeOf v) (CoinOf I) α

def Allowed (P : OracleLabel → Nat → Prop) : Heard Plain OracleLabel (Name OracleLabel) → Prop
  | .plain _ => True
  | .oracle l n => P l n

def Observes (I : Interpretation v) (P : OracleLabel → Nat → Prop) (post : α → Prop) :
    HearingOf I Plain α → Prop
  | .reject => True
  | .done value => post value
  | .hear next => ∀ m, Allowed P m → Observes I P post (next m)
  | .coin _ next => ∀ r, Observes I P post (next r)

/-- A reader of messages at names keeps names: what it reads of an allowed message, at any
type, holds only allowed handles. -/
def KeepsNames (read : Reader I (Heard Plain OracleLabel (Name OracleLabel))) : Prop :=
  ∀ (P : OracleLabel → Nat → Prop) (type : GroundTy)
    (message : Heard Plain OracleLabel (Name OracleLabel)) (value : El I.carrier type),
    Allowed P message → read type message = some value → Known P (encode I.carrier type value)

variable {read : Reader I (Heard Plain OracleLabel (Name OracleLabel))}

theorem askedBy (keeps : KeepsNames read)
    (a : Operation I)
    (after : El I.carrier a.reply → HearingOf I Plain α)
    (next : ∀ x, Known P (encode I.carrier a.reply x) → Observes I P post (after x)) :
    Observes I P post (hearingAtBy I read a after) := by
  unfold hearingAtBy
  split
  · rw [Observes]
    intro message ok
    split
    next x got => exact next x (keeps P _ _ _ ok got)
    next => exact trivial
  · split
    next coin =>
      obtain ⟨decl, ns, ts, admitted, params⟩ := a
      have eq := declaration_of_key Core.coin decl ns ts admitted rfl coin
      subst eq
      have proof := isCoin_coinOf Core.coin ns ts rfl admitted
      exact fun r => next r (data P (isData_of_isCoin _ _ proof) r)
    next => exact trivial

/-- The hearing of a process that complies, over messages that a reader keeping names reads,
observes the predicate. -/
theorem hearsBy (keeps : KeepsNames read) (ok : Complies P post p) :
    Observes I P post (hearingOfBy I read p) := by
  induction p using OracleComp.inductionOn with
  | pure x => exact ok
  | query_bind q k ih =>
    cases q with
    | inl a =>
      exact askedBy keeps a (fun r => hearingOfBy I read (k r)) (fun r h => ih r (ok.2 r h))
    | inr e => exact trivial

/-- The reader of universal values at names: a heard value, read at the type of the node. -/
def valueReader (I : Interpretation v) : Reader I (Named I) :=
  fun type message => (heardValue I message).bind (decode I.carrier type)

theorem heard (ok : Allowed P msg) (got : heardValue I msg = some xv) :
    Known P xv := by
  cases msg with
  | plain x =>
    simp only [heardValue] at got
    split at got <;> try contradiction
    rename_i no
    cases got
    exact plain P _ (Bool.eq_false_iff.mpr no)
  | oracle l n =>
    cases got
    exact ok

theorem valueReader_keepsNames : KeepsNames (valueReader I) := by
  intro P type message value ok got
  simp only [valueReader, Option.bind_eq_some_iff] at got
  obtain ⟨found, held, decoded⟩ := got
  rw [reencode _ _ _ decoded]
  exact heard ok held

theorem reading_hearingAt (a : Operation I)
    (after : El I.carrier a.reply → Hearing (Val I.carrier) (CoinTypeOf v) (CoinOf I) α) :
    (hearingAt I a after).reading (heardValue I) =
      hearingAtBy I (valueReader I) a fun r => (after r).reading (heardValue I) := by
  unfold hearingAt hearingAtBy
  split
  · rw [Hearing.reading]
    congr 1
    funext message
    simp only [valueReader]
    cases heardValue I message with
    | none => rfl
    | some found =>
      simp only [Option.bind_some]
      cases decode I.carrier a.reply found <;> rfl
  · split
    next coin =>
      obtain ⟨decl, ns, ts, admitted, params⟩ := a
      have eq := declaration_of_key Core.coin decl ns ts admitted rfl coin
      subst eq
      rfl
    next => rfl

/-- The hearing of a process over universal values, read through the heard values, is its
hearing over messages at names read by the reader of universal values. -/
theorem reading_hearingOf (p : Process I α) :
    (hearingOf I p).reading (heardValue I) = hearingOfBy I (valueReader I) p := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q k ih =>
    cases q with
    | inl a =>
      exact (reading_hearingAt a fun r => hearingOf I (k r)).trans
        (congrArg (hearingAtBy I (valueReader I) a) (funext ih))
    | inr e => rfl

theorem hears (ok : Complies P post p) :
    Observes I P post ((hearingOf I p).reading (heardValue I)) := by
  rw [reading_hearingOf]
  exact hearsBy valueReader_keepsNames ok

end

/- A name at every prefix denotes a matching position, for arbitrary handle representations. -/
section

variable {c : Carriers} {P : OracleLabel → Nat → Prop} {v : Vocabulary} {I : Interpretation v}
variable {α : Type} {ns : List Nat} {t : Ty} {post : α → Prop} {res : α}
variable {H : OracleLabel → Type} {xv : Val I.carrier} {t last : Handles OracleLabel H}
variable {Plain : Type} {h : HearingOf I Plain α}
variable {path : Path (Heard Plain OracleLabel H) (CoinTypeOf v) (CoinOf I)}

def Located (t : Handles OracleLabel H) (l : OracleLabel) (n : Nat) : Prop :=
  ∃ payload, t[n]? = some ⟨l, payload⟩

/-- A handle within the part of the table contributed by this hearing. -/
def Issued (first : Nat) (t : Handles OracleLabel H) (l : OracleLabel) (n : Nat) :=
  first ≤ n ∧ Located t l n

def Covers (P : OracleLabel → Nat → Prop) (first : Nat) (t : Handles OracleLabel H) : Prop :=
  ∀ l n, Issued first t l n → P l n

theorem current (l : OracleLabel) (a : H l) :
    Located (t ++ ⟨l, a⟩ :: last) l t.length :=
  ⟨a, by simp⟩

theorem Covers.latest (m : Heard Plain OracleLabel H)
    (covers : Covers P t.length (t ++ Heard.handles [m] ++ last)) :
    Allowed P (m.named t.length) := by
  cases m with
  | plain => trivial
  | oracle l a =>
    rw [List.append_assoc] at covers
    exact covers _ _ ⟨le_rfl, current l a⟩

theorem progress [DecidableEq (CoinTypeOf v)]
    {atEnd : Hearing (Heard Plain OracleLabel H) (CoinTypeOf v) (CoinOf I)
      (α × Handles OracleLabel H)}
    (hit : (Hearing.positioned t h).advance path = some atEnd)
    (guard : Observes I P post h)
    (covers : Covers P t.length (t ++ Heard.handles (Path.messages path))) :
    ∃ next, atEnd = Hearing.positioned (t ++ Heard.handles (Path.messages path)) next ∧
      Observes I P post next := by
  induction path generalizing h t with
  | nil =>
    rw [Hearing.advance] at hit
    cases hit
    exact ⟨h, by simp [Path.messages, Heard.handles], guard⟩
  | cons step rest ih =>
    cases step with
    | heard m =>
      cases h <;> simp only [Hearing.positioned, Hearing.advance] at hit <;> try contradiction
      have split : Heard.handles (Path.messages (Path.Step.heard m :: rest)) =
          Heard.handles [m] ++ Heard.handles (Path.messages rest) := by cases m <;> rfl
      rw [split, ← List.append_assoc] at covers ⊢
      exact ih hit (guard (m.named t.length) (Covers.latest m covers))
        (fun l n bound => covers l n ⟨le_trans (by simp) bound.1, bound.2⟩)
    | coin type value =>
      cases h <;> simp only [Hearing.positioned, Hearing.advance] at hit <;> try contradiction
      split at hit <;> try contradiction
      exact ih hit (guard _) covers

theorem reached [DecidableEq (CoinTypeOf v)]
    {post : (OracleLabel → Nat → Prop) → α → Prop}
    (hit : (Hearing.positioned t h).advance path = some (.done (res, last)))
    (guard : ∀ P, Covers P 0 t → Observes I P (post P) h) :
    last = t ++ Heard.handles (Path.messages path) ∧ post (Located last) res := by
  let all := t ++ Heard.handles (Path.messages path)
  have includes : Covers (Located all) 0 t := by
    rintro l n ⟨_, a, atN⟩
    refine ⟨a, ?_⟩
    unfold all
    rw [List.getElem?_append_left
      (List.getElem?_eq_some_iff.mp atN).1, atN]
  obtain ⟨next, same, valid⟩ := progress hit (guard (Located all) includes) (fun _ _ h => h.2)
  cases next <;> simp only [Hearing.positioned] at same <;> try contradiction
  cases same
  exact ⟨rfl, valid⟩

variable {beginning : Start} {listener judge : Resolved}
    {claim : El I.carrier beginning.claim}

theorem isolated [DecidableEq (CoinTypeOf v)]
    {post : (OracleLabel → Nat → Prop) → α → Prop}
    (hit : (Hearing.positioned t h).advance path = some (.done (res, last)))
    (guard : ∀ P, Observes I P (post P) h) :
    last = t ++ Heard.handles (Path.messages path) ∧ post (Issued t.length last) res := by
  let all := t ++ Heard.handles (Path.messages path)
  obtain ⟨next, same, valid⟩ := progress hit (guard (Issued t.length all)) (fun _ _ h => h)
  cases next <;> simp only [Hearing.positioned] at same <;> try contradiction
  cases same
  exact ⟨rfl, valid⟩

/-- **What checked code that makes no handle gives holds only handles that it heard.** On a
returning path of its hearing over messages that a reader keeping names reads, from any table
and at arguments whose handles every predicate allows, so that they hold none: the table at the
end is the table at the start and then the commitments of the path, and the value given holds
only handles issued at or after the start, each at a commitment of its label. -/
theorem recordedBy [DecidableEq (CoinTypeOf v)]
    {read : Reader I (Heard Plain OracleLabel (Name OracleLabel))} (keeps : KeepsNames read)
    (checked : listener.checked v = true) (makesNone : listener.makesNoHandle = true)
    {arguments : List (Val I.carrier)} (plainArguments : ∀ P, Knows P arguments)
    {path : Path (Heard Plain OracleLabel H) (CoinTypeOf v) (CoinOf I)}
    (hit : (Hearing.positioned t
      (hearingOfBy I read (meaning I listener ns arguments))).advance path =
        some (.done (xv, last))) :
    last = t ++ Heard.handles (Path.messages path) ∧ Known (Issued t.length last) xv := by
  refine isolated (post := fun P => Known P) hit ?_
  intro P
  exact hearsBy keeps (Provenance.of_checked (P := P) I false _ checked makesNone ns _
    (plainArguments P))

/-- On a returning path of the hearing of checked code that makes no handle, the value heard
holds only handles issued at or after the start. -/
theorem recorded [DecidableEq (CoinTypeOf v)]
    {path : Path (Heard (Val I.carrier) OracleLabel H) (CoinTypeOf v) (CoinOf I)}
    (checked : listener.checked v = true) (makesNone : listener.makesNoHandle = true)
    (hit : (Hearing.positioned t
      ((interactionOf I beginning (meaning I listener) (meaning I judge) ns).hearing
        claim)).advance path = some (.done (xv, last))) :
    last = t ++ Heard.handles (Path.messages path) ∧ Known (Issued t.length last) xv := by
  have same : (interactionOf I beginning (meaning I listener) (meaning I judge) ns).hearing
      claim = hearingOfBy I (valueReader I) (meaning I listener ns (beginning.given I claim)) :=
    reading_hearingOf _
  rw [same] at hit
  exact recordedBy valueReader_keepsNames checked makesNone
    (fun P => plainList P _ (Start.given_holdsNoHandle I beginning claim)) hit

end

/- Query arguments use a known handle and every answer is data, even on other paths. -/
section

variable {k : GroundTy} {i n : Nat} {P : OracleLabel → Nat → Prop} {v : Vocabulary}
variable {I : Interpretation v} {α : Type} {idk : Key} {p : Process I α} {post : α → Prop}
variable {op : Operation I} {lab : OracleLabel} {num : Nat} {S : OracleLabel → Type}

/-- A data-only reply stays data at every admitted static application. -/
theorem replyData (op : Operation I)
    (checked : op.declaration.reply.isData
      (fun i => (op.declaration.statics.types[i]?.map (·.isData)).getD false) = true) :
    op.reply.isData = true := by
  have typed := op.admitted
  simp only [admits, Bool.and_eq_true] at typed
  have instanceOf := typed.1.2
  have count := length_of_admitsTypes _ _ instanceOf
  refine isData_eval _ _ _ ?_ _ _ checked
  intro i need args
  cases h : op.declaration.statics.types[i]? with
  | none => simp [h] at need
  | some bound =>
    simp [h] at need
    have inside : i < op.types.length := by
      rw [count]; exact (List.getElem?_eq_some_iff.mp h).1
    have cls := ofClass_of_admitsTypes _ _ instanceOf _ bound _ h (List.getElem?_eq_getElem inside)
    simp only [Operation.statics, Statics.ofTypes, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem inside, Option.map_some, Option.getD_some]
    exact boundData need cls

theorem queryData (op : Operation I) (query : op.declaration.key = .ofKind idk .query) :
    GroundTy.isData op.reply = true := by
  obtain ⟨kind, found, decl⟩ := op.declared_kind query
  have ok := I.kind_isData found
  simp only [KindDecl.isData, Bool.and_eq_true] at ok
  apply replyData
  rw [decl]
  exact ok.2

theorem queryKey {key : OperationKey} (only : InterfaceBound.queries.admits key = true) :
    ∃ k, key = .ofKind k .query := by
  cases key with
  | declared => contradiction
  | ofKind k what => cases what <;> first | contradiction | exact ⟨k, rfl⟩

theorem uses (ok : Knows P (encodeAll I.carrier _ op.arguments))
    (query : op.declaration.key = .ofKind idk .query) :
    ∃ request, op.query? = some request ∧ P request.1 request.2.1 := by
  obtain ⟨_, num, index, encoded⟩ := op.query_shape query
  rw [encoded] at ok
  exact ⟨_, op.query_of_arguments query num index encoded, ok.1⟩

/-- All queries satisfy the address predicate for every sequence of typed replies. -/
def Access (P : OracleLabel → Nat → Prop) (p : Process I α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun node _ after => match node with
      | .inl a => (∃ request, a.query? = some request ∧ P request.1 request.2.1) ∧
          ∀ ans, after ans
      | .inr _ => True) p

theorem permits {keys : List OperationKey}
    (queries : ∀ k ∈ keys, InterfaceBound.queries.admits k = true)
    (only : Effects.Only keys p) (ok : Complies P post p) : Access P p := by
  induction p using OracleComp.inductionOn with
  | pure => trivial
  | query_bind q k ih =>
    cases q with
    | inr => trivial
    | inl a =>
      obtain ⟨_, query⟩ := queryKey (queries _ only.1)
      exact ⟨uses ok.1 query, fun r => ih r (only.2 r) (ok.2 r (data P (queryData a query) r))⟩

theorem Access.reads {sent : List (Sent I)}
    (ok : Access P p) (has : ∀ l n, P l n → Located sent l n) :
    ReadsFrom sent p := by
  induction p using OracleComp.inductionOn with
  | pure x => exact .pure x
  | query_bind q k ih =>
    cases q with
    | inl a =>
      obtain ⟨⟨req, asked, granted⟩, rest⟩ := ok
      obtain ⟨payload, atN⟩ := has _ _ granted
      exact ReadsFrom.query (rest := k) asked atN (ih _ (rest _))
    | inr e =>
      have eq : (liftM ((signature I).query (.inr e)) >>= k) = exit e :=
        eq_exit_of_exitAt (by rfl)
      rw [eq]
      exact .exit e

theorem locatedTable {table : Handles OracleLabel (Salted S (PayloadOf I))}
    (issued : Located table lab num) : Located (Sent.ofHandles table) lab num := by
  obtain ⟨⟨salt, payload⟩, atN⟩ := issued
  exact ⟨payload, by rw [Sent.ofHandles, List.getElem?_map, atN]; rfl⟩

theorem stored {table : Handles OracleLabel (Salted S (PayloadOf I))}
    (ok : Access (Issued n table) p) : ReadsFrom (Sent.ofHandles table) p :=
  ok.reads (fun _ _ i => locatedTable i.2)

end

end

end Demonstrandum.Provenance
