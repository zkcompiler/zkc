module

public import Demonstrandum.Bridge.Opening.CheckedDecision
public import Demonstrandum.Bridge.Line.Speaker
import Demonstrandum.Semantics.Kind

/-!
# The hearer under the handler that checks

A hearer of code performs the line's operations and the `receive` of the kinds. Under the
handler that checks it hears chunks; the theory hears messages at names, a chunk or a
commitment named by its handle. A path of chunks is reached where a path of messages at names,
mapped to their chunks, is reached (`Checking.Via`): a value of data reads no handle
(`Checking.plain`), and a commitment heard makes the next handle at the table's length
(`Checking.matching`), where the formats read one to one and a commitment is read back from its
bytes. So the checked hearing and the hearing at names, positioned at the table, reach the same
values (`checked_hearer`).

SKELETON: real.
-/

@[expose] public section

/-! ## Paths ending through a map on heard messages -/

namespace Demonstrandum.Opening.Checking

open Quod.Datum Demonstrandum OracleSpec OracleComp
open CheckedEffects

variable {M N C : Type} {D : C → Type} [DecidableEq C] {α : Type}
  (f : M → N)

/-- A hearing reaches a value along a path read through a map of messages: some path of
its own messages, mapped, is the path and reaches the value. -/
def Via (h : Hearing M C D α) (path : Path N C D) (out : α) : Prop :=
  ∃ sent, Path.mapHeard f sent = path ∧ h.advance sent = some (.done out)

/-- A hearing that rejects reaches nothing through a map. -/
theorem never_via (path : Path N C D) (out : α) : ¬Via f .reject path out := by
  rintro ⟨sent, _, ok⟩
  cases sent with
  | nil => cases ok
  | cons a => cases a <;> cases ok

/-- A hearing that is a value reaches, through a map, that value on the empty path only. -/
theorem done_via (x : α) (path : Path N C D) (out : α) :
    Via f (.done x) path out ↔ path = [] ∧ x = out := by
  constructor
  · rintro ⟨sent,rfl,ok⟩
    cases sent with
    | nil => exact ⟨rfl, Hearing.done.inj (Option.some.inj ok)⟩
    | cons a => cases a <;> cases ok
  · rintro ⟨rfl,rfl⟩
    exact ⟨[],rfl,rfl⟩

/-- A hearing that hears reaches a value through a map exactly where the path starts with
the map of a message and the rest reaches it from that message. -/
theorem hear_via (k : M → Hearing M C D α) (path : Path N C D) (out : α) :
    Via f (.hear k) path out ↔
      ∃ m rest, path = .heard (f m) :: rest ∧ Via f (k m) rest out := by
  constructor
  · rintro ⟨sent, rfl, ok⟩
    cases sent with
    | nil => cases ok
    | cons a tail =>
      cases a with
      | coin => cases ok
      | heard m => exact ⟨m,_,rfl,tail,rfl,ok⟩
  · rintro ⟨m,_,rfl,tail,rfl,ok⟩
    exact ⟨.heard m :: tail, rfl,ok⟩

/-- A hearing that draws a coin reaches a value through a map exactly where the path
starts with a coin of the type and the rest reaches it from that coin. -/
theorem coin_via (t : C) (k : D t → Hearing M C D α) (path : Path N C D) (out : α) :
    Via f (.coin t k) path out ↔
      ∃ x rest, path = .coin t x :: rest ∧ Via f (k x) rest out := by
  constructor
  · rintro ⟨sent,rfl,ok⟩
    cases sent with
    | nil => cases ok
    | cons a tail =>
      cases a with
      | heard => cases ok
      | coin s x =>
        rw [Hearing.advance] at ok
        split at ok
        next h => subst s; exact ⟨x,_,rfl,tail,rfl,ok⟩
        next => cases ok
  · rintro ⟨x,_,rfl,tail,rfl,ok⟩
    exact ⟨.coin t x :: tail, rfl,by simpa [Hearing.advance] using ok⟩

/-- Through the identity a hearing reaches what it reaches itself. -/
theorem via_id (h : Hearing M C D α) (path : Path M C D) (out : α) :
    Via (fun x => x) h path out ↔ h.advance path = some (.done out) := by
  simp [Via, Path.mapHeard_id]

/-- Two hearings that reach the same value after each coin, one directly and one through a
map, reach it alike after a coin of the type. -/
theorem along_coin (t : C) {left : D t → Hearing N C D α} {right : D t → Hearing M C D α}
    (out : α) (ih : ∀ x path, (left x).advance path = some (.done out) ↔
      Via f (right x) path out) (path : Path N C D) :
    (Hearing.coin t left).advance path = some (.done out) ↔
      Via f (.coin t right) path out := by
  rw [← via_id, coin_via, coin_via]
  simp only [via_id, ih]

end Demonstrandum.Opening.Checking

/-! ## Ordinary input reads no handle -/

namespace Demonstrandum.Opening.Checking

open Quod.Datum Demonstrandum OracleSpec OracleComp
open CheckedEffects

variable {v : Vocabulary} {I : Interpretation v} {α : Type} {g : Grounds} {profile : Nat}

/-- The bytes of a chunk. -/
abbrev Bytes := List UInt8
/-- A message heard at names: a chunk, or a commitment as the name of its handle. -/
abbrev Names := Heard Bytes OracleLabel (Name OracleLabel)
/-- A message of the theory: a chunk, or a commitment at a label. -/
abbrev Messages (I : Interpretation v) (g : Grounds) := Heard Bytes OracleLabel (ComOf I g)
/-- A hearing of messages at the coins of the vocabulary. -/
abbrev CoinHearing (I : Interpretation v) (M α : Type) := Hearing M (CoinTypeOf v) (CoinOf I) α

/-- At a type of data a plain chunk reads as the chunk reader reads it. -/
theorem reads_bytes (t : GroundTy) (data : t.isData = true) (b : Bytes) :
    heardChunk I profile t (.plain b) = chunkReader I profile t b := by
  simp only [heardChunk, holdsHandle_encode I.carrier t data]
  cases chunkReader I profile t b <;> simp

/-- At a type of data a commitment reads as nothing. -/
theorem ignores_handle (t : GroundTy) (data : t.isData = true) (l : OracleLabel) (n : Nat) :
    heardChunk I profile t (.oracle l n) = none := by
  simp only [heardChunk]
  cases eq : decode I.carrier t (.handle l.kind l.naturals l.types n) with
  | none => rfl
  | some x =>
    have same := decode_handle (carrier := I.carrier) t (by rw [eq]; rfl)
    rw [same] at data
    cases data

/-- The hearing of one message read at a type: the rest at the value read, a rejection where
nothing is read. -/
def listen {M : Type} (read : Reader I M) (t : GroundTy)
    (k : El I.carrier t → CoinHearing I M α) : CoinHearing I M α :=
  .hear fun m => match read t m with
    | some x => k x
    | none => .reject

/-- **A value of data heard**: from chunks it is reached exactly as from the messages at
names, through the chunk of each message, at the same table. -/
theorem plain (t : GroundTy) (data : t.isData = true) (table : Table I g)
    (left : El I.carrier t → CoinHearing I Bytes (α × Table I g))
    (right : El I.carrier t → CoinHearing I Names α)
    (path : Path Bytes (CoinTypeOf v) (CoinOf I)) (out : α × Table I g)
    (ih : ∀ x tail, (left x).advance tail = some (.done out) ↔
      Via (wireOf I profile g) (Hearing.positioned table (right x)) tail out) :
    (listen (chunkReader I profile) t left).advance path = some (.done out) ↔
      Via (wireOf I profile g)
        (Hearing.positioned table (listen (heardChunk I profile) t right)) path out := by
  rw [← via_id, listen, listen, Hearing.positioned, hear_via, hear_via]
  simp only [via_id]
  constructor
  · rintro ⟨b,tail,rfl,ok⟩
    refine ⟨.plain b,tail,rfl,?_⟩
    simp only [Heard.handles, List.append_nil, Heard.named, reads_bytes _ data]
    cases read : chunkReader I profile t b with
    | none => rw [read] at ok; exact (never _ _ ok).elim
    | some x => rw [read] at ok; exact (ih x tail).mp ok
  · rintro ⟨m,tail,rfl,ok⟩
    cases m with
    | oracle l c =>
      simp only [Heard.named, ignores_handle t data, Hearing.positioned] at ok
      exact (never_via _ _ _ ok).elim
    | plain b =>
      refine ⟨b,tail,rfl,?_⟩
      simp only [Heard.handles, List.append_nil, Heard.named, reads_bytes _ data] at ok
      cases read : chunkReader I profile t b with
      | none =>
        rw [read] at ok
        exact (never_via _ _ _ ok).elim
      | some x => rw [read] at ok; exact (ih x tail).mpr ok

end Demonstrandum.Opening.Checking

/-! ## Naming a newly heard commitment -/

namespace Demonstrandum.Opening.Checking

open Quod.Datum Demonstrandum OracleSpec OracleComp
open CheckedEffects

variable {v : Vocabulary} {I : Interpretation v} {α : Type} {g : Grounds} {profile : Nat}
  {test : Occurrence I g → Process I Bool}
  {fixed : (op : Operation I) → Option (El I.carrier op.reply)}

/-- A handle of a label decodes at the type of handles of the label. -/
theorem handle_at (l : OracleLabel) (name : Nat) {t : GroundTy}
    (same : t = .handle l.kind l.naturals l.types) :
    ∃ x, decode I.carrier t (.handle l.kind l.naturals l.types name) = some x := by
  subst t
  exact ⟨⟨name⟩, decode_encode I.carrier (.handle l.kind l.naturals l.types) ⟨name⟩⟩

/-- The `receive` of a kind, settled: the commitment heard at the label, and the rest at
the new handle with the commitment added to the table. -/
theorem receiving (op : Operation I) (k : El I.carrier op.reply → Process I α)
    (table : Table I g) {key : Key} (get : op.declaration.key = .ofKind key .receive)
    {x : El I.carrier op.reply}
    (reads : decode I.carrier op.reply (.handle key op.naturals op.types table.length) = some x) :
    settled g test fixed (perform op >>= k) table =
      (receiveAt I (g.com (op.label key)) >>= fun c =>
        settled g test fixed (k x) (table ++ [⟨op.label key,c⟩])) := by
  rw [step]
  simp only [checking, StateT.run_mk, get, reads, inScope, orEnd, pure_bind,
    simulateQ_bind, (receives fixed _).1, simulateQ_pure, bind_assoc]

/-- **A commitment heard**: from chunks it is reached exactly as from the messages at names,
where the formats read one to one and the commitment is read back from its bytes. -/
theorem matching (canonical : I.formats.canonical profile) (said : g.Said I profile)
    (t : GroundTy) (l : OracleLabel) (isHandle : t = .handle l.kind l.naturals l.types)
    (table : Table I g) (x : El I.carrier t)
    (reads : decode I.carrier t (.handle l.kind l.naturals l.types table.length) = some x)
    (left : ComOf I g l → Process I (α × Table I g))
    (right : El I.carrier t → CoinHearing I Names α)
    (path : Path Bytes (CoinTypeOf v) (CoinOf I)) (out : α × Table I g)
    (ih : ∀ c tail, (hearingOfBy I (chunkReader I profile) (left c)).advance tail =
      some (.done out) ↔ Via (wireOf I profile g)
        (Hearing.positioned (table ++ [⟨l,c⟩]) (right x)) tail out) :
    (hearingOfBy I (chunkReader I profile) (receiveAt I (g.com l) >>= left)).advance path =
      some (.done out) ↔ Via (wireOf I profile g)
        (Hearing.positioned table (listen (heardChunk I profile) t right)) path out := by
  have ok : heardChunk I profile t (.oracle l table.length) = some x := reads
  rw [receive_ends _ _ (said.com l), listen, Hearing.positioned, hear_via]
  constructor
  · rintro ⟨b,tail,c,rfl,h,rest⟩
    have eq := chunkReader_injective I profile canonical _ _ _ _ h (said.written l c)
    subst b
    refine ⟨.oracle l c,tail,rfl,?_⟩
    simp only [Heard.named, ok]
    exact (ih c tail).mp rest
  · rintro ⟨m,tail,rfl,got⟩
    by_cases hit : (m.named table.length).kind = some l
    · cases m with
      | plain => cases hit
      | oracle k c =>
        have eq : k = l := Option.some.inj hit
        subst k
        simp only [Heard.named, ok] at got
        exact ⟨_,tail,c,rfl,said.written l c,(ih c tail).mpr got⟩
    · have no : heardChunk I profile t (m.named table.length) = none := by
        rw [isHandle]
        exact heardChunk_handle I profile l _ hit
      simp only [no, Hearing.positioned] at got
      exact (never_via _ _ _ got).elim

end Demonstrandum.Opening.Checking

/-! ## Positioning an arbitrary hearing program -/

namespace Demonstrandum.Opening

open Quod.Datum Demonstrandum OracleSpec OracleComp
open Checking CheckedEffects

variable {v : Vocabulary} (I : Interpretation v)

namespace Checking

variable {I : Interpretation v} {α : Type} {g : Grounds}
  {test : Occurrence I g → Process I Bool}
  {fixed : (op : Operation I) → Option (El I.carrier op.reply)}

/-- An operation of the line, settled, is performed and the rest settled at the same table. -/
theorem forwarded (op : Operation I) (k : El I.carrier op.reply → Process I α)
    (table : Table I g) (key : op.declaration.key ∈ keys) :
    settled g test fixed (perform op >>= k) table =
      (perform op >>= fun x => settled g test fixed (k x) table) := by
  rw [step]
  have eq : (checking I g test (.inl op)).run table =
      (·,table) <$> perform op := by
    simp only [checking, StateT.run_mk]
    simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at key
    rcases key with h | h <;> rw [h] <;> rfl
  erw [eq, simulateQ_map, settles_line fixed op key, bind_map_left]

/-- The hearing of an operation that hears a value is listening at its reply type. -/
theorem asHear {M : Type} (read : Reader I M) (op : Operation I)
    (k : El I.carrier op.reply → CoinHearing I M α)
    (yes : Core.hearsValue op.declaration.key = true) :
    hearingAtBy I read op k = Checking.listen read op.reply k := by
  rw [hearingAtBy_hears _ _ _ yes, Checking.listen]
  congr 1
  funext m
  cases read op.reply m <;> rfl

end Checking

/-- **The checked hearer**: a hearer that performs the line's operations and the `receive`
of the kinds only, under the handler that checks, reaches a value and a table from chunks
exactly where the hearing at names, positioned at the table, reaches them on a path whose chunks
are the wire. -/
theorem checked_hearer (profile : Nat) (g : Grounds) (test : Occurrence I g → Process I Bool)
    (fixed) (canonical : I.formats.canonical profile) (said : g.Said I profile)
    (keys : List Key) {α : Type} (program : Process I α)
    (only : Effects.Only ([Core.coin.key, Core.receive.key] ++ keys.map (.ofKind · .receive))
      program)
    (table after : Handles OracleLabel (ComOf I g))
    (wire : Path (List UInt8) (CoinTypeOf v) (CoinOf I)) (out : α) :
    (checkedHearing I profile g test fixed program table).advance wire = some (.done (out, after)) ↔
      ∃ path, Path.mapHeard (wireOf I profile g) path = wire ∧
        (Hearing.positioned table (hearingOfBy I (heardChunk I profile) program)).advance path =
          some (.done (out, after)) := by
  unfold checkedHearing
  change (hearingOfBy I (chunkReader I profile)
      (settled g test fixed program table)).advance wire = _ ↔
    Via (wireOf I profile g) (Hearing.positioned table (hearingOfBy I (heardChunk I profile)
      program)) wire (out, after)
  induction program using OracleComp.inductionOn generalizing table wire with
  | pure x =>
    rw [finish, hearingOfBy_pure, hearingOfBy_pure, Hearing.positioned, returned, done_via]
  | query_bind q k ih =>
    cases q with
    | inr e =>
      rw [abort, ends, hearingOfBy_exit, hearingOfBy_exit, Hearing.positioned]
      exact iff_of_false (never _ _) (never_via _ _ _)
    | inl op =>
      have later := fun x => ih x (only.2 x)
      erw [hearingOfBy_query_bind]
      rcases List.mem_append.mp only.1 with line | label
      · erw [forwarded op k table line]
        unfold perform
        erw [hearingOfBy_query_bind]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at line
        rcases line with coin | receive
        · obtain ⟨isCoin,h⟩ := hearingAtBy_coin (chunkReader I profile) op
            (fun x => hearingOfBy I (chunkReader I profile)
              (settled g test fixed (k x) table)) coin
          obtain ⟨_,h'⟩ := hearingAtBy_coin (heardChunk I profile) op
            (fun x => hearingOfBy I (heardChunk I profile) (k x)) coin
          erw [h,h', Hearing.positioned]
          exact along_coin (C := CoinTypeOf v) (D := CoinOf I) (wireOf I profile g)
            ⟨op.reply,isCoin⟩ (out,after) (fun x => later x table) wire
        · have yes : Core.hearsValue op.declaration.key = true := by rw [receive]; rfl
          erw [asHear _ _ _ yes, asHear _ _ _ yes]
          exact plain op.reply (isData_reply_of_receive op receive) table
            (fun x => hearingOfBy I (chunkReader I profile) (settled g test fixed (k x) table))
            (fun x => hearingOfBy I (heardChunk I profile) (k x)) wire _ fun x => later x table
      · obtain ⟨key, _, atKey⟩ := List.mem_map.mp label
        have get : op.declaration.key = .ofKind key .receive := atKey.symm
        obtain ⟨x,read⟩ := handle_at (I := I) (op.label key) table.length (op.receive_shape get)
        have hears : Core.hearsValue op.declaration.key = true := by rw [get]; rfl
        erw [receiving op k table get read, asHear _ _ _ hears]
        exact matching canonical said _ (op.label key) (op.receive_shape get) table x read
          (fun c => settled g test fixed (k x) (table ++ [⟨op.label key,c⟩]))
          (fun x => hearingOfBy I (heardChunk I profile) (k x)) wire _
          fun _ => later x _

end Demonstrandum.Opening

end
