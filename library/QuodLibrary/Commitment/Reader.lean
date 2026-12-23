module

public import QuodLibrary.Commitment.Interfaces
public import Demonstrandum.Bridge.Opening.CheckedHearer
public import Demonstrandum.Theory.Opening.Reading

/-!
# The reader of a place reads the compiled hearing by position

**The hearing through the reader of a place reads the compiled hearing by position, and it ends
along a path exactly where the compiled hearing ends along a path of messages whose chunks are that
path** (`stage_reads`). This holds where the types of the deployment are said at the profile, the
formats at the profile accept nothing but what they write, and what the interaction at names hears
at each place is the kind that a function of the values heard before it gives.

Where the formats accept nothing but what they write, the reader of a place (`stageReader`) is one
to one at each place (`read_unique`), and so reads by position (`positional`). A hearing is replayed
by a reader from a place (`Stage.Replays`) where every message it hears is rejected or is read back
from its chunk; a hearing with its values mapped is replayed where it is (`Stage.Replays.map`).
Through a reader that is one to one at each place, a replayed hearing ends along exactly the chunks
of its own paths (`Stage.wire`).

One message, at a place of its kind, is read back from its chunk and adds itself, named, to the
named values of the place (`Stage.advance`). A hearing at names whose kinds are fixed by place,
positioned at the handles heard and followed by a rest that is replayed after the hearing at names
ends, is replayed (`Stage.follow`), and so is the driven decision after the hearing at names ends
(`Stage.drive`).

SKELETON: real.
-/

@[expose] public section

/-! ## The reader of a place is one to one and reads by position -/

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {v : Vocabulary} (I : Interpretation v) (profile : Nat) (g : Grounds)
  (canonical : I.formats.canonical profile)

include canonical in
/-- Where the formats at the profile accept nothing but what they write, the reader of a place is
one to one: two chunks that it reads at one place as one message are one chunk. -/
theorem read_unique (kinds : List (Heard (List UInt8) OracleLabel (Name OracleLabel)) →
      Option (Option OracleLabel))
    (before : List (List UInt8)) (a b : List UInt8)
    (m : Heard (List UInt8) OracleLabel (ComOf I g))
    (x : stageReader I profile g kinds before a = some m)
    (y : stageReader I profile g kinds before b = some m) : a = b := by
  unfold stageReader at x y
  cases h : kinds (namedPlace kinds before) with
  | none => simp [h] at x y; exact Heard.plain.inj (x.trans y.symm)
  | some label =>
    cases label with
    | none => simp [h] at x y; exact Heard.plain.inj (x.trans y.symm)
    | some l =>
      simp only [h, Option.map_eq_some_iff] at x y
      obtain ⟨c, ha, rfl⟩ := x
      obtain ⟨d, hb, eq⟩ := y
      have same : d = c := eq_of_heq (Heard.oracle.inj eq).2
      subst d
      exact chunkReader_injective I profile canonical _ _ _ _ ha hb

include canonical in
/-- **The reader of a place reads by position**: where the formats at the profile accept nothing but
what they write, at every claim, the hearing through the reader of a place, at the kinds of the
claim, reads the claim's hearing by position, one to one. -/
def positional {Claim T : Type}
    (kinds : Claim → List (Heard (List UInt8) OracleLabel (Name OracleLabel)) →
      Option (Option OracleLabel))
    (heard : Claim → Hearing (Heard (List UInt8) OracleLabel (ComOf I g))
      (CoinTypeOf v) (CoinOf I) T) :
    PositionalReading (fun c => Hearing.through (stageReader I profile g (kinds c)) [] (heard c))
      heard :=
  .ofReader heard (fun c => stageReader I profile g (kinds c))
    fun c => read_unique I profile g canonical (kinds c)

end QuodLibrary.Commitment

/-! ## A replayed hearing ends along the chunks of its own paths -/

namespace QuodLibrary.Commitment.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open Checking

variable {M B C : Type} {D : C → Type} {α β : Type} {read : List B → B → Option M} {f : M → B}
  {place : List B}

/-- A hearing replayed by a reader from a place, through a map of messages to chunks: at a node that
hears, each message is rejected, or is read back from its chunk by the reader at the place and then
the rest is replayed from the place with that chunk. A coin keeps the place, and an end or a
rejection is replayed. -/
def Replays (read : List B → B → Option M) (f : M → B) :
    List B → Hearing M C D α → Prop
  | _, .reject | _, .done _ => True
  | place, .coin _ k => ∀ x, Replays read f place (k x)
  | place, .hear k => ∀ m, k m = .reject ∨
    (read place (f m) = some m ∧ Replays read f (place ++ [f m]) (k m))

/-- A hearing replayed from a place is replayed with its values mapped. -/
theorem Replays.map (h : Hearing M C D α) (p : Replays read f place h) (g : α → β) :
    Replays read f place (h.map g) := by
  induction h generalizing place with
  | done | reject => trivial
  | coin t k ih => exact fun x => ih x (p x)
  | hear k ih =>
    intro m
    rcases p m with bad|⟨ok,later⟩
    · exact .inl (by simp [bad,Hearing.map])
    · exact .inr ⟨ok,ih _ later⟩

/-- **A replayed hearing ends through a reader along the chunks of its own paths**: where the reader
is one to one at each place and the hearing is replayed from a place, the hearing through the reader
from the place ends at a value along a path exactly where the hearing ends at the value along a path
of messages whose chunks are that path (`Via`). -/
theorem wire [DecidableEq C]
    (unique : ∀ place a b m, read place a = some m → read place b = some m → a = b)
    (h : Hearing M C D α) (p : Replays read f place h) (path : Path B C D) (x : α) :
    (Hearing.through read place h).advance path = some (.done x) ↔ Via f h path x := by
  induction h generalizing place path with
  | reject =>
    rw [Hearing.through,← via_id]
    simp [never_via]
  | done a =>
    rw [Hearing.through,← via_id,done_via,done_via]
  | coin t k ih =>
    rw [Hearing.through]
    exact along_coin f t x (fun y tail => ih y (p y) tail) path
  | hear k ih =>
    rw [Hearing.through,← via_id,hear_via,hear_via]
    simp only [via_id]
    constructor
    · rintro ⟨b,tail,rfl,yes⟩
      cases found : read place b with
      | none =>
        rw [found] at yes
        exact (never_via (fun a : B => a) _ _ ((via_id _ _ _).mpr yes)).elim
      | some m =>
        rw [found] at yes
        rcases p m with bad|⟨ok,later⟩
        · simp only [Option.elim_some,bad,Hearing.through] at yes
          exact (never_via (fun a : B => a) _ _ ((via_id _ _ _).mpr yes)).elim
        · obtain rfl := unique _ _ _ _ found ok
          exact ⟨m,tail,rfl,(ih m later tail).mp yes⟩
    · rintro ⟨m,tail,rfl,valid⟩
      rcases p m with bad|⟨ok,later⟩
      · rw [bad] at valid
        exact (never_via _ _ _ valid).elim
      · refine ⟨f m,tail,rfl,?_⟩
        rw [ok]
        exact (ih m later tail).mpr valid


end QuodLibrary.Commitment.Stage

/-! ## A positioned hearing at names is replayed by the reader of a place -/

namespace QuodLibrary.Commitment.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {v : Vocabulary} {I : Interpretation v} {g : Grounds} {profile : Nat} {α β : Type}
  {atPlace : List NamedChunk → Option (Option OracleLabel)}

/-- A message of the compiled interaction: a plain chunk, or a commitment of a label. -/
abbrev Message (I : Interpretation v) (g : Grounds) := Heard (List UInt8) OracleLabel (ComOf I g)

/-- Where the types of the deployment are said at the profile (`said`), at a place where the hearing
at names hears the kind of a message, and the handles heard there are as many as the table holds,
the reader of the place reads the message's chunk as the message; the place with that chunk is heard
as the named values of the place and the message, named by the length of the table; and the handles
heard there are as many as those of the table and of the message. -/
theorem advance (said : g.Said I profile) (s : List (List UInt8)) (m : Message I g)
    (table : Handles OracleLabel (ComOf I g))
    (count : (Heard.handles (namedPlace atPlace s)).length = table.length)
    (same : atPlace (namedPlace atPlace s) = some (Heard.kind (m.named table.length))) :
    stageReader I profile g atPlace s (wireOf I profile g m) = some m ∧
    namedPlace atPlace (s ++ [wireOf I profile g m]) =
      namedPlace atPlace s ++ [m.named table.length] ∧
    (Heard.handles (namedPlace atPlace (s ++ [wireOf I profile g m]))).length =
      (table ++ Heard.handles [m]).length := by
  rw [namedPlace_snoc]
  cases m with
  | plain b =>
    simp only [Heard.named,Heard.kind] at same
    simp [stageReader,same,wireOf,namedStep,Heard.named,Heard.handles_append,Heard.handles,count]
  | oracle l c =>
    simp only [Heard.named,Heard.kind] at same
    simp [stageReader,same,wireOf,namedStep,Heard.named,Heard.handles_append,Heard.handles,count,
      said.written]

/-- **A positioned hearing at names, followed by a rest, is replayed by the reader of a place**:
where the types of the deployment are said at the profile (`said`), what the hearing at names hears
at each place is the kind that `atPlace` gives (`kinds`), the handles heard at the place are as many
as the table holds (`count`), and the rest is replayed from every place where `atPlace` gives no
kind (`rest`), the hearing positioned at the table and bound to the rest is replayed from the place.
-/
theorem follow (said : g.Said I profile)
    (h : Hearing NamedChunk (CoinTypeOf v) (CoinOf I) α)
    (later : α × Handles OracleLabel (ComOf I g) →
      Hearing (Message I g) (CoinTypeOf v) (CoinOf I) β)
    (rest : ∀ x s, atPlace (namedPlace atPlace s) = none →
      Replays (stageReader I profile g atPlace) (wireOf I profile g) s (later x))
    (s : List (List UInt8)) (table : Handles OracleLabel (ComOf I g))
    (count : (Heard.handles (namedPlace atPlace s)).length = table.length)
    (kinds : Hearing.KindsByPlace Heard.kind atPlace (namedPlace atPlace s) h) :
    Replays (stageReader I profile g atPlace) (wireOf I profile g) s
      ((h.positioned table).bind later) := by
  induction h generalizing s table with
  | done view => exact rest (view,table) s kinds
  | reject => trivial
  | coin t k ih => exact fun x => ih x s table count (kinds x)
  | hear k ih =>
    rw [Hearing.positioned,Hearing.bind,Replays]
    intro m
    rw [Hearing.KindsByPlace] at kinds
    obtain ⟨a,here,go⟩ := kinds
    obtain ⟨bad,next⟩ := go (m.named table.length)
    by_cases eq : Heard.kind (m.named table.length) = a
    · subst a
      obtain ⟨read,place,size⟩ := advance said s m table count here
      exact .inr ⟨read,ih _ _ _ size (by rw [place]; exact next)⟩
    · exact .inl (by rw [bad eq]; rfl)


end QuodLibrary.Commitment.Stage

/-! ## The driven decision is replayed after the hearing at names ends -/

namespace QuodLibrary.Commitment.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment

variable {v : Vocabulary} {I : Interpretation v} {g : Grounds} {profile : Nat} {α β : Type}
  {atPlace : List NamedChunk → Option (Option OracleLabel)}

/-- At a place where the hearing at names has ended, the driven decision is replayed by the reader
of the place: each query hears a plain chunk, read as itself. -/
theorem drive (format : Opening.Format (List UInt8) (AnswerOf I) (EvidenceOf I g))
    (p : OracleComp (Queries OracleLabel (ComOf I g) (QueryPosition I) (AnswerOf I)) (Option α))
    (s : List (List UInt8)) (stop : atPlace (namedPlace atPlace s) = none) :
    Replays (stageReader I profile g atPlace) (wireOf I profile g) s
      (Opening.driveDecision (Coin := CoinOf I) format p) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => cases x <;> trivial
  | query_bind q k ih =>
    obtain ⟨l,root,pos⟩ := q
    rw [Opening.driveDecision_step,Replays]
    rintro (b | ⟨l,h⟩)
    · have stop' : atPlace (namedPlace atPlace (s ++ [b])) = none := by
        rw [namedPlace_ended _ _ stop]; exact stop
      cases found : format.read l b with
      | none => exact .inl (by simp [found])
      | some pair =>
        refine .inr ⟨by simp [wireOf,stageReader,stop],?_⟩
        simp only [found,wireOf]
        exact Replays.map _ (ih pair.1 _ stop') _
    · exact .inl rfl


end QuodLibrary.Commitment.Stage

/-! ## The compiled hearing through the reader of a place -/

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment


variable {v : Vocabulary} (I : Interpretation v)

/-- **The hearing through the reader of a place reads the compiled hearing by position, and ends
along exactly the chunks of the compiled hearing's paths.** Where the types of the deployment are
said at the profile (`said`), the formats at the profile accept nothing but what they write
(`canonical`), and what the interaction at names hears at each place is the kind that `kindAt` gives
(`kinds`): the hearing through the reader of a place reads the compiled hearing by position, and at
every claim it ends at a transcript along a path exactly where the compiled hearing ends at the
transcript along a path of messages whose chunks are that path. -/
theorem stage_reads {ι : Type} {prim : OracleSpec.{0, 0} ι} {Payload : OracleLabel → Type}
    (profile : Nat) (g : Grounds) (exact) (said : g.Said I profile)
    (canonical : I.formats.canonical profile)
    (P : Opening.Rules prim (ComOf I g) Payload (QueryPosition I) (AnswerOf I) (EvidenceOf I g))
    (hearer decision : Resolved) (naturals : List Nat) (claim : GroundTy)
    (kindAt : El I.carrier claim → List (Heard (List UInt8) OracleLabel (Name OracleLabel)) →
      Option (Option OracleLabel))
    (kinds : (namesOf I profile hearer decision naturals claim).KindsByPlace kindAt) :
    let compiled := P.compile (occurrenceFormat I profile g exact)
      (namesOf I profile hearer decision naturals claim)
    let wire := fun stated =>
      Hearing.through (stageReader I profile g (kindAt stated)) [] (compiled.hearing stated)
    Nonempty (PositionalReading wire compiled.hearing) ∧
      ∀ stated (path : Path (List UInt8) (CoinTypeOf v) (CoinOf I)) transcript,
        (wire stated).advance path = some (.done transcript) ↔
          ∃ heard, Path.mapHeard (wireOf I profile g) heard = path ∧
            (compiled.hearing stated).advance heard = some (.done transcript) := by
  let names := namesOf I profile hearer decision naturals claim
  let format := occurrenceFormat I profile g exact
  let compiled := P.compile format names
  refine ⟨⟨positional I profile g canonical kindAt compiled.hearing⟩,?_⟩
  intro stated path transcript
  refine Stage.wire (f := wireOf I profile g) (read_unique I profile g canonical (kindAt stated))
    (compiled.hearing stated) ?_ path transcript
  refine Stage.follow said (names.hearing stated) (Opening.openingHearing format names stated)
    ?_ [] [] rfl (kinds stated)
  intro x s ended
  exact Stage.Replays.map _ (Stage.drive format ((names.over (ComOf I g)).decision stated x).run
    s ended) (x,·)

end QuodLibrary.Commitment

end
