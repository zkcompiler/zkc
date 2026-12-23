module

public import QuodLibraryTests.Transport.Opening.Finite
public import DemonstrandumTests.Support.KernelRfl

/-! The hearing of the stage at chunks, at both uses. `both` hears a commitment at the label served,
draws a position and hears two occurrences, and ends with them as a `Record`; a function mapped
over it is applied at its end (`map_listen`, `mapped`). The hearing of the code `receive` at either
use is `both` mapped to values (`received`, `receive_tree`, `receive_clear`). The decision of
`tagged` asks the query at the commitment and the position twice (`twice`, `runs_twice`), so the
opening hearing hears two occurrences (`lastTwo`, `finish_eq`), and at any rules the compiled
hearing is `scheduled` (`compiled`). Heard through the reader of a place, `scheduled` is `both`
mapped to transcripts (`scheduled_reads`), and so is the hearing of chunks at the tree and at the
payload in the clear (`wire_tree`, `wire_clear`). -/

@[expose] public section

/-! ## The common hearing of two occurrences on a framed line -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

/-- A value of the stage's interpretation. -/
abbrev V := Val J.carrier
/-- A hearing of chunks with the coins of the stage, ending with a value of `A`. -/
abbrev H (A : Type) := Hearing (List UInt8) (CoinTypeOf (jointAt 3)) (CoinOf J) A
/-- An occurrence at the label served, at grounds `g`. -/
abbrev Said (g : Grounds) := El J.carrier (g.occurrence (v := jointAt 3) served)
/-- A commitment at the label served, at grounds `g`. -/
abbrev Root (g : Grounds) := ComOf J g served
/-- A transcript of the compiled interaction at grounds `g`, whose view and output are values. -/
abbrev T (g : Grounds) := Transcript (ComOf J g) (QueryPosition J) (AnswerOf J)
  (EvidenceOf J g) V V

/-- What `both` hears: a commitment, a position and two occurrences. -/
structure Record (g : Grounds) where
  /-- The commitment heard. -/
  c : Root g
  /-- The position drawn. -/
  p : Fin 3
  /-- The first occurrence heard. -/
  a : Said g
  /-- The second occurrence heard. -/
  b : Said g

/-- The hearing that hears a chunk and goes on with `thenRead` at the value of the type `t` that the
chunk reads as at the profile 0, and rejects where it reads as none. -/
def listen {A : Type} (t : GroundTy) (thenRead : El J.carrier t → H A) : H A :=
  .hear fun chunk => match chunkReader J 0 t chunk with
    | some x => thenRead x
    | none => .reject

/-- The hearing of a commitment at the label served, the coin `draw` and two occurrences at the
label served, ending with them as a record. -/
def both (g : Grounds) : H (Record g) :=
  listen (g.com served) fun c => .coin draw fun p =>
    listen (g.occurrence (v := jointAt 3) served) fun a =>
    listen (g.occurrence (v := jointAt 3) served) fun b =>
    .done ⟨c, p, a, b⟩

/-- An occurrence at the label served, in the universal form. -/
def encodeSaid {g : Grounds} (a : Said g) : V :=
  encode J.carrier (g.occurrence (v := jointAt 3) served) a

/-- A record as one value: the tuple of its commitment, its position as a natural and its two
occurrences. -/
def values {g : Grounds} (r : Record g) : V :=
  .tuple [encode J.carrier (g.com served) r.c, .nat r.p.val, encodeSaid r.a, encodeSaid r.b]

/-- The occurrence at the label served of the commitment `c`, the position `p`, and the answer and
the evidence of `a`. -/
def item {g : Grounds} (c : Root g) (p : Fin 3) (a : Said g) : Occurrence J g :=
  ⟨served, c, address p, a.1, a.2.1⟩

/-- The transcript of a record: the view of the handle 0 and the position, with the commitment as
the one handle at the label served, and the output `stated` with the occurrences of the two. -/
def record {g : Grounds} (r : Record g) : T g :=
  ((.tuple [.handle Tag [] [] 0, .nat r.p.val], [⟨served, r.c⟩]),
    stated, [item r.c r.p r.a, item r.c r.p r.b])

/-- A function mapped over `listen` is mapped over each of its continuations. -/
theorem map_listen {A B : Type} (f : A → B) (t : GroundTy) (k : El J.carrier t → H A) :
    (listen t k).map f = listen t (fun a => (k a).map f) := by
  apply congrArg Hearing.hear
  funext chunk
  cases e : chunkReader J 0 t chunk <;> simp [e, Hearing.map]

/-- A function mapped over `both` is applied to the record at its end. -/
theorem mapped {g : Grounds} {A : Type} (f : Record g → A) :
    (both g).map f =
      listen (g.com served) fun c => .coin draw fun p =>
        listen (g.occurrence (v := jointAt 3) served) fun a =>
        listen (g.occurrence (v := jointAt 3) served) fun b =>
        .done (f ⟨c,p,a,b⟩) := by
  simp only [both, map_listen, Hearing.map]

/-- The hearing of chunks of the code `receive` at a use, at the claim of a tagged claim, read by
the chunk reader at the profile 0. -/
def received (u : Use) (x : Tagged) :=
  hearingOfBy J (chunkReader J 0) (meaning J (receive u) [] [encode J.carrier claim x.2])

/-- At the use `tree` and every tagged claim, `received` is `both` at the tree's grounds mapped by
`values`. -/
theorem receive_tree (x : Tagged) : received tree x = (both Tree.g).map values := by
  rw [mapped]
  kernel_rfl

/-- At the use `clear` and every tagged claim, `received` is `both` at the grounds of the payload in
the clear mapped by `values`. -/
theorem receive_clear (x : Tagged) : received clear x = (both Clear.g).map values := by
  rw [mapped]
  kernel_rfl

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## The compiled stage reads exactly the common hearing -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

/-- A heard value at grounds `g`: a plain chunk, or a commitment at a label. -/
abbrev Msg (g : Grounds) := Heard (List UInt8) OracleLabel (ComOf J g)
/-- A hearing of heard values at grounds `g` with the coins of the stage, ending with a
transcript. -/
abbrev HS (g : Grounds) := Hearing (Msg g) (CoinTypeOf (jointAt 3)) (CoinOf J) (T g)

/-- The hearing that hears a plain chunk and goes on with `k` at the occurrence at the label served
that the chunk reads as at the profile 0; it rejects an oracle message and a chunk that reads as
none. -/
def getSaid (g : Grounds) (k : Said g → HS g) : HS g :=
  .hear fun m => match m with
  | .oracle .. => .reject
  | .plain chunk =>
    match chunkReader J 0 (g.occurrence (v := jointAt 3) served) chunk with
    | none => .reject
    | some a => k a

/-- The hearing of two occurrences, ending with the transcript of the record of `c`, `p` and the
two. -/
def lastTwo (g : Grounds) (c : Root g) (p : Fin 3) : HS g :=
  getSaid g fun a => getSaid g fun b => .done (record ⟨c,p,a,b⟩)

variable {g : Grounds}
  (exact : ∀ label (value : El J.carrier (g.occurrence (v := jointAt 3) label)),
    chunkReader J 0 _ (writeValue J.formats 0 _ value) = some value)


/-- The queries at labels, commitments at grounds `g`, and the positions and answers of the
stage. -/
abbrev Q (g : Grounds) := Queries OracleLabel (ComOf J g) (QueryPosition J) (AnswerOf J)

/-- The query at the label served, the commitment `c` and the position `p`. -/
def query (c : Root g) (p : Fin 3) : OracleComp (Q g) (AnswerOf J served) :=
  liftM ((Q g).query ⟨served, c, address p⟩)

/-- The computation that asks `query` at `c` and `p` twice and gives `stated`. -/
def twice (c : Root g) (p : Fin 3) : OracleComp (Q g) (Option V) := do
  let _ ← query c p
  let _ ← query c p
  pure (some stated)

/-- At every tagged claim, the decision of `tagged` over commitments at `g`, at the view of the
handle 0 and the position `p` with the commitment `c` as the one handle at the label served, is
`twice c p`. -/
theorem runs_twice (x : Tagged) (c : Root g) (p : Fin 3) :
    ((tagged.over (ComOf J g)).decision x
      (.tuple [.handle Tag [] [] 0, .nat p.val], [⟨served,c⟩])).run =
        twice c p := by
  fin_cases p <;> kernel_rfl

include exact in
/-- Where every occurrence is read from the chunk of its bytes, the opening hearing of `tagged` at
the format of an occurrence, at every tagged claim, the view of the handle 0 and the position `p`
and the commitment `c` as the one handle at the label served, is `lastTwo g c p`. -/
theorem finish_eq (x : Tagged) (c : Root g) (p : Fin 3) :
    Opening.openingHearing (occurrenceFormat J 0 g exact) tagged x
      (.tuple [.handle Tag [] [] 0, .nat p.val], [⟨served,c⟩]) =
        lastTwo g c p := by
  unfold Opening.openingHearing
  rw [runs_twice]
  simp only [twice, query, driveDecision_step, Hearing.map, lastTwo, getSaid]
  congr 1
  funext m
  rcases m with (chunk | ⟨l,com⟩)
  · simp only [occurrenceFormat]
    cases e : chunkReader J 0 (g.occurrence (v := jointAt 3) served) chunk with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Hearing.map]
      congr 1
      funext m
      rcases m with (other | ⟨l,com⟩)
      · simp only
        cases e' : chunkReader J 0 (g.occurrence (v := jointAt 3) served) other <;> rfl
      · rfl
  · rfl

end QuodLibraryTests.Commitment.Premises.Finite

/-! ## Both positional readers agree on every chunk sequence -/

namespace QuodLibraryTests.Commitment.Premises.Finite

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)
open scoped Classical

variable {g : Grounds}
  (exact : ∀ label (value : El J.carrier (g.occurrence (v := jointAt 3) label)),
    chunkReader J 0 _ (writeValue J.formats 0 _ value) = some value)

/-- The hearing of a commitment as an oracle message at the label served, then the coin `draw`,
then `lastTwo`; it rejects a plain chunk and an oracle message at any other label. -/
def scheduled (g : Grounds) : HS g :=
  .hear fun m => match m with
  | .plain _ => .reject
  | .oracle l c =>
    if e : l = served then .coin draw (fun p => lastTwo g (show ComOf J g served from e ▸ c) p)
    else .reject

/-- **The compiled hearing is `scheduled`**: where every occurrence is read from the chunk of its
bytes, at any rules at the types of `g`, the hearing of the compiled interaction of `tagged` at the
format of an occurrence is `scheduled g` at every tagged claim. -/
theorem compiled {ι : Type} {prim : OracleSpec.{0,0} ι}
    (P : Rules prim (ComOf J g) (SentOf J g) (QueryPosition J) (AnswerOf J) (EvidenceOf J g))
    (x : Tagged) :
    (P.compile (occurrenceFormat J 0 g exact) tagged).hearing x = scheduled g := by
  change (((names.hearing x.2).positioned ([] : Handles OracleLabel (ComOf J g))).bind
    (Opening.openingHearing (occurrenceFormat J 0 g exact) tagged x)) = _
  rw [hearing]
  apply congrArg Hearing.hear
  funext m
  cases m with
  | plain chunk => kernel_rfl
  | oracle l c =>
    by_cases eq : l = served
    · subst l
      change Hearing.coin draw _ = _
      simp only [↓reduceDIte]
      apply congrArg (Hearing.coin draw)
      funext p
      exact finish_eq exact x c p
    · have no : acceptedHandle (.oracle l 0) = none :=
        heardChunk_handle J 0 served (.oracle l 0) (by
          intro h
          exact eq (Option.some.inj h))
      simp [Hearing.positioned, afterHandle, Heard.named, eq, no, Hearing.bind]

/-- At every tagged claim, `scheduled g` heard through the reader of a place at the kinds `atTag`,
from no chunk, is `both g` mapped by `record`. -/
theorem scheduled_reads (x : Tagged) :
    Hearing.through (stageReader J 0 g (atTag x)) [] (scheduled g) = (both g).map record := by
  rw [mapped]
  simp only [scheduled, Hearing.through, listen]
  congr 1
  funext chunk
  simp only [stageReader, namedPlace, List.foldl_nil, atTag, kindAt]
  cases e : chunkReader J 0 (g.com served) chunk with
  | none => rfl
  | some c =>
    simp only [Option.map_some, Option.elim_some, ↓reduceDIte, Hearing.through, lastTwo,
      getSaid, List.nil_append]
    congr 1
    funext p
    congr 1
    funext a
    rw [show stageReader J 0 g (kindAt x.2) [chunk] a = some (.plain a) from rfl]
    simp only [Option.elim_some]
    cases h : chunkReader J 0 (g.occurrence (v := jointAt 3) served) a with
    | none => rfl
    | some qa =>
      simp only [Hearing.through, List.cons_append, List.nil_append]
      congr 1
      funext b
      rw [show stageReader J 0 g (kindAt x.2) [chunk,a] b = some (.plain b) from rfl]
      simp only [Option.elim_some]
      cases k : chunkReader J 0 (g.occurrence (v := jointAt 3) served) b <;> rfl

/-- At the tree, the hearing of chunks at every tagged claim is `both` mapped by `record`. -/
theorem wire_tree (x : Tagged) : Tree.taggedWire x = (both Tree.g).map record := by
  unfold Tree.taggedWire Tree.body
  rw [compiled]
  exact scheduled_reads x

/-- At the payload in the clear, the hearing of chunks at every tagged claim is `both` mapped by
`record`. -/
theorem wire_clear (x : Tagged) : Clear.taggedWire x = (both Clear.g).map record := by
  unfold Clear.taggedWire Clear.body
  rw [compiled]
  exact scheduled_reads x

end QuodLibraryTests.Commitment.Premises.Finite

end
