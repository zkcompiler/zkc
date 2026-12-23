module

public import QuodLibraryTests.Transport.Opening.Reading

/-! Acceptance at the stage does not depend on when the two checks run. `probability` is the
probability that a computation gives true, and `result` the acceptance of a process run at the
services of the table; a rejection does not accept and the claim does (`no`, `yes`), and a process
and then a continuation is the run of the first, false at an end and the continuation at a value
(`sequence`). Probabilities agree after a computation where they agree at each of its values
(`same_after`, `independent`, `fails`, `follow`), so two tests checked in turn with early rejection
accept with the probability of running both and then the verdict at their conjunction
(`short_circuit`), and reading both occurrences before either test (`checkLater`, `deferred`)
accepts with the probability of `two` (`bad_tail`, `extra`, `later`). The replay of a hearing at the
cell of a tagged claim, followed by a continuation, is `resume`: it ends where no chunk is left
(`finish_with`), is false at no chunk to hear (`listen_empty`), hears a chunk as `listen` does
(`listen_more`) and draws once from the cell (`draw_once`); the replay of two occurrences ending in
the decision (`last`, `readReplies`) is the acceptance of `deferred` (`final_two`). -/

@[expose] public section

/-! ## The state after rejection does not affect the acceptance event -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

/-- The probability that `p` gives true. -/
noncomputable def probability (p : ProbComp Bool) := Pr{let x ← p}[x = true]

/-- Continuations with the same probability at every value give the same probability after `p`. -/
theorem same_after {A : Type} (p : ProbComp A) (f g : A → ProbComp Bool)
    (equal : ∀ x, probability (f x) = probability (g x)) :
    probability (p >>= f) = probability (p >>= g) := by
  simpa only [probability, prEvent_norm, map_bind] using
    prEvent_bind_congr_of_forall p f g (fun _ y => y = true) (fun _ y => y = true) equal

/-- Where every continuation has the probability of `q`, so has `p` followed by them. -/
theorem independent {A : Type} (p : ProbComp A) (f : A → ProbComp Bool) (q : ProbComp Bool)
    (equal : ∀ x, probability (f x) = probability q) :
    probability (p >>= f) = probability q := by
  rw [same_after p f (fun _ => q) equal]
  unfold probability
  rw [map_bind]
  exact OracleComp.prEvent_bind_const _ _

variable (hs : List (HashService J))

/-- The state of the world of the table of services at the hash services `hs`. -/
abbrev State := (table hs).model.world.State

/-- Whether the process `p`, run at the services of the table at `hs` from the state `s`,
accepts. -/
noncomputable def result (p : Process J V) (s : State hs) : ProbComp Bool :=
  (accepts <$> Execution.run (table hs).model.services p).run' s

/-- A rejection does not accept. -/
theorem no (s : State hs) : result hs (exit .reject) s = pure false := by
  rfl

/-- A process that gives the claim accepts. -/
theorem yes (s : State hs) : result hs (pure stated) s = pure true := by
  rfl

/-- The acceptance of `p` and then `k` is the run of `p`, then false where it ends and the
acceptance of `k` at its value, from the state that it leaves, where it gives one. -/
theorem sequence {A : Type} (p : Process J A) (k : A → Process J V) (s : State hs) :
    result hs (p >>= k) s =
      ((Execution.run (table hs).model.services p).run s >>= fun r =>
        match r.1 with
        | .error _ => pure false
        | .ok a => result hs (k a) r.2) := by
  unfold result
  erw [Execution.run_bind, StateT.run'_eq, StateT.run_map, StateT.run_bind, map_bind, map_bind]
  refine bind_congr (m := ProbComp) fun r => ?_
  rcases r with ⟨which | _, state⟩
  · cases which <;> rfl
  · simp only [StateT.run'_eq, StateT.run_map]

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## First failure and second failure give the same event -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

variable (hs : List (HashService J))

/-- Where every continuation of `p` accepts with the probability of false at every state, so does
`p` followed by them. -/
theorem fails {A : Type} (p : Process J A) (k : A → Process J V) (s : State hs)
    (never : ∀ a s', probability (result hs (k a) s') = probability (pure false)) :
    probability (result hs (p >>= k) s) = probability (pure false) := by
  rw [sequence]
  refine independent _ _ _ ?_
  rintro ⟨_ | a, t⟩
  · rfl
  · exact never a t

/-- Continuations that accept with the same probability at every value and state accept with the
same probability after `p`. -/
theorem follow {A : Type} (p : Process J A) (k l : A → Process J V) (s : State hs)
    (same : ∀ a s', probability (result hs (k a) s') = probability (result hs (l a) s')) :
    probability (result hs (p >>= k) s) = probability (result hs (p >>= l) s) := by
  rw [sequence, sequence]
  refine same_after _ _ _ ?_
  rintro ⟨_ | a, t⟩
  · rfl
  · exact same a t

/-- **Early rejection keeps the probability of acceptance**: two tests checked in turn, rejecting at
the first that fails, accept with the probability of running both and then the verdict at their
conjunction. -/
theorem short_circuit (first second : Process J Bool) (s : State hs) :
    probability (result hs (do
      if ← first then
        if ← second then pure stated else exit .reject
      else exit .reject) s) =
    probability (result hs (do
      let a ← first
      let b ← second
      verdict (a && b)) s) := by
  refine follow hs first _ _ s ?_
  rintro (_ | _) t
  · change probability (result hs (exit .reject) t) = _
    rw [no]
    symm
    refine fails hs second _ _ ?_
    intro b u
    exact congrArg probability (no hs u)
  · refine follow hs second _ _ t ?_
    rintro (_ | _) u <;> rfl

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## The two replies can be read before either check -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

variable {g : Grounds} (test : Occurrence J g → Process J Bool)
    (c : Root g) (p : Fin 3) (hs : List (HashService J)) (s : State hs)

/-- The tests at the commitment `c` and the position `p` of the occurrences `a` and then `b`, and
then the verdict at their conjunction. -/
def checkLater (a b : Said g) : Process J V := do
  let first ← test (item c p a)
  let second ← test (item c p b)
  verdict (first && second)

/-- The reading of two occurrences at `c` and `p`, each from its chunk, before either test:
`checkLater` at the two where no chunk is left after them, and a rejection otherwise. -/
def deferred : Chunks → Process J V :=
  readNext (g.occurrence (v := jointAt 3) served) fun a _ rest =>
    readNext (g.occurrence (v := jointAt 3) served) (fun b _ last =>
      if last = [] then checkLater test c p a b else exit .reject) rest

/-- A test followed by a rejection at either result accepts with the probability of a rejection. -/
theorem bad_tail (first : Process J Bool) :
    probability (result hs (do
      if ← first then exit .reject else exit .reject) s) =
      probability (result hs (exit .reject) s) := by
  rw [no]
  exact fails hs first _ _ fun b t => by cases b <;> exact congrArg probability (no hs t)

/-- Where a chunk is left after the two occurrences, the two tests checked in turn accept with the
probability of a rejection. -/
theorem extra (first second : Process J Bool) (last : Chunks) (left : last ≠ []) :
    probability (result hs (do
      if ← first then
        if ← second then
          if last = [] then pure stated else exit .reject
        else exit .reject
      else exit .reject) s) = probability (result hs (exit .reject) s) := by
  simp only [left, ↓reduceIte]
  rw [no]
  refine fails hs first _ _ ?_
  rintro (_|_) t
  · exact congrArg probability (no hs t)
  · exact (bad_tail hs t second).trans (congrArg probability (no hs t))

/-- **The two occurrences can be read before either test**: at all chunks and every state, `two` at
`c` and `p` accepts with the probability of `deferred` at `c` and `p`. -/
theorem later (rest : Chunks) :
    probability (result hs (two test c p rest) s) =
      probability (result hs (deferred test c p rest) s) := by
  cases rest with
  | nil => rfl
  | cons first more =>
    simp only [two, deferred, readNext]
    cases chunkReader J 0 (g.occurrence (v := jointAt 3) served) first with
    | none => rfl
    | some a =>
      cases more with
      | nil => exact bad_tail hs s (test (item c p a))
      | cons second last =>
        dsimp only
        cases chunkReader J 0 (g.occurrence (v := jointAt 3) served) second with
        | none => exact bad_tail hs s (test (item c p a))
        | some b =>
          by_cases empty : last = []
          · simp only [empty, ↓reduceIte, checkLater]
            exact short_circuit hs _ _ s
          · simpa only [empty, ↓reduceIte] using
              extra hs s (test (item c p a)) (test (item c p b)) last empty

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## Replaying chunks with the state left by the last cell -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

variable {A : Type} (x : Tagged) (k : A → LC → ProbComp Bool)

/-- The replay of the hearing `h` at the cell of the tagged claim `x`, from the chunks heard
`before` over the chunks `rest` and from the cache of the line's hash `lc`, then `k` at its end and
the cache that it leaves; false where the replay gives none. -/
noncomputable def resume (h : H A) (before rest : Chunks) (lc : LC) : ProbComp Bool :=
  (replay drawing.draw (cellAt x) h before rest).run lc >>= fun r =>
    match r.1 with
    | none => pure false
    | some (_, a) => k a r.2

variable (before rest : Chunks) (lc : LC)

/-- The replay of a hearing that has ended at `a` is `k` at `a` where no chunk is left, and false
where one is. -/
theorem finish_with (a : A) :
    resume x k (.done a) before rest lc = if rest = [] then k a lc else pure false := by
  cases rest <;> simp [resume, replay_done_nil, replay_done_cons]

/-- The replay of `listen` at no chunk is false. -/
theorem listen_empty (t : GroundTy) (next : El J.carrier t → H A) :
    resume x k (listen t next) before [] lc = pure false := by
  simp [resume, listen, replay, settle]

/-- The replay of `listen` at the type `t`, at a chunk and then `rest`, is false where the chunk
reads as none at the profile 0, and otherwise the replay of the continuation at the value with the
chunk heard. -/
theorem listen_more (t : GroundTy) (next : El J.carrier t → H A) (msg : List UInt8) :
    resume x k (listen t next) before (msg :: rest) lc =
      match chunkReader J 0 t msg with
      | none => pure false
      | some a => resume x k (next a) (before ++ [msg]) rest lc := by
  unfold resume listen
  rw [replay]
  simp only [settle, pure_bind]
  cases chunkReader J 0 t msg with
  | none => simp [replay_reject]
  | some a =>
    simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
    refine bind_congr (m := ProbComp) fun r => ?_
    rcases r with ⟨_ | ⟨path,r⟩, lc⟩ <;> rfl

/-- The replay of the coin `draw` and then `listen` asks the cell of `x` at the chunks heard from
the cache `lc`; it is false where the draw at the seed gives none, and otherwise the replay of
`listen` at the position from the cache that the cell leaves. -/
theorem draw_once (t : GroundTy) (next : Fin 3 → El J.carrier t → H A) :
    resume x k (.coin draw fun p => listen t (next p)) before rest lc =
      ((cellAt x before).run lc >>= fun a =>
        match drawing.draw 0 draw a.1 with
        | none => pure false
        | some p => resume x k (listen t (next p)) before rest a.2) := by
  cases rest with
  | nil =>
    unfold resume
    rw [replay]
    simp only [settle, StateT.run_bind, bind_map_left, bind_assoc]
    refine bind_congr (m := ProbComp) fun a => ?_
    simp only [listen, Hearing.blockFrom]
    cases drawing.draw 0 draw a.1 <;> simp [replay, settle]
  | cons msg rest =>
    unfold resume
    rw [replay]
    simp only [settle, StateT.run_bind, bind_map_left, bind_assoc]
    refine bind_congr (m := ProbComp) fun a => ?_
    simp only [listen, Hearing.blockFrom]
    cases drawing.draw 0 draw a.1 with
    | none => simp
    | some p =>
      simp only [replay, settle, pure_bind, StateT.run_bind, StateT.run_pure, bind_assoc]
      refine bind_congr (m := ProbComp) fun r => ?_
      rcases r with ⟨_ | ⟨path,r⟩, lc⟩ <;> rfl

end QuodLibraryTests.Commitment.Premises.Finite.Stage

/-! ## Replaying the last two messages runs the deferred checks -/

namespace QuodLibraryTests.Commitment.Premises.Finite.Stage

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibrary QuodLibrary.Commitment
open QuodLibraryTests.VectorStage (jointAt hearerAt decisionAt speakerAt vectorUse)
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Transport.Opening.Refused (served only_served)

variable {g : Grounds} (hs : List (HashService J)) (u : Use)
    (test : Occurrence J g → Process J Bool)
    (tag : u.kind.key = Tag) (share : CheckShare J g test u stated)
    (x : Tagged) (cache : (table hs).prim.QueryCache)

/-- The acceptance of the decision at the use `u`, the record `r` and the tagged claim `x`, at the
state of the table at the cache of the line's hash `lc` and the cache `cache`. -/
noncomputable def last (r : Record g) (lc : LC) :=
  result hs (ends u r x) ((table hs).state lc cache)

/-- The hearing of two occurrences at the label served, ending with the record of `c`, `p` and the
two. -/
def readReplies (c : Root g) (p : Fin 3) : H (Record g) :=
  listen (g.occurrence (v := jointAt 3) served) fun a =>
    listen (g.occurrence (v := jointAt 3) served) fun b =>
      .done ⟨c,p,a,b⟩

include tag share in
/-- **The replay of the two replies is the deferred reading**: where the use is at the stage's kind
and its check at the claim is the test, the replay of `readReplies` at `c` and `p`, ending in
`last`, is the acceptance of `deferred` at `c`, `p` and the chunks to come, at the state of the
table at the cache of the line's hash `lc` and `cache`. -/
theorem final_two (c : Root g) (p : Fin 3) (before rest : Chunks) (lc : LC) :
    resume x (last hs u x cache) (readReplies c p) before rest lc =
      result hs (deferred test c p rest) ((table hs).state lc cache) := by
  unfold readReplies deferred
  cases rest with
  | nil => rw [listen_empty]; exact (no hs _).symm
  | cons a more =>
    rw [listen_more, readNext]
    cases chunkReader J 0 (g.occurrence (v := jointAt 3) served) a with
    | none => exact (no hs _).symm
    | some first =>
      dsimp only
      cases more with
      | nil => rw [listen_empty]; exact (no hs _).symm
      | cons b tail =>
        rw [listen_more, readNext]
        cases chunkReader J 0 (g.occurrence (v := jointAt 3) served) b with
        | none => exact (no hs _).symm
        | some second =>
          dsimp only
          rw [finish_with]
          by_cases done : tail = []
          · simp only [done, ↓reduceIte, last, both_checked u _ x test tag share, checkLater]
          · simp only [done, ↓reduceIte, no]

end QuodLibraryTests.Commitment.Premises.Finite.Stage

end
