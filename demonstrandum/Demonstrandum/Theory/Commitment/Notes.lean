module

public import Demonstrandum.Theory.Commitment

/-!
# What the state of the hash notes

A commitment taken note of keeps the log at which it was first seen: taking note of more
commitments changes the log of none that was seen, and taking note of commitments that were
all seen changes nothing. Taking note of commitments removes no entry and adds at most one
for each of them, beside the log of the note; a commitment just taken note of has the log
of the note or the one it was seen with before (`Seen.lookup_note_of_mem`), so two notes at one
log give a commitment that both hold one log (`Seen.logOf_note_of_mem`), and a root that a note
takes has its log among the roots noted (`Hashed.Checking.seen_logOf_note_mem`). Among the first
`messages` values a commitment's payload is the one extracted from its log, so resolving heard
values puts each commitment beside that payload, and leaving the payloads out gives the values back.

The worlds of a game of commitments, with what the hash logged and noted forgotten, are the worlds
of the primitive (`CommitmentPackage.logged_run_forget`, `CommitmentPackage.committedWorld_forget`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

section Seen

variable {ι : Type} {hash : OracleSpec.{0, 0} ι} {Label : Type} {Com : Label → Type}
  [DecidableEq Label] [∀ label, DecidableEq (Com label)]

/-- A commitment that was seen keeps its log when more are taken note of. -/
theorem Seen.lookup_note_of_isSome (log : QueryLog hash) {entry : (label : Label) × Com label} :
    ∀ (seen : Seen hash Label Com) (more : Handles Label Com), (seen.lookup entry).isSome →
      (seen.note log more).lookup entry = seen.lookup entry
  | _, [], _ => rfl
  | seen, other :: rest, found => by
    simp only [Seen.note]
    split
    · exact Seen.lookup_note_of_isSome log seen rest found
    · rw [Seen.lookup_note_of_isSome log _ rest (by rw [List.lookup_append]; simp [found]),
        List.lookup_append]
      cases h : seen.lookup entry with
      | none => simp [h] at found
      | some _ => rfl

/-- A commitment that is taken note of is seen afterwards. -/
theorem Seen.isSome_lookup_note (log : QueryLog hash) {entry : (label : Label) × Com label} :
    ∀ (seen : Seen hash Label Com) (more : Handles Label Com),
      (seen.lookup entry).isSome ∨ entry ∈ more → ((seen.note log more).lookup entry).isSome
  | _, [], found => by simpa [Seen.note] using found
  | seen, other :: rest, found => by
    simp only [Seen.note]
    apply Seen.isSome_lookup_note log _ rest
    rcases found with found | found
    · split
      · exact Or.inl found
      · exact Or.inl (by rw [List.lookup_append]; simp [found])
    · rcases List.mem_cons.mp found with rfl | found
      · split
        · rename_i present
          exact Or.inl present
        · exact Or.inl (by rw [List.lookup_append]; simp)
      · exact Or.inr found

/-- A commitment among those taken note of has, afterwards, the log it was seen with, or the
log of the note where it was not seen. -/
theorem Seen.lookup_note_of_mem (log : QueryLog hash) {entry : (label : Label) × Com label} :
    ∀ (seen : Seen hash Label Com) (more : Handles Label Com), entry ∈ more →
      (seen.note log more).lookup entry = some ((seen.lookup entry).getD log)
  | _, [], member => absurd member List.not_mem_nil
  | seen, other :: rest, member => by
    simp only [Seen.note]
    by_cases same : entry = other
    · subst same
      rw [Seen.lookup_note_of_isSome log _ rest (by split <;> simp_all [List.lookup_append])]
      split
      · next found =>
        obtain ⟨value, lookup⟩ := Option.isSome_iff_exists.mp found
        simp [lookup]
      · next missing =>
        rw [Option.not_isSome_iff_eq_none] at missing
        simp [List.lookup_append, missing]
    · have inside : entry ∈ rest := by
        rcases List.mem_cons.mp member with equal | inside
        · exact absurd equal same
        · exact inside
      rw [Seen.lookup_note_of_mem log _ rest inside]
      split
      · rfl
      · rw [List.lookup_append]
        have apart : (entry == other) = false := beq_eq_false_iff_ne.mpr same
        cases found : seen.lookup entry <;> simp [List.lookup, apart]

/-- Two notes at one log of commitments that hold one commitment give it one log. -/
theorem Seen.logOf_note_of_mem (log : QueryLog hash) (seen : Seen hash Label Com)
    {first second : Handles Label Com} {entry : (label : Label) × Com label}
    (inFirst : entry ∈ first) (inSecond : entry ∈ second) :
    (seen.note log first).logOf entry = (seen.note log second).logOf entry := by
  simp only [Seen.logOf, Seen.lookup_note_of_mem log seen first inFirst,
    Seen.lookup_note_of_mem log seen second inSecond]

/-- Taking note of commitments that were all seen changes nothing. -/
theorem Seen.note_of_forall_isSome (log : QueryLog hash) :
    ∀ (seen : Seen hash Label Com) (more : Handles Label Com),
      (∀ entry ∈ more, (seen.lookup entry).isSome) → seen.note log more = seen
  | _, [], _ => rfl
  | seen, other :: rest, found => by
    simp only [Seen.note, found other List.mem_cons_self, ↓reduceIte]
    exact Seen.note_of_forall_isSome log seen rest fun entry member =>
      found entry (List.mem_cons_of_mem _ member)

/-- A commitment that was seen keeps its log when more are taken note of. -/
theorem Seen.logOf_note_of_isSome (log : QueryLog hash) {entry : (label : Label) × Com label}
    (seen : Seen hash Label Com) (more : Handles Label Com) (found : (seen.lookup entry).isSome) :
    (seen.note log more).logOf entry = seen.logOf entry := by
  simp only [Seen.logOf, Seen.lookup_note_of_isSome log seen more found]

/-- What is noted after taking note of more commitments was noted before, or is one of them
beside the log of the note. -/
theorem Seen.mem_note (log : QueryLog hash) :
    ∀ (seen : Seen hash Label Com) (more : Handles Label Com) {noted},
      noted ∈ seen.note log more → noted ∈ seen ∨ (noted.1 ∈ more ∧ noted.2 = log)
  | _, [], _, member => Or.inl member
  | seen, entry :: rest, noted, member => by
    simp only [Seen.note] at member
    rcases Seen.mem_note log _ rest member with member | ⟨within, same⟩
    · split at member
      · exact Or.inl member
      · rcases List.mem_append.mp member with member | member
        · exact Or.inl member
        · rcases List.mem_singleton.mp member with rfl
          exact Or.inr ⟨List.mem_cons_self, rfl⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ within, same⟩

/-- Taking note of commitments adds at most one entry for each of them. -/
theorem Seen.length_note_le (log : QueryLog hash) :
    ∀ (seen : Seen hash Label Com) (more : Handles Label Com),
      (seen.note log more).length ≤ seen.length + more.length
  | _, [] => by simp [Seen.note]
  | seen, entry :: rest => by
    simp only [Seen.note]
    refine (Seen.length_note_le log _ rest).trans ?_
    split
    · simp only [List.length_cons]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- Taking note of commitments removes none. -/
theorem Seen.length_le_note (log : QueryLog hash) :
    ∀ (seen : Seen hash Label Com) (more : Handles Label Com),
      seen.length ≤ (seen.note log more).length
  | _, [] => le_rfl
  | seen, entry :: rest => by
    simp only [Seen.note]
    refine le_trans ?_ (Seen.length_le_note log _ rest)
    split <;> simp

end Seen

section Attach

variable {ι : Type} {hash : OracleSpec.{0, 0} ι} {Plain Label : Type}
  {Position Reply Com Payload : Label → Type} {Opening : Type}
  [DecidableEq Label] [∀ label, DecidableEq (Com label)]
  (package : CommitmentPackage hash Plain Label Position Reply Com Payload Opening)

/-- A heard value with its commitment beside the payload extracted from the log at which the
commitment was seen. -/
def CommitmentPackage.attach (seen : Seen hash Label Com) :
    Heard Plain Label Com → Heard Plain Label (Salted Com Payload)
  | .plain value => .plain value
  | .oracle label commitment =>
    .oracle label (commitment, package.extract label commitment (seen.logOf ⟨label, commitment⟩))

/-- A commitment with its label beside the payload extracted from the log at which it was
seen. -/
def CommitmentPackage.attachHandle (seen : Seen hash Label Com) (entry : (label : Label) × Com
    label) :
    (label : Label) × Salted Com Payload label :=
  ⟨entry.1, (entry.2, package.extract entry.1 entry.2 (seen.logOf entry))⟩

omit [DecidableEq Label] [∀ label, DecidableEq (Com label)] in
/-- What is heard at salted payloads with the payload left out: the commitment alone. -/
def Heard.withoutPayload : Heard Plain Label (Salted Com Payload) → Heard Plain Label Com
  | .plain value => .plain value
  | .oracle label handle => .oracle label handle.1

/-- Heard values among the first `messages` have their commitments beside the payloads of their
logs. -/
theorem CommitmentPackage.resolve_eq_map (messages : Nat) (seen : Seen hash Label Com) :
    ∀ (index : Nat) (heard : List (Heard Plain Label Com)), index + heard.length ≤ messages →
      package.resolve messages seen index heard = heard.map (package.attach seen)
  | _, [], _ => rfl
  | index, .plain value :: rest, short => by
    simp only [CommitmentPackage.resolve, List.map_cons, CommitmentPackage.attach]
    rw [CommitmentPackage.resolve_eq_map messages seen (index + 1) rest (by simp at short; omega)]
  | index, .oracle label commitment :: rest, short => by
    have within : index < messages := by simp at short; omega
    simp only [CommitmentPackage.resolve, List.map_cons, CommitmentPackage.attach,
        CommitmentPackage.payloadAt, within,
      ↓reduceIte]
    rw [CommitmentPackage.resolve_eq_map messages seen (index + 1) rest (by simp at short; omega)]

/-- The handles of heard values with payloads are their handles with payloads. -/
theorem CommitmentPackage.handles_map_attach (seen : Seen hash Label Com) :
    ∀ heard : List (Heard Plain Label Com),
      Heard.handles (heard.map (package.attach seen)) =
        (Heard.handles heard).map (package.attachHandle seen)
  | [] => rfl
  | .plain _ :: rest => by
    simp only [List.map_cons, CommitmentPackage.attach, Heard.handles]
    exact CommitmentPackage.handles_map_attach seen rest
  | .oracle _ _ :: rest => by
    simp only [List.map_cons, CommitmentPackage.attach, Heard.handles,
        CommitmentPackage.attachHandle]
    rw [CommitmentPackage.handles_map_attach seen rest]

/-- A heard value with its payload has the name it has without. -/
theorem CommitmentPackage.named_attach (seen : Seen hash Label Com) (name : Nat) :
    (heard : Heard Plain Label Com) → (package.attach seen heard).named name = heard.named name
  | .plain _ => rfl
  | .oracle _ _ => rfl

/-- Leaving the payload out undoes putting it beside the commitment. -/
theorem CommitmentPackage.withoutPayload_attach (seen : Seen hash Label Com) :
    (heard : Heard Plain Label Com) → Heard.withoutPayload (package.attach seen heard) = heard
  | .plain _ => rfl
  | .oracle _ _ => rfl

/-- Leaving the payloads out undoes resolving heard values. -/
theorem CommitmentPackage.map_withoutPayload_resolve (messages : Nat) (seen : Seen hash Label Com) :
    ∀ (index : Nat) (heard : List (Heard Plain Label Com)),
      (package.resolve messages seen index heard).map Heard.withoutPayload = heard
  | _, [] => rfl
  | index, .plain _ :: rest => by
    simp only [CommitmentPackage.resolve, List.map_cons, Heard.withoutPayload]
    rw [CommitmentPackage.map_withoutPayload_resolve messages seen (index + 1) rest]
  | index, .oracle _ _ :: rest => by
    simp only [CommitmentPackage.resolve, List.map_cons, Heard.withoutPayload]
    rw [CommitmentPackage.map_withoutPayload_resolve messages seen (index + 1) rest]

/-- Resolving reads the logs only of the commitments among the first `messages` values. -/
theorem CommitmentPackage.resolve_congr (messages : Nat) (seen other : Seen hash Label Com) :
    ∀ (index : Nat) (heard : List (Heard Plain Label Com)),
      (∀ entry ∈ Heard.handles (heard.take (messages - index)),
        seen.logOf entry = other.logOf entry) →
      package.resolve messages seen index heard = package.resolve messages other index heard
  | _, [], _ => rfl
  | index, .plain value :: rest, same => by
    simp only [CommitmentPackage.resolve]
    rw [CommitmentPackage.resolve_congr messages seen other (index + 1) rest fun entry member =>
      same entry ?_]
    rcases Nat.lt_or_ge index messages with within | beyond
    · rw [show messages - index = (messages - (index + 1)) + 1 by omega, List.take_succ_cons]
      exact member
    · rw [show messages - (index + 1) = 0 by omega] at member
      simp [Heard.handles] at member
  | index, .oracle label commitment :: rest, same => by
    simp only [CommitmentPackage.resolve, CommitmentPackage.payloadAt]
    rcases Nat.lt_or_ge index messages with within | beyond
    · have split : messages - index = (messages - (index + 1)) + 1 := by omega
      rw [split, List.take_succ_cons] at same
      simp only [within, ↓reduceIte, same ⟨label, commitment⟩ List.mem_cons_self]
      rw [CommitmentPackage.resolve_congr messages seen other (index + 1) rest fun entry member =>
        same entry (List.mem_cons_of_mem _ member)]
    · have outside : ¬ index < messages := by omega
      simp only [outside, ↓reduceIte]
      rw [CommitmentPackage.resolve_congr messages seen other (index + 1) rest fun entry member =>
          by
        rw [show messages - (index + 1) = 0 by omega] at member
        simp [Heard.handles] at member]

end Attach

namespace Hashed

namespace Checking

variable {Query Digest Label : Type} [DecidableEq Digest] [DecidableEq Label]

/-- A handle noted has its log among the roots noted. -/
theorem seen_logOf_note_mem (log : QueryLog (Query →ₒ Digest))
    (seen : Seen (Query →ₒ Digest) Label fun _ => Digest)
    (handles : Handles Label fun _ => Digest) {handle : (_ : Label) × Digest}
    (member : handle ∈ handles) :
    (handle, (seen.note log handles).logOf handle) ∈ seen.note log handles := by
  have found := Seen.lookup_note_of_mem log seen handles member
  rw [Seen.logOf, found, Option.getD_some]
  obtain ⟨earlier, later, split, _⟩ := List.lookup_eq_some_iff.mp found
  rw [split]
  exact List.mem_append_right _ List.mem_cons_self

end Checking

end Hashed

/-! ## The worlds of a game of commitments with their trace forgotten -/

section Logged

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Label : Type} {Com : Label → Type}

/-- The logged world of a primitive, with what it logged and noted forgotten, is the world. -/
theorem CommitmentPackage.logged_run_forget (world : QueryImpl prim (StateT τ ProbComp))
    {α : Type} (computation : OracleComp prim α)
    (trace : CommitmentPackage.Trace τ prim Label Com) :
    Prod.map id (fun trace : CommitmentPackage.Trace τ prim Label Com => trace.1) <$>
        (simulateQ (CommitmentPackage.logged world) computation).run trace =
      (simulateQ world computation).run trace.1 :=
  map_run_simulateQ_eq_of_query_map_eq _ _ _ (fun asked trace => by
    obtain ⟨state, log, seen⟩ := trace
    simp [CommitmentPackage.logged]) computation trace

end Logged

section Committed

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι} {Plain Label : Type} {Com : Label → Type}
  {Claim : Type} [DecidableEq Label] [DecidableEq Plain] [DecidableEq Claim]
  [∀ label, DecidableEq (Com label)]

/-- A step of the world of the committed game that takes notes, with what the hash logged and noted
forgotten, is the step of the world of the committed game beside the primitive. -/
theorem CommitmentPackage.committedWorld_forget {Seed : Type} [SampleableType Seed]
    (world : QueryImpl prim (StateT τ ProbComp)) (messages : Nat)
    (asked : ((ℕ ⊕ ι) ⊕ (Claim × List (Heard Plain Label Com))))
    (state : CommitmentPackage.Trace τ prim Label Com ×
      (Cells Claim (Heard Plain Label Com) Seed).QueryCache) :
    Prod.map id (fun state : CommitmentPackage.Trace τ prim Label Com ×
        (Cells Claim (Heard Plain Label Com) Seed).QueryCache => (state.1.1, state.2)) <$>
        (tableWorld (drawsAnd (CommitmentPackage.logged world)) (CommitmentPackage.notes messages)
          asked).run state =
      (tableWorld (drawsAnd world) (fun _ state => state) asked).run (state.1.1, state.2) := by
  obtain ⟨⟨state, log, seen⟩, table⟩ := state
  rcases asked with (asked | asked) | key
  · simp [tableWorld, drawsAnd]
  · simp [tableWorld, drawsAnd, CommitmentPackage.logged]
  · simp [tableWorld, CommitmentPackage.notes]

end Committed

end

end Demonstrandum
