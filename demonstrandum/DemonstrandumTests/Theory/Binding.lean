module

public import Demonstrandum.Theory.Commitment.Route
public import Demonstrandum.Theory.Commitment.Referee
public import DemonstrandumTests.Theory.Commitment
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

/-!
The package of `DemonstrandumTests.Theory.Commitment` (a commitment is the hash of the
items, opened by the items) binds under a hash that is drawn as it is asked: the game of the
package has a bound in the player's budget.

A player wins where it opens a commitment to items other than the ones extracted from what
had been asked when the commitment was declared. Then a draw of the hash, the player's or
the one of the check, gave an answer that an earlier draw had given, or that was a
commitment already declared or given.

The proof follows what the state of the hash keeps while no draw of the player has hit: every
cached answer is in the log, two entries of the log with one answer have the same items, the
log of a commitment noted is part of the log, and a commitment noted that some entry of the
log answers is answered in its own log. A new draw of the hash breaks this with at most the
number of answers logged and commitments noted over the size of the range, and a potential,
what has been asked times what has been asked and noted over the size of the range, pays
that; every other step keeps it. Where it holds at the end, the check wins only where its
own draw of the opening is new and is the given commitment: an opening asked before is
answered by the commitment only where its items are the ones extracted.
-/

namespace DemonstrandumTests.Theory.Binding

open Demonstrandum Quod.Datum OracleSpec OracleComp
open DemonstrandumTests.Theory.Commitment

@[expose] public section

/-- The class of the queries of the hash. -/
def hashed : Key := key% "hash"

/-- Every query of the hash is counted. -/
def classes : List (Key × (List Nat → Bool)) := [(hashed, fun _ => true)]

/-- The loss of the package. A draw of the hash by the player gives a new answer that is an
earlier answer or a commitment already declared with at most their number over the size of
the range, and the one draw of the check gives the commitment given with one over it. -/
noncomputable def loss (budget : Budget) : ENNReal :=
  ((budget hashed * (budget hashed + budget CommitmentPackage.declared) + 1 : Nat) : ENNReal) / 256

/-- The state of the hash in the game of the package. -/
abbrev State : Type := CommitmentPackage.Trace toyHash.QueryCache toyHash Nat Byte

/-- What the state of the hash keeps while no draw of the hash has given an answer of an
earlier draw or a commitment noted. -/
structure Kept (state : State) : Prop where
  /-- Every answer of the cache is in the log. -/
  logged : ∀ items reply, state.1 items = some reply → ⟨items, reply⟩ ∈ state.2.1
  /-- Two entries of the log with one answer have the same items. -/
  apart : ∀ first ∈ state.2.1, ∀ second ∈ state.2.1, first.2 = second.2 → first.1 = second.1
  /-- The log of a commitment noted is part of the log. -/
  within : ∀ noted ∈ state.2.2, ∀ entry ∈ noted.2, entry ∈ state.2.1
  /-- A commitment noted that an entry of the log answers is answered in its own log. -/
  before : ∀ noted ∈ state.2.2, ∀ entry ∈ state.2.1, entry.2 = noted.1.2 →
    ∃ earlier ∈ noted.2, earlier.2 = noted.1.2

/-- Nothing asked and nothing noted is kept. -/
theorem kept_empty : Kept ((∅ : toyHash.QueryCache), [], []) where
  logged := by simp
  apart := by simp
  within := by simp
  before := by simp

/-- A query of the hash at items asked before is answered from the cache and logged again,
and what was kept stays kept. -/
theorem kept_cached {cache : toyHash.QueryCache} {log : QueryLog toyHash}
    {seen : Seen toyHash Nat Byte} (kept : Kept (cache, log, seen)) {items : List Nat}
    {reply : Fin 256} (cached : cache items = some reply) :
    Kept (cache, log ++ [⟨items, reply⟩], seen) := by
  have present := kept.logged items reply cached
  refine ⟨fun other answer found => List.mem_append_left _ (kept.logged other answer found),
    fun first member second other same => ?_, fun noted member entry inside =>
      List.mem_append_left _ (kept.within noted member entry inside),
    fun noted member entry inside same => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at member other
    rcases member with member | rfl <;> rcases other with other | rfl
    · exact kept.apart first member second other same
    · exact kept.apart first member _ present same
    · exact kept.apart _ present second other same
    · rfl
  · simp only [List.mem_append, List.mem_singleton] at inside
    rcases inside with inside | rfl
    · exact kept.before noted member entry inside same
    · exact kept.before noted member _ present same

/-- A new answer of the hash that is no answer of the log and no commitment noted, cached and
logged, keeps what was kept. -/
theorem kept_fresh {cache : toyHash.QueryCache} {log : QueryLog toyHash}
    {seen : Seen toyHash Nat Byte} (kept : Kept (cache, log, seen)) (items : List Nat)
    {reply : Fin 256} (unanswered : reply ∉ log.map fun entry => (entry.2 : Fin 256))
    (undeclared : reply ∉ seen.map fun noted => (noted.1.2 : Fin 256)) :
    Kept (cache.cacheQuery items reply, log ++ [⟨items, reply⟩], seen) := by
  refine ⟨fun other answer found => ?_, fun first member second other same => ?_,
    fun noted member entry inside =>
      List.mem_append_left _ (kept.within noted member entry inside),
    fun noted member entry inside same => ?_⟩
  · by_cases here : other = items
    · subst here
      rw [QueryCache.cacheQuery_self] at found
      cases found
      exact List.mem_append_right _ List.mem_cons_self
    · rw [QueryCache.cacheQuery_of_ne _ _ here] at found
      exact List.mem_append_left _ (kept.logged other answer found)
  · simp only [List.mem_append, List.mem_singleton] at member other
    rcases member with member | rfl <;> rcases other with other | rfl
    · exact kept.apart first member second other same
    · exact absurd (List.mem_map.mpr ⟨first, member, same⟩) unanswered
    · exact absurd (List.mem_map.mpr ⟨second, other, same.symm⟩) unanswered
    · rfl
  · simp only [List.mem_append, List.mem_singleton] at inside
    rcases inside with inside | rfl
    · exact kept.before noted member entry inside same
    · exact absurd (List.mem_map.mpr ⟨noted, member, same.symm⟩) undeclared

/-- Taking note of a commitment at the log keeps what was kept: a commitment just noted has
the whole log. -/
theorem kept_note {cache : toyHash.QueryCache} {log : QueryLog toyHash}
    {seen : Seen toyHash Nat Byte} (kept : Kept (cache, log, seen))
    (entry : (label : Nat) × Byte label) :
    Kept (cache, log, seen.note log [entry]) := by
  refine ⟨kept.logged, kept.apart, fun noted member inside found => ?_,
    fun noted member inside found same => ?_⟩
  · rcases Seen.mem_note log seen [entry] member with member | ⟨_, same⟩
    · exact kept.within noted member inside found
    · rw [same] at found
      exact found
  · rcases Seen.mem_note log seen [entry] member with member | ⟨_, logged⟩
    · exact kept.before noted member inside found same
    · exact ⟨inside, logged ▸ found, same⟩

/-- The payload of a commitment from a log in which it is an answer, where every entry of the
log with that answer has the same items, is those items. -/
theorem extract_eq {label : Nat} {commitment : Fin 256} {log : QueryLog toyHash}
    {items : List Nat} (answered : ∃ entry ∈ log, entry.2 = commitment)
    (alone : ∀ entry ∈ log, entry.2 = commitment → entry.1 = items) :
    package.extract label commitment log = items := by
  show (match log.find? fun entry => decide (entry.2 = commitment) with
    | some entry => entry.1 | none => []) = items
  split
  · next entry found =>
    exact alone entry (List.mem_of_find?_eq_some found) (by simpa using List.find?_some found)
  · next found =>
    obtain ⟨entry, member, same⟩ := answered
    have := List.find?_eq_none.mp found entry member
    simp [same] at this

/-- At a state that is kept, the payload of a commitment that is the answer of the
hash at some items, taken from the log at which the commitment was noted (or at the state's
log, where it is noted at its giving), is those items. -/
theorem extract_opened {state : State} (kept : Kept state) {label : Nat} {commitment : Fin 256}
    {items : List Nat} (present : ⟨items, commitment⟩ ∈ state.2.1) :
    package.extract label commitment
      ((state.2.2.note state.2.1 [⟨label, commitment⟩]).logOf ⟨label, commitment⟩) = items := by
  rcases Seen.logOf_note_singleton state.2.1 state.2.2 ⟨label, commitment⟩ with same | member
  · rw [same]
    exact extract_eq ⟨_, present, rfl⟩ fun entry inside agrees =>
      kept.apart entry inside _ present agrees
  · obtain ⟨earlier, inside, agrees⟩ := kept.before _ member _ present rfl
    exact extract_eq ⟨earlier, inside, agrees⟩ fun entry found same =>
      kept.apart entry (kept.within _ member entry found) _ present same

/-- The verdict at one commitment and an opening: the hash of the opening is the commitment,
and the opening reads otherwise than the payload extracted for the commitment at some
position. -/
theorem verdict_single (label : Nat) (commitment : Fin 256) (opening : List Nat) (state : State) :
    package.extractionVerdict 2 read drawn ([⟨label, commitment⟩], some opening) state =
      (fun answered => decide (answered.1 = commitment ∧ ∃ position : Fin label,
          opening.getD position 0 ≠ read label (package.extract label commitment
            ((state.2.2.note state.2.1 [⟨label, commitment⟩]).logOf ⟨label, commitment⟩))
              position)) <$>
        (CommitmentPackage.logged (Label := Nat) (Com := Byte) drawn opening).run state := by
  simp only [CommitmentPackage.extractionVerdict, package, Option.bind_some, Option.elim_some]
  simp [simulateQ_bind, OptionT.run_bind, OptionT.run_lift]
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  intro answered
  by_cases same : answered.1 = commitment
  · simp [same, Commitment.read]
  · simp [same]

/-- The verdict at a state that is kept says yes with at most the probability that the
check's draw of the hash is the given commitment: an opening asked before is answered by the
commitment only where its items are the ones extracted. -/
theorem verdict_le (offered : Handles Nat Byte × Option (List Nat)) (state : State)
    (kept : Kept state) :
    Pr{let won ← package.extractionVerdict 2 read drawn offered state}[won = true] ≤ 1 / 256 := by
  obtain ⟨handles, _ | opening⟩ := offered
  · simp [CommitmentPackage.extractionVerdict]
  rcases handles with _ | ⟨⟨label, commitment⟩, _ | ⟨other, rest⟩⟩
  · simp [CommitmentPackage.extractionVerdict, package]
  · rw [verdict_single]
    obtain ⟨cache, log, seen⟩ := state
    rw [drawn]
    rcases found : cache opening with _ | reply
    · rw [CommitmentPackage.logged_randomOracle_of_none found, prEvent_map, prEvent_map]
      refine (prEvent_mono _ _ (fun reply => reply = commitment)
        fun reply won => (decide_eq_true_eq.mp won).1).trans ?_
      rw [SampleableType.prEvent_uniformSample_eq_singleton, one_div]
      simp
    · rw [CommitmentPackage.logged_randomOracle_of_some found]
      have present := kept.logged opening reply found
      have lost : ¬ (reply = commitment ∧ ∃ position : Fin label,
          opening.getD position 0 ≠ read label (package.extract label commitment
            ((seen.note log [⟨label, commitment⟩]).logOf ⟨label, commitment⟩)) position) := by
        rintro ⟨rfl, position, differs⟩
        exact differs (by rw [extract_opened kept present]; rfl)
      rw [map_pure, decide_eq_false lost]
      exact prEvent_pure_false_le _
  · simp [CommitmentPackage.extractionVerdict, package]

/-- The potential of a state of the hash: what has been asked, times what has been asked and
noted, over the size of the range. A fresh draw of the hash pays the number of answers and
commitments that it could hit. -/
noncomputable def potential (state : State) : ENNReal :=
  ((state.2.1.length * (state.2.1.length + state.2.2.length) : Nat) : ENNReal) / 256

/-- A new draw of the hash breaks what the state keeps with at most the number of answers
logged and commitments noted over the size of the range, and the potential pays it; every
other step keeps it. -/
theorem charged : IsPotentialStep (CommitmentPackage.extractionWorld (Label := Nat) (Com := Byte)
    drawn)
    (fun state => ¬ Kept state) potential where
  mono := by
    intro asked state after member
    obtain ⟨asked, noted⟩ := CommitmentPackage.extractionWorld_lengths drawn asked state after
        member
    unfold potential
    gcongr
  step := by
    rintro (asked | items | entry) ⟨cache, log, seen⟩ broken
    · have kept : Kept (cache, log, seen) := not_not.mp broken
      obtain ⟨sample, run⟩ := CommitmentPackage.extractionWorld_draw drawn asked (cache, log, seen)
      exact Or.inr ⟨sample, fun _ => (cache, log, seen), 0, run, by simp [kept], fun _ => by simp⟩
    · have kept : Kept (cache, log, seen) := not_not.mp broken
      rw [CommitmentPackage.extractionWorld_hash, drawn]
      rcases found : cache items with _ | reply
      · refine Or.inr ⟨_,
          fun reply => (cache.cacheQuery items reply, log ++ [⟨items, reply⟩], seen),
          ((log.length + seen.length : Nat) : ENNReal) / 256,
          CommitmentPackage.logged_randomOracle_of_none found log seen, ?_, fun reply => ?_⟩
        · refine (prEvent_mono _ _ (fun reply =>
            reply ∈ log.map (fun entry => (entry.2 : Fin 256)) ++
              seen.map (fun noted => (noted.1.2 : Fin 256))) fun reply broken => ?_).trans ?_
          · by_contra outside
            simp only [List.mem_append, not_or] at outside
            exact broken (kept_fresh kept items outside.1 outside.2)
          · refine (SampleableType.prEvent_uniformSample_mem_le _).trans ?_
            simp
        · simp only [potential, List.length_append, List.length_singleton]
          rw [ENNReal.div_add_div_same, ← Nat.cast_add]
          refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
          nlinarith
      · exact Or.inl ⟨reply, (cache, log ++ [⟨items, reply⟩], seen),
          CommitmentPackage.logged_randomOracle_of_some found log seen,
              not_not.mpr (kept_cached kept found)⟩
    · have kept : Kept (cache, log, seen) := not_not.mp broken
      exact Or.inl ⟨(), _, CommitmentPackage.extractionWorld_declare drawn entry (cache, log, seen),
        not_not.mpr (kept_note kept entry)⟩

/-- **The package binds** under a hash that is drawn as it is asked: no player of the game of
the package that asks the hash and declares commitments within a budget wins with more than
the loss at the budget. -/
theorem binds : (package.extraction 2 read drawn ∅ classes).bounded loss := by
  intro budget player held
  have hashes := held () _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have declares := held () _ List.mem_cons_self
  rw [CommitmentPackage.extraction_advantage package 2 read drawn ∅ classes player]
  have finite : loss budget ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by norm_num)
  have room : ∀ after ∈ support ((simulateQ (CommitmentPackage.extractionWorld drawn) (player
      ())).run
      ((∅ : toyHash.QueryCache), [], [])), potential after.2 + 1 / 256 ≤ loss budget := by
    intro after member
    have asked := CommitmentPackage.length_log_le drawn (fun _ => rfl) hashes _ after member
    have noted := CommitmentPackage.length_seen_le drawn (fun _ => rfl) declares _ after member
    simp only [List.length_nil, zero_add] at asked noted
    have arith : after.2.2.1.length * (after.2.2.1.length + after.2.2.2.length) + 1 ≤
        budget hashed * (budget hashed + budget CommitmentPackage.declared) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul asked (Nat.add_le_add asked noted)) 1
    rw [potential, loss, ENNReal.div_add_div_same, ← Nat.cast_add_one]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr arith) _
  have bound := prEvent_bind_and_le_of_potential charged
    (fun played => (fun won => (won, played.2)) <$>
      package.extractionVerdict 2 read drawn played.1 played.2)
    (fun outcome => outcome.1 = true) (fun outcome => potential outcome.2 + 1 / 256) (loss budget)
    finite (fun played outcome member => ?_) (fun played broken => ?_) (player ())
    ((∅ : toyHash.QueryCache), [], []) (not_not.mpr kept_empty)
  · refine le_trans ?_ (bound.trans ?_)
    · rw [← map_bind]
      refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun after member => ?_
      rw [prEvent_map]
      exact (prEvent_congr _ _ _ fun won => (and_iff_left (room after member)).symm).le
    · simp [potential]
  · rw [support_map] at member
    obtain ⟨_, _, rfl⟩ := member
    exact le_self_add
  · have kept := not_not.mp broken
    rw [prEvent_map]
    by_cases fits : potential played.2 + 1 / 256 ≤ loss budget
    · refine (prEvent_mono _ _ (fun won => won = true) fun won won' => won'.1).trans
        ((verdict_le _ _ kept).trans ?_)
      exact ENNReal.le_sub_of_add_le_left
        (ne_top_of_le_ne_top finite (le_self_add.trans fits)) fits
    · refine le_trans (prEvent_mono _ _ (fun _ => False) fun won won' => fits won'.2) ?_
      simp

end

end DemonstrandumTests.Theory.Binding
