module

public import Demonstrandum.Theory.Provider.Compile
public import Demonstrandum.Theory.Provider.Opens
public import Demonstrandum.Theory.Commitment.Referee
public import Demonstrandum.Theory.Line.Route
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

/-!
# A commitment to vectors over a hash, and its provider

A commitment to vectors over a hash of one range (`Query →ₒ Digest`) has two sides. Its
verifier's side (`Hashed.Checking`) gives the leaves, the position of the vector that a position
of a label reads and the reply of a leaf there, the check of one opened plain value against a
digest, the leaf that a plain value opens at a position, the reading of a payload, and the
payload extracted from the log of the hash. Its prover's side (`Hashed.Prover`) gives what the
prover keeps of a payload, the commitment and what it says in the opening phase. The provider
is built from the two (`Hashed.Checking.provider`): the opening phase hears, for each
commitment, as many plain values as the bound of its label and draws no coin; the check
verifies each against its digest and gives the table that answers the positions opened.

Soundness reads the verifier's side alone. What a commitment supplies for it
(`Hashed.Checking.Sound`): the digests that a query takes (`children`), a weight above their
number, the queries of one check (`cost`), what an accepted opening leaves in the log (`Logged`,
monotone), that a run of the check adds at most its queries and, accepting, leaves the opening
in the log, and that an opening left in a log whose answers are apart answers as the payload
extracted at any part of the log that is closed under children and holds the entries of the
root. The bound of the provider's game is proved once from these, in
`Demonstrandum.Theory.Provider.HashedBound`.

This module also states the parts of a log (`Hashed.Apart`, `Hashed.Closed`, `Hashed.Rooted`),
the state of the hash in the provider's game (`Hashed.State`) and runs under the hash that logs
its queries (`Hashed.Runs`, `Hashed.Grows`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- A search that finds one value at an item of a list, and at every other item that value or
nothing, finds that value. -/
theorem findSome?_of_agree {Item Value : Type} (pick : Item → Option Value) (value : Value)
    (item : Item) : (items : List Item) → item ∈ items → pick item = some value →
      (∀ other ∈ items, pick other = none ∨ pick other = some value) →
      items.findSome? pick = some value
  | [], member, _, _ => absurd member List.not_mem_nil
  | first :: rest, member, found, agree => by
    rcases agree first List.mem_cons_self with nothing | same
    · rw [List.findSome?_cons_of_isNone (by simp [nothing])]
      have later : item ∈ rest := by
        rcases List.mem_cons.mp member with here | there
        · subst here
          rw [found] at nothing
          cases nothing
        · exact there
      exact findSome?_of_agree pick value item rest later found fun other inside =>
        agree other (List.mem_cons_of_mem _ inside)
    · simp [same]

namespace Hashed

/-! ## The verifier's side of a commitment, and its provider -/

/-- The verifier's side of a commitment to vectors over a hash of one range. -/
structure Checking (Query Digest Plain Label : Type) (Position Reply Payload : Label → Type) where
  /-- An item of a vector. -/
  Leaf : Type
  /-- The position of the vector that a position of a label reads. -/
  index : (label : Label) → Position label → Nat
  /-- The reply of a leaf at a position. -/
  reply : (label : Label) → Position label → Leaf → Reply label
  /-- The check of one opened plain value against a digest. -/
  verify : Label → Digest → Plain → OptionT (OracleComp (Query →ₒ Digest)) PUnit.{1}
  /-- The leaf that a plain value opens at a position of the vector, where it opens it. -/
  claimed : Plain → Nat → Option Leaf
  /-- What a position of a payload answers. -/
  read : (label : Label) → Payload label → Position label → Reply label
  /-- The payload under a digest, from the log of the hash. -/
  extract : (label : Label) → Digest → QueryLog (Query →ₒ Digest) → Payload label

/-- The prover's side of a provider over a hash. The soundness argument reads none of it. -/
structure Prover (Query Digest Plain Label : Type) (Position Payload : Label → Type)
    {CoinType : Type} (Coin : CoinType → Type) where
  /-- What the prover keeps of a payload that it committed to. -/
  Kept : Label → Type
  /-- The commitment to a payload, and what the prover keeps of it. -/
  commit : (label : Label) → Payload label → OracleComp (Query →ₒ Digest) (Digest × Kept label)
  /-- What the prover says in the opening phase, of what it committed to in order, the bounds
  of the labels and the queries recorded, each at a name. -/
  respond : List ((label : Label) × Digest × Payload label × Kept label) → (Label → Nat) →
    List ((label : Label) × Nat × Position label) → Speaking (Query →ₒ Digest) Plain Coin Unit

namespace Checking

variable {Query Digest Plain Label : Type} {Position Reply Payload : Label → Type}
  [DecidableEq Digest] [DecidableEq Label]
  (C : Checking Query Digest Plain Label Position Reply Payload)

/-- The leaf of the first plain value that opens a position. -/
def leafOpened (position : Nat) (plains : List Plain) : Option C.Leaf :=
  plains.findSome? fun plain => C.claimed plain position

/-- The table of the openings at the names of the handles: a position at a name that holds a
commitment of the label asked is answered by the leaf of the first plain value that opens its
position of the vector, among those opened at that handle; any other position is not. -/
def table (handles : Handles Label fun _ => Digest) (opened : List (List Plain)) :
    AnswerTable Label (Name Label) Position Reply :=
  fun label name position =>
    ((handles.zip opened)[name]?.bind fun entry =>
      if entry.1.1 = label then C.leafOpened (C.index label position) entry.2
      else none).map (C.reply label position)

omit [DecidableEq Digest] in
/-- The table of the openings answers within the handles: a name is answered only at a row
whose handle is of the label asked. -/
theorem table_within (handles : Handles Label fun _ => Digest)
    (opened : List (List Plain)) :
    AnswerTable.within handles (C.table handles opened) = C.table handles opened := by
  funext label name position
  rcases found : (handles.zip opened)[name]? with _ | ⟨entry, plains⟩
  · have none : C.table handles opened label name position = none := by simp [table, found]
    simp only [AnswerTable.within, none]
    split
    · split <;> rfl
    · rfl
  · have atHandle := (List.getElem?_zip_eq_some.mp found).1
    simp only [AnswerTable.within, atHandle]
    by_cases same : entry.1 = label
    · simp [same]
    · simp [same, table, found]

/-- **The provider of a commitment to vectors**, with any prover's side. -/
abbrev provider {CoinType : Type} {Coin : CoinType → Type}
    (prover : Prover Query Digest Plain Label Position Payload Coin) :
    Provider (Query →ₒ Digest) Plain Label CoinType Coin Position Reply (fun _ => Digest)
      Payload where
  Opened := List (List Plain)
  opening := fun handles most => hearEach (handles.map fun handle => most handle.1)
  check := fun handles opened =>
    if opened.length = handles.length then do
      (handles.zip opened).forM fun entry => entry.2.forM (C.verify entry.1.1 entry.1.2)
      pure (C.table handles opened)
    else failure
  read := C.read
  holding := fun label => .extracts (C.extract label)
  Kept := prover.Kept
  commit := prover.commit
  respond := prover.respond

omit [DecidableEq Digest] in
/-- **The tables of a provider of a commitment over a hash answer within the handles.** -/
theorem provider_answersWithin {CoinType : Type} {Coin : CoinType → Type}
    (prover : Prover Query Digest Plain Label Position Payload Coin) :
    (C.provider prover (CoinType := CoinType) (Coin := Coin)).AnswersWithin := by
  intro handles opened
  change AnswerTable.within handles <$> (if opened.length = handles.length then do
      (handles.zip opened).forM fun entry => entry.2.forM (C.verify entry.1.1 entry.1.2)
      pure (C.table handles opened)
    else failure) = (if opened.length = handles.length then do
      (handles.zip opened).forM fun entry => entry.2.forM (C.verify entry.1.1 entry.1.2)
      pure (C.table handles opened)
    else failure)
  split
  · simp only [map_bind, map_pure, table_within]
  · apply OptionT.ext
    simp

end Checking

/-! ## Parts of the log of the hash -/

section Log

variable {Query Digest : Type}

/-- Two entries of a log with one answer have the same query. -/
def Apart (log : QueryLog (Query →ₒ Digest)) : Prop :=
  ∀ first ∈ log, ∀ second ∈ log, (first.2 : Digest) = second.2 → first.1 = second.1

/-- A part of a log holds every entry of the log that answers a digest taken by a query of the
part. -/
def Closed (children : Query → List Digest) (full part : QueryLog (Query →ₒ Digest)) : Prop :=
  ∀ node ∈ part, ∀ entry ∈ full, (entry.2 : Digest) ∈ children node.1 → entry ∈ part

/-- A part of a log holds every entry of the log that answers a digest. -/
def Rooted (root : Digest) (full part : QueryLog (Query →ₒ Digest)) : Prop :=
  ∀ entry ∈ full, (entry.2 : Digest) = root → entry ∈ part

end Log

/-! ## The state of the hash, and runs under the logged hash -/

/-- The state of the hash in the provider's game: the cache of the hash drawn as it is asked,
the log, and the roots noted with their logs. -/
abbrev State (Query Digest Label : Type) : Type :=
  CommitmentPackage.Trace (Query →ₒ Digest).QueryCache (Query →ₒ Digest) Label fun _ => Digest

/-- The hash drawn as it is asked, logging its queries, over the state of the provider's
game. -/
abbrev logged (Query Digest Label : Type) [DecidableEq Query] [SampleableType Digest] :
    QueryImpl (Query →ₒ Digest) (StateT (State Query Digest Label) ProbComp) :=
  CommitmentPackage.logged (Query →ₒ Digest).randomOracle

section Runs

variable {Query Digest Label : Type}

/-- A state of the hash after another, in a run that asks the hash and notes nothing: the log
holds the earlier log, the roots noted are those noted, and at most `count` entries are
added. -/
structure Grows (before after : State Query Digest Label) (count : Nat) : Prop where
  /-- The log holds the earlier log. -/
  logged : before.2.1 ⊆ after.2.1
  /-- The roots noted are those noted before. -/
  seen : after.2.2 = before.2.2
  /-- At most `count` entries are added. -/
  bound : after.2.1.length ≤ before.2.1.length + count

/-- A state grows to itself, by any count. -/
theorem Grows.refl (state : State Query Digest Label) (count : Nat) : Grows state state count :=
  ⟨fun _ member => member, rfl, Nat.le_add_right _ _⟩

/-- A state that grows by a count grows by a larger one. -/
theorem Grows.mono {before after : State Query Digest Label} {count more : Nat}
    (grows : Grows before after count) (le : count ≤ more) : Grows before after more :=
  ⟨grows.logged, grows.seen, grows.bound.trans (Nat.add_le_add_left le _)⟩

/-- States that grow one after another grow by the sum. -/
theorem Grows.trans {before middle after : State Query Digest Label} {count more : Nat}
    (first : Grows before middle count) (second : Grows middle after more) :
    Grows before after (count + more) :=
  ⟨fun _ member => second.logged (first.logged member), second.seen.trans first.seen, by
    rw [← Nat.add_assoc]
    exact second.bound.trans (Nat.add_le_add_right first.bound _)⟩

variable [DecidableEq Query] [SampleableType Digest] {α β : Type}
  {before after : State Query Digest Label}

/-- A program over the hash, run under the logged hash from a state, may give a result and a
state. -/
def Runs (program : OracleComp (Query →ₒ Digest) α) (before : State Query Digest Label)
    (result : α) (after : State Query Digest Label) : Prop :=
  (result, after) ∈ support ((simulateQ (logged Query Digest Label) program).run before)

/-- A run of one program and then another passes a result and a state of the first. -/
theorem Runs.bind {program : OracleComp (Query →ₒ Digest) α}
    {next : α → OracleComp (Query →ₒ Digest) β} {result : β}
    (ran : Runs (program >>= next) before result after) :
    ∃ value middle, Runs program before value middle ∧ Runs (next value) middle result after := by
  simp only [Runs, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at ran
  obtain ⟨⟨value, middle⟩, first, second⟩ := ran
  exact ⟨value, middle, first, second⟩

/-- A program that gives a value gives it and leaves the state as it was. -/
theorem Runs.pure_eq {value result : α}
    (ran : Runs (pure value) before result after) : result = value ∧ after = before := by
  simpa only [Runs, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] using ran

/-- A query of the hash adds its entry to the log. -/
theorem Runs.query_logged {asked : Query} {reply : Digest}
    (ran : Runs (liftM ((Query →ₒ Digest).query asked)) before reply after) :
    Grows before after 1 ∧ ⟨asked, reply⟩ ∈ after.2.1 := by
  simp only [Runs, simulateQ_spec_query, logged, CommitmentPackage.logged,
    StateT.run_mk, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at ran
  obtain ⟨⟨_, _⟩, _, rfl, rfl⟩ := ran
  exact ⟨⟨List.subset_append_left _ _, rfl, by simp⟩,
    List.mem_append_right _ List.mem_cons_self⟩

/-- A run of one program that may fail and then another: the first fails, and so does the run,
or the run passes a result and a state of the first. -/
theorem Runs.some_bind {program : OptionT (OracleComp (Query →ₒ Digest)) α}
    {next : α → OptionT (OracleComp (Query →ₒ Digest)) β} {result : Option β}
    (ran : Runs (program >>= next).run before result after) :
    (Runs program.run before none after ∧ result = none) ∨
      ∃ value middle, Runs program.run before (some value) middle ∧
        Runs (next value).run middle result after := by
  simp only [OptionT.run_bind, Option.elimM] at ran
  obtain ⟨_ | value, middle, first, second⟩ := ran.bind
  · have ended : result = none ∧ after = middle := Runs.pure_eq second
    exact .inl ⟨ended.2.symm ▸ first, ended.1⟩
  · exact .inr ⟨value, middle, first, second⟩

/-- **Checks in turn that accept leave what each establishes of the log.** Where a check of an
item adds at most `count` entries and, accepting, establishes a property of the item at the
log that a longer log keeps, the checks of a list in turn, which stop at the first that does
not accept, add at most `count` for each item, and where all accept the property holds of
every item at the last log. -/
theorem Runs.forM_logged {Item : Type} (items : List Item)
    (test : Item → OptionT (OracleComp (Query →ₒ Digest)) PUnit)
    (holds : Item → QueryLog (Query →ₒ Digest) → Prop) (count : Nat)
    (stable : ∀ item log wider, holds item log → log ⊆ wider → holds item wider)
    (each : ∀ item ∈ items, ∀ (start stop : State Query Digest Label) result,
      Runs (test item).run start result stop →
        Grows start stop count ∧ (result = some ⟨⟩ → holds item stop.2.1))
    {result : Option PUnit} (ran : Runs (items.forM test).run before result after) :
    Grows before after (items.length * count) ∧
      (result = some ⟨⟩ → ∀ item ∈ items, holds item after.2.1) := by
  induction items generalizing before with
  | nil =>
    obtain ⟨_, rfl⟩ := Runs.pure_eq (value := some (PUnit.unit : PUnit.{1})) ran
    exact ⟨Grows.refl _ _, by simp⟩
  | cons item rest step =>
    simp only [List.forM] at ran
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    rcases ran.some_bind with ⟨lost, rfl⟩ | ⟨⟨⟩, middle, first, later⟩
    · exact ⟨(each item List.mem_cons_self _ _ _ lost).1.mono (Nat.le_add_right _ _), by simp⟩
    · obtain ⟨grows, here⟩ := each item List.mem_cons_self _ _ _ first
      obtain ⟨further, there⟩ :=
        step (fun other member => each other (List.mem_cons_of_mem _ member)) later
      refine ⟨grows.trans further, fun accepted other member => ?_⟩
      rcases List.mem_cons.mp member with rfl | inside
      · exact stable _ _ _ (here rfl) further.logged
      · exact there accepted other inside

/-- **The roots noted are no input of a run under the logged hash.** A program over the hash,
run from a state, gives its result as it does from the state with other roots noted: the
logged hash reads the cache and writes the cache and the log. -/
theorem run'_seen (program : OracleComp (Query →ₒ Digest) α)
    (seen : Seen (Query →ₒ Digest) Label fun _ => Digest) (start : State Query Digest Label) :
    (simulateQ (logged Query Digest Label) program).run' start =
      (simulateQ (logged Query Digest Label) program).run' (start.1, start.2.1, seen) := by
  let renote : State Query Digest Label → State Query Digest Label :=
    fun state => (state.1, state.2.1, seen)
  have every : AllQueriesSatisfy program (fun _ => True) := by
    induction program using OracleComp.inductionOn with
    | pure value => exact (allQueriesSatisfy_def _ _).mpr (isQueryBound_pure _ _ _ _)
    | query_bind asked next step =>
      exact (allQueriesSatisfy_query_bind_iff _ _ _).mpr ⟨True.intro, step⟩
  have commutes : ∀ asked, True → ∀ state,
      Prod.map id renote <$> (logged Query Digest Label asked).run state =
        (logged Query Digest Label asked).run (renote state) := by
    rintro asked _ ⟨cache, log, noted⟩
    simp only [renote, logged, CommitmentPackage.logged, StateT.run_mk, map_bind, map_pure,
      Prod.map]
    rfl
  have mapped := every.map_run_simulateQ_eq_of_query_map_eq renote commutes start
  simp only [StateT.run'_eq]
  change _ = Prod.fst <$> (simulateQ (logged Query Digest Label) program).run (renote start)
  rw [← mapped, Functor.map_map]
  rfl

end Runs

/-! ## What a commitment supplies for soundness -/

namespace Checking

variable {Query Digest Plain Label : Type} {Position Reply Payload : Label → Type}

/-- **What a hash-based commitment to vectors supplies for soundness.** The digests that a
query takes and a weight above their number; the queries of one check; what an accepted opening
leaves in the log, monotone; a run of the check adds at most its queries and, accepting, leaves
the opening in the log; and an opening left in a log whose answers are apart answers as the
payload extracted at any part of the log that is closed under children and holds the entries of
the root. -/
structure Sound [DecidableEq Query] [SampleableType Digest]
    (C : Checking Query Digest Plain Label Position Reply Payload) where
  /-- The digests that a query takes: those whose queries an extraction follows from it. -/
  children : Query → List Digest
  /-- What one entry of the log costs a later draw: a digest for its answer and one for each
  digest that its query takes. -/
  weight : Nat
  /-- The weight is above the number of digests that any query takes. -/
  children_le : ∀ asked, (children asked).length + 1 ≤ weight
  /-- The queries of one check at a label, at most. -/
  cost : Label → Nat
  /-- What an accepted opening of a plain value against a digest leaves in the log. -/
  Logged : Label → Digest → Plain → QueryLog (Query →ₒ Digest) → Prop
  /-- What an opening leaves in a log, it leaves in a longer one. -/
  logged_mono : ∀ {label root plain log wider}, Logged label root plain log → log ⊆ wider →
    Logged label root plain wider
  /-- A run of the check adds at most its queries and notes nothing, and where it accepts the
  opening is left in the log. -/
  verify_logged : ∀ {label root plain} {before after : State Query Digest Label}
    {result : Option PUnit.{1}}, Runs (C.verify label root plain).run before result after →
      Grows before after (cost label) ∧ (result = some ⟨⟩ → Logged label root plain after.2.1)
  /-- An opening left in a log whose answers are apart answers a position as the payload
  extracted at a part of the log does, where the part is closed under the digests that its
  queries take and holds every entry that answers the root. -/
  agrees : ∀ {full part : QueryLog (Query →ₒ Digest)} {label root plain}
    (position : Position label) {leaf : C.Leaf}, Apart full → part ⊆ full →
      Closed children full part → Rooted root full part → Logged label root plain full →
      C.claimed plain (C.index label position) = some leaf →
      C.reply label position leaf = C.read label (C.extract label root part) position

end Checking

/-! ## The loss of the provider's game -/

/-- Every query of the hash is counted, in one class. -/
def classes (Query : Type) (hashed : Key) : List (Key × (Query → Bool)) :=
  [(hashed, fun _ => true)]

/-- The loss of the provider's game at one opening. At most `asked` queries of the hash are
logged: the player's, and `height` for each of at most `width` openings of each of at most
`messages` commitments. At most `noted` roots are noted. Each fresh draw hits, with at most
`weight * asked + noted` over the size of the range, a digest it must miss. -/
noncomputable def loss (Digest : Type) [Fintype Digest] (hashed : Key)
    (weight messages width height : Nat) (budget : Budget) : ENNReal :=
  let asked := budget hashed + messages * width * height
  let noted := budget CommitmentPackage.declared + messages
  ((asked * (weight * asked + noted) : Nat) : ENNReal) / Fintype.card Digest

end Hashed

end

end Demonstrandum
