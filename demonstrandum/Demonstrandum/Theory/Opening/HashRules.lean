module

public import Demonstrandum.Theory.Opening.Games
public import Demonstrandum.Theory.Opening.Completeness
public import Demonstrandum.Theory.Provider.TreePaths
public import Demonstrandum.Theory.Provider.HashedBound

/-!
# The rules of a hash checked one occurrence at a time

A hash (`Hash`) has digests as commitments and gives how a payload reads at a position, how a
payload is extracted from a digest and a log of the hash, a test over the hash of one occurrence
(`HashAssertion`), a tariff of each label, the digests that a query takes (`Hash.children`), and a
weight. Its rules (`Hash.rules`) extract at every label and check each occurrence apart
(`checkEach`, of `Core`). An occurrence agrees with a log (`Hash.Agrees`) where, in every larger
log in which entries with one answer have one query, at every part of it that is closed under
the digests that its queries take and rooted at the occurrence's digest, the reply is what the
payload extracted at the part reads at the position; agreement with a log holds with every
larger log (`Hash.agrees_mono`). The hash is sound (`Hash.Sound`) where each query takes fewer
digests than the weight, and each run of the test grows the state of the hash by at most the
tariff of the occurrence's label and, where the test passes, ends at a log with which the
occurrence agrees.

The check passes where each test passes (`Hash.checkEach_pass`). Under a sound hash a run of the
check grows the state by at most the cost of the list, and every occurrence that it accepts is
in the list and agrees with the log after it (`Hash.check_logged`), so an invalid opening does
not take away the others verified in the same list. Where every commitment of the list was noted
with its log before the check, and the state after it keeps what the hash keeps (`Hashed.Kept`,
of `Demonstrandum.Theory.Provider.HashedKept`), the occurrences accepted do not break the rules
(`Hash.unbroken`). The loss of the provider game of a hash (`Hash.loss`) counts declarations
with the count and calls of the hash with the work: with the calls asked as the budget at the
key of the hash's class plus the work, and the commitments noted as the budget of declarations
plus the count, it is the calls asked times the sum of the weight times the calls asked and the
commitments noted, over the number of digests.

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable {Query Digest : Type}

/-- An occurrence whose commitment is a digest. -/
abbrev HashAssertion (Digest : Type) (Position Reply Evidence : Label → Type) :=
  Assertion (fun _ => Digest) Position Reply Evidence

/-- A hash with digests as commitments: the read of a payload, its extraction from a digest and
a log, the test of one occurrence, a tariff, the digests that a query takes and a weight. -/
structure Hash (Query Digest : Type) (Payload Position Reply Evidence : Label → Type) where
  read : ∀ l, Payload l → Position l → Reply l
  extract : ∀ l, Digest → QueryLog (Query →ₒ Digest) → Payload l
  test : HashAssertion Digest Position Reply Evidence →
    OptionT (OracleComp (Query →ₒ Digest)) PUnit.{1}
  tariff : Label → Nat
  children : Query → List Digest
  weight : Nat

namespace Hash

variable (H : Hash Query Digest Payload Position Reply Evidence)

/-- The rules of a hash: every label extracts, and each occurrence is checked apart. -/
def rules : Rules (Query →ₒ Digest) (fun _ => Digest) Payload Position Reply Evidence where
  read := H.read
  holding := fun l => .extracts (H.extract l)
  check := checkEach H.test

/-- A local statement about a successful check and a pair of nested logs.
The inner log records what was known at declaration. -/
def Agrees (a : HashAssertion Digest Position Reply Evidence) (log : QueryLog (Query →ₒ Digest)) :
    Prop :=
  ∀ full part, log ⊆ full → Hashed.Apart full → part ⊆ full →
    Hashed.Closed H.children full part → Hashed.Rooted a.2.1 full part →
    a.2.2.2.1 = H.read a.1 (H.extract a.1 a.2.1 part) a.2.2.1

/-- A sound hash: each query takes fewer digests than the weight, and each run of the test grows
the state by at most the tariff and, where the test passes, ends at a log that it agrees with. -/
structure Sound [DecidableEq Query] [SampleableType Digest] : Prop where
  children_le : ∀ q, (H.children q).length + 1 ≤ H.weight
  verify : ∀ (a : HashAssertion Digest Position Reply Evidence)
    {before after : Hashed.State Query Digest Label} {result},
    Hashed.Runs (H.test a).run before result after →
    Hashed.Grows before after (H.tariff a.1) ∧
      (result = some ⟨⟩ → H.Agrees a after.2.1)

/-- Items counted for declarations and verification work for hash calls. -/
noncomputable def loss (Digest : Type) [Fintype Digest] (key : Key)
    (weight count work : Nat) (budget : Budget) : ENNReal :=
  let asked := budget key + work
  let noted := budget CommitmentPackage.declared + count
  ((asked * (weight * asked + noted) : Nat) : ENNReal) / Fintype.card Digest


/-- The check of a hash passes where each test passes. -/
theorem checkEach_pass (answers : QueryImpl (Query →ₒ Digest) Id)
    (items : List (HashAssertion Digest Position Reply Evidence))
    (ok : ∀ a ∈ items, (simulateQ answers (H.test a).run).run = some ⟨⟩) :
    (simulateQ answers (H.rules.check items)).run = .pass := by
  change (simulateQ answers (checkEach H.test items)).run = _
  induction items with
  | nil => rfl
  | cons a rest ih =>
    have head : simulateQ answers (H.test a).run = (pure (some ⟨⟩) : Id _) :=
      ok a List.mem_cons_self
    have tail : simulateQ answers (checkEach H.test rest) = (pure .pass : Id _) :=
      ih fun b inside => ok b (List.mem_cons_of_mem _ inside)
    rw [checkEach, simulateQ_bind, head, pure_bind, simulateQ_bind, tail, pure_bind]
    rfl

/-- Agreement with a log holds with every larger log. -/
theorem agrees_mono {a : HashAssertion Digest Position Reply Evidence}
    {log full : QueryLog (Query →ₒ Digest)} (agrees : H.Agrees a log) (larger : log ⊆ full) :
    H.Agrees a full :=
  fun _ _ sub => agrees _ _ (List.Subset.trans larger sub)

variable [DecidableEq Query] [SampleableType Digest]

open Hashed

/-- An invalid opening does not erase other successes in this submission. -/
theorem check_logged (sound : H.Sound) (items : List (HashAssertion Digest Position Reply Evidence))
    {before after : State Query Digest Label} {result}
    (ran : Runs (H.rules.check items) before result after) :
    Grows before after (cost H.tariff items) ∧
    ∀ a ∈ result.accepted items, a ∈ items ∧ H.Agrees a after.2.1 := by
  change Runs (checkEach H.test items) _ _ _ at ran
  induction items generalizing before after result with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Runs.pure_eq (value := Report.pass) ran
    exact ⟨Grows.refl _ _, by simp [Report.accepted]⟩
  | cons a rest ih =>
    rw [checkEach] at ran
    obtain ⟨head, mid, first, later⟩ := ran.bind
    obtain ⟨tail, final, more, done⟩ := later.bind
    obtain ⟨step, passed⟩ := sound.verify a first
    obtain ⟨steps, checked⟩ := ih more
    have member : ∀ b ∈ tail.accepted rest, b ∈ a :: rest ∧ H.Agrees b final.2.1 :=
      fun b inside => ⟨List.mem_cons_of_mem _ (checked b inside).1, (checked b inside).2⟩
    cases head with
    | none =>
      obtain ⟨rfl, rfl⟩ := Runs.pure_eq (value := Report.fail (tail.accepted rest)) done
      exact ⟨step.trans steps, member⟩
    | some val =>
      have headAgrees := H.agrees_mono (passed rfl) steps.logged
      have all : ∀ b ∈ a :: tail.accepted rest, b ∈ a :: rest ∧ H.Agrees b final.2.1 := by
        intro b inside
        rcases List.mem_cons.mp inside with rfl | later
        · exact ⟨List.mem_cons_self, headAgrees⟩
        · exact member b later
      cases tail with
      | pass =>
        obtain ⟨rfl, rfl⟩ := Runs.pure_eq (value := Report.pass) done
        exact ⟨step.trans steps, all⟩
      | fail kept =>
        obtain ⟨rfl, rfl⟩ := Runs.pure_eq (value := Report.fail (a :: kept)) done
        exact ⟨step.trans steps, all⟩

variable [DecidableEq Label] [DecidableEq Digest]

/-- Under a sound hash, where every commitment of the list was noted with its log before the
check and the state after it is kept (`Kept`), the occurrences accepted do not break the rules. -/
theorem unbroken (sound : H.Sound) (items : List (HashAssertion Digest Position Reply Evidence))
    {before after : State Query Digest Label} {result}
    (ran : Runs (H.rules.check items) before result after)
    (noted : ∀ entry ∈ roots items, (entry, before.2.2.logOf entry) ∈ before.2.2)
    (kept : Kept H.children after) :
    ¬ H.rules.Broken before.2.2 (result.accepted items) := by
  obtain ⟨grows, verified⟩ := H.check_logged sound items ran
  rintro (⟨l, root, pos, reply, proof, found, ex, held, differs⟩ |
    ⟨l, root, held, _⟩)
  · change Holding.extracts (H.extract l) = Holding.extracts ex at held
    cases held
    obtain ⟨inside, agrees⟩ := verified _ found
    have mem := noted ⟨l, root⟩ (List.mem_map.mpr ⟨_, inside, rfl⟩)
    have remains : ((⟨l, root⟩ : (_ : Label) × Digest), before.2.2.logOf ⟨l, root⟩) ∈
        after.2.2 := grows.seen.symm ▸ mem
    exact differs (agrees _ _ (fun _ h => h) kept.apart
      (fun _ h => kept.within _ remains _ h) (kept.closed _ remains) (kept.rooted _ remains))
  · cases held

end Hash

end

end Demonstrandum.Opening
