module

public import Demonstrandum.Theory.Opening.Independent

/-!
# Acceptance of the compiled decision and checks that test each item

The check of rules is separate at an answer of the primitive and a test of assertions
(`Separate`) where it passes at a list exactly when each item passes the test; a joint check
need not be. A check of separate tests (`checkEach`, in `Opening.Core`) passes exactly when each
test succeeds (`checkEach_iff`), so the rules of a hash are separate at their test
(`Hash.separate`). The sum of two separate rules (`Rules.sum`, in `Opening.Composition`) is
separate at the test by side (`sideTest`, `Separate.sum`).

The compiled decision (`Rules.compile`, in `Opening.Core`), answered by a fixed function of the
primitive, accepts a transcript with an output exactly when the check passes at the transcript's
assertions and the output is the transcript's (`Rules.accepts_iff`). The verdict of the games
(`Rules.verdict`, in `Opening.Games`) runs exactly the check of the compiled decision: it wins
where the decision returns an output and the claim is not valid (`Rules.verdict_eq`).

`immediate` reads a decision along a path as a verifier that tests each assertion when its reply is
heard. At each query the next value of the path is plain, reads at the query's label, and passes the
test with the query, and the path ends where the decision returns the output; a commitment or a coin
where a plain value is due rejects. It holds exactly where the decision driven along the path
(`driveDecision`, in `Opening.Core`) ends with the output and assertions that each pass the test
(`immediate_iff`). Where the check is separate at the test, `immediate` at the decision of the named
interaction over commitments holds exactly where `openingHearing` (in `Opening.Core`) ends along the
path at a transcript that the answered compiled decision accepts with the output
(`immediate_compiled`).

SKELETON: real.
-/

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable (P : Rules prim Com Payload Position Reply Evidence)
  (fixed : QueryImpl prim Id)

/-- Individual checks can be run together when acceptance is conjunction.
A general joint check need not satisfy this condition. -/
def Separate (valid : Assertion Com Position Reply Evidence → Prop) : Prop :=
  ∀ items, (simulateQ fixed (P.check items)).run = .pass ↔ ∀ a ∈ items, valid a

/-- A check of separate tests passes exactly when each test succeeds. -/
theorem checkEach_iff {α : Type} (test : α → OptionT (OracleComp prim) PUnit.{1})
    (items : List α) :
    (simulateQ fixed (checkEach test items)).run = .pass ↔
      ∀ x ∈ items, (simulateQ fixed (test x).run).run = some ⟨⟩ := by
  induction items with
  | nil => simp [checkEach]
  | cons x rest ih =>
    rw [List.forall_mem_cons, ← ih]
    simp only [checkEach, simulateQ_bind, Id.run_bind]
    cases (simulateQ fixed (test x).run).run <;>
      cases (simulateQ fixed (checkEach test rest)).run <;> simp

/-- The rules of a hash are separate at its test. -/
theorem Hash.separate {Query Digest : Type}
    (H : Hash Query Digest Payload Position Reply Evidence)
    (functions : QueryImpl (Query →ₒ Digest) Id) :
    Separate H.rules functions
      (fun x => (simulateQ functions (H.test x).run).run = some ⟨⟩) :=
  checkEach_iff functions H.test

section Both
variable {L R : Type} {C Y I V E : L → Type} {D Z J W F : R → Type}
  (left : Rules prim C Y I V E) (right : Rules prim D Z J W F)

/-- The test of a joined assertion: the test of its side. -/
def sideTest (a : Assertion C I V E → Prop) (b : Assertion D J W F → Prop) :
    Joined C I V E D J W F → Prop
  | ⟨.inl l, v⟩ => a ⟨l, v⟩
  | ⟨.inr r, v⟩ => b ⟨r, v⟩

/-- The sum of two separate rules is separate at the test by side. -/
theorem Separate.sum {a : Assertion C I V E → Prop} {b : Assertion D J W F → Prop}
    (first : Separate left fixed a) (second : Separate right fixed b) :
    Separate (left.sum right) fixed (sideTest a b) := by
  intro items
  have both : ∀ x y, Report.join items x y = .pass ↔ x = .pass ∧ y = .pass := by
    rintro (_ | _) (_ | _) <;> simp [Report.join, Report.passed]
  simp only [Rules.sum, simulateQ_bind, simulateQ_pure, Id.run_bind, Id.run_pure, both,
    first _, second _]
  constructor
  · rintro ⟨h, k⟩ ⟨l | r, v⟩ member
    · exact h ⟨l, v⟩ (List.mem_filterMap.mpr ⟨_, member, rfl⟩)
    · exact k ⟨r, v⟩ (List.mem_filterMap.mpr ⟨_, member, rfl⟩)
  · intro ok
    constructor <;> intro x member <;>
      obtain ⟨⟨l | r, v⟩, inside, found⟩ := List.mem_filterMap.mp member <;>
      cases found <;> exact ok _ inside

end Both

variable [DecidableEq Label] (format : Format Plain Reply Evidence)
  (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)

/-- The compiled decision, answered by a fixed function, accepts a transcript with an output
exactly when the check passes at its assertions and the output is the transcript's. -/
theorem Rules.accepts_iff (claim : Claim)
    (tr : Transcript Com Position Reply Evidence View Output) (out : Output) :
    ((P.compile format names).answered fixed).accepts claim tr out ↔
      (simulateQ fixed (P.check tr.2.2)).run = .pass ∧ tr.2.1 = out := by
  simp only [AskingInteraction.answered, Rules.compile, OptionT.run_mk, simulateQ_bind,
    simulateQ_pure, Id.run_bind, Id.run_pure]
  cases (simulateQ fixed (P.check tr.2.2)).run <;> simp [Report.passed]

open Classical in
/-- The verdict in the games executes exactly the check in the compiled decision.
The decision returns the output held by the hearing on success. -/
theorem Rules.verdict_eq {Message : Type} (world : QueryImpl prim (StateT τ ProbComp))
    (valid : Claim → Prop) (s : τ) (claim : Claim) (path : Path Message CoinType Coin)
    (tr : Transcript Com Position Reply Evidence View Output) :
    P.verdict world valid s claim path tr () = (do
      let output ← simulateQ world ((P.compile format names).decision claim tr).run
      pure (decide (output.isSome = true ∧ ¬ valid claim))) := by
  simp only [Rules.verdict, Rules.compile, OptionT.run_mk, simulateQ_bind, simulateQ_pure,
    bind_assoc, pure_bind]
  congr 1
  funext report
  cases report <;> rfl

section Immediate

variable (test : Assertion Com Position Reply Evidence → Prop)

/-- A verifier that tests each assertion when its reply is heard. It reads the
whole path and rejects a commitment or a coin where a plain value is due. -/
def immediate (program : OracleComp (Queries Label Com Position Reply) (Option Output)) :
    Path (Heard Plain Label Com) CoinType Coin → Output → Prop :=
  OracleComp.construct
    (C := fun _ => Path (Heard Plain Label Com) CoinType Coin → Output → Prop)
    (fun result path out => path = [] ∧ result = some out)
    (fun q _ next path out => match path with
      | .heard (.plain x) :: rest =>
        match format.read q.1 x with
        | none => False
        | some pair => test ⟨q.1, q.2.1, q.2.2, pair⟩ ∧ next pair.1 rest out
      | _ => False)
    program

variable [DecidableEq CoinType]

omit [DecidableEq Label] in
/-- `immediate` holds along a path exactly where the decision driven along it ends with the
output and assertions that each pass the test. -/
theorem immediate_iff (program : OracleComp (Queries Label Com Position Reply) (Option Output))
    (path : Path (Heard Plain Label Com) CoinType Coin) (out : Output) :
    immediate format test program path out ↔
      ∃ items, (driveDecision format program).advance path = some (.done (out, items)) ∧
        ∀ x ∈ items, test x := by
  induction program using OracleComp.inductionOn generalizing path with
  | pure v =>
    cases v <;> cases path <;> simp [immediate, driveDecision, Hearing.advance]
  | query_bind q next ih =>
    obtain ⟨l, root, pos⟩ := q
    rw [driveDecision_step, immediate, OracleComp.construct_query_bind]
    rcases path with _ | ⟨(⟨x | ⟨k, c⟩⟩ | ⟨t, v⟩), path⟩
    · simp [Hearing.advance]
    · simp only [Hearing.advance]
      rcases accepted : format.read l x with _ | ⟨a, e⟩
      · cases path <;> simp [Hearing.advance]
      · rw [Hearing.advance_map]
        have follows := ih a path
        unfold immediate at follows
        dsimp only
        rw [follows]
        cases reached : (driveDecision format (next a)).advance path with
        | none => simp
        | some after =>
          cases after with
          | done result =>
            rcases result with ⟨v, items⟩
            simp [Hearing.map, and_assoc, and_left_comm]
          | _ => simp [Hearing.map]
    · cases path <;> simp [Hearing.advance]
    · simp [Hearing.advance]

/-- Where the check is separate at the test, `immediate` at the decision of the named interaction
holds exactly where `openingHearing` ends along the path at a transcript that the answered compiled
decision accepts. -/
theorem immediate_compiled (separate : Separate P fixed test)
    (claim : Claim) (initial : View × Handles Label Com)
    (path : Path (Heard Plain Label Com) CoinType Coin) (out : Output) :
    immediate format test ((names.over Com).decision claim initial).run path out ↔
      ∃ items, (openingHearing format names claim initial).advance path =
          some (.done (initial, out, items)) ∧
        ((P.compile format names).answered fixed).accepts claim (initial, out, items) out := by
  rw [immediate_iff]
  simp only [openingHearing, Hearing.advance_map, Rules.accepts_iff, separate _, and_true]
  cases (driveDecision format ((names.over Com).decision claim initial).run).advance path with
  | none => simp
  | some h => cases h <;> simp [Hearing.map]

end Immediate

end

end Demonstrandum.Opening
