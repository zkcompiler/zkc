module

public import Demonstrandum.Theory.Compose.Complete
public import Demonstrandum.Theory.Transport.Slots
import VCVio.EvalDist.ProbabilityBounds

/-!
# Two hearings in step

Two hearing processes over the same heard values and coins are in step at a relation of their
ends (`Hearing.InStep`) where they are the same tree and the two ends that one path reaches are
related: they hear together, draw the same coin together, reject together and end together,
the two transcripts related. The transcripts may be of different types, so a change of
transcripts, a transcript that is a list on one side and a pair on the other, needs no inverse:
the relation says how the two ends correspond.

Being in step is an equivalence up to the relation (`refl`, `swap`, `trans`), is kept by what
follows each end (`bind`, `map`) and by a weaker relation (`weaken`). It is two observations:
the two hearings with their transcripts forgotten are equal (`InStep.shape_eq`), and the ends
that one path reaches are related (`InStep.endAt`); the two together give it back
(`inStep_iff`). Two hearings in step at equality are equal (`InStep.eq`), a hearing in step with
one of at most a number of blocks has at most that number (`InStep.blocksAtMost`), and one in step
with one that a profile permits is permitted (`InStep.permitsWithin`), a path of the second
reaches a process in step with the one that the path reaches in the first (`InStep.follow`),
the coins of a block have the same law on both (`InStep.block_prEvent`), and an honest run of
one prover is as likely to fail on one as on the other, where a failing end of the second gives
a failing end of the first at the end that the same path reaches (`InStep.honest_le`).
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Later Third Fourth : Type}

/-- **Two hearings in step** at a relation of their ends: the same tree, the two ends that one
path reaches related. -/
inductive Hearing.InStep (related : Transcript → Later → Prop) :
    Hearing Message CoinType Coin Transcript → Hearing Message CoinType Coin Later → Prop where
  | done {transcript : Transcript} {later : Later} :
    related transcript later → Hearing.InStep related (.done transcript) (.done later)
  | reject : Hearing.InStep related .reject .reject
  | hear {next : Message → Hearing Message CoinType Coin Transcript}
      {after : Message → Hearing Message CoinType Coin Later} :
    (∀ message, Hearing.InStep related (next message) (after message)) →
    Hearing.InStep related (.hear next) (.hear after)
  | coin (type : CoinType) {next : Coin type → Hearing Message CoinType Coin Transcript}
      {after : Coin type → Hearing Message CoinType Coin Later} :
    (∀ value, Hearing.InStep related (next value) (after value)) →
    Hearing.InStep related (.coin type next) (.coin type after)

/-- The shape of a hearing: the hearing with its transcripts forgotten. -/
def Hearing.shape (hearing : Hearing Message CoinType Coin Transcript) :
    Hearing Message CoinType Coin Unit :=
  hearing.map fun _ => ()

namespace Hearing.InStep

variable {hearing : Hearing Message CoinType Coin Transcript}
  {other : Hearing Message CoinType Coin Later} {third : Hearing Message CoinType Coin Third}
  {related : Transcript → Later → Prop}

/-- A hearing is in step with itself at equality. -/
theorem refl (hearing : Hearing Message CoinType Coin Transcript) :
    Hearing.InStep Eq hearing hearing := by
  induction hearing with
  | done => exact .done rfl
  | reject => exact .reject
  | hear _ inner => exact .hear inner
  | coin type _ inner => exact .coin type inner

/-- Being in step, the other way round. -/
theorem swap (inStep : Hearing.InStep related hearing other) :
    Hearing.InStep (fun later transcript => related transcript later) other hearing := by
  induction inStep with
  | done holds => exact .done holds
  | reject => exact .reject
  | hear _ inner => exact .hear inner
  | coin type _ inner => exact .coin type inner

/-- Being in step through a middle hearing, at a relation that the two relations give. -/
theorem trans {next : Later → Third → Prop} {joined : Transcript → Third → Prop}
    (first : Hearing.InStep related hearing other) (second : Hearing.InStep next other third)
    (cut : ∀ transcript later end_, related transcript later → next later end_ →
      joined transcript end_) :
    Hearing.InStep joined hearing third := by
  induction first generalizing third with
  | done holds => cases second with | done also => exact .done (cut _ _ _ holds also)
  | reject => cases second; exact .reject
  | hear _ inner => cases second with | hear step => exact .hear fun message => inner message (step message)
  | coin type _ inner =>
    cases second with | coin _ step => exact .coin type fun value => inner value (step value)

/-- **What follows related ends** in step keeps the two in step. -/
theorem bind {joined : Third → Fourth → Prop} (inStep : Hearing.InStep related hearing other)
    {after : Transcript → Hearing Message CoinType Coin Third}
    {afterOther : Later → Hearing Message CoinType Coin Fourth}
    (next : ∀ transcript later, related transcript later →
      Hearing.InStep joined (after transcript) (afterOther later)) :
    Hearing.InStep joined (hearing.bind after) (other.bind afterOther) := by
  induction inStep with
  | done holds => exact next _ _ holds
  | reject => exact .reject
  | hear _ inner => exact .hear inner
  | coin type _ inner => exact .coin type inner

/-- Changes of transcripts that keep related ends related keep the two in step. -/
theorem map {joined : Third → Fourth → Prop} (inStep : Hearing.InStep related hearing other)
    {change : Transcript → Third} {changeOther : Later → Fourth}
    (keeps : ∀ transcript later, related transcript later →
      joined (change transcript) (changeOther later)) :
    Hearing.InStep joined (hearing.map change) (other.map changeOther) := by
  rw [Hearing.map_eq_bind, Hearing.map_eq_bind]
  exact inStep.bind fun transcript later holds => .done (keeps transcript later holds)

/-- Being in step at a weaker relation. -/
theorem weaken {weaker : Transcript → Later → Prop}
    (inStep : Hearing.InStep related hearing other)
    (implies : ∀ transcript later, related transcript later → weaker transcript later) :
    Hearing.InStep weaker hearing other :=
  inStep.trans (.refl other) fun _ _ _ holds same => same ▸ implies _ _ holds

/-- Two hearings in step have the same shape. -/
theorem shape_eq (inStep : Hearing.InStep related hearing other) :
    hearing.shape = other.shape := by
  induction inStep with
  | done | reject => rfl
  | hear _ inner | coin _ _ inner =>
    simp only [Hearing.shape, Hearing.map] at inner ⊢
    congr 1
    exact funext inner

/-- Two hearings in step at two relations are in step at both. -/
theorem and {both : Transcript → Later → Prop} (left : Hearing.InStep related hearing other)
    (right : Hearing.InStep both hearing other) :
    Hearing.InStep (fun transcript later => related transcript later ∧ both transcript later)
      hearing other := by
  induction left with
  | done holds => cases right with | done holdsBoth => exact .done ⟨holds, holdsBoth⟩
  | reject => exact .reject
  | hear _ inner =>
    cases right with | hear each => exact .hear fun message => inner message (each message)
  | coin type _ inner =>
    cases right with | coin _ each => exact .coin type fun value => inner value (each value)

/-- Two hearings in step at equality are equal. -/
theorem eq {hearing other : Hearing Message CoinType Coin Transcript}
    (inStep : Hearing.InStep Eq hearing other) : hearing = other := by
  induction inStep with
  | done same => rw [same]
  | reject => rfl
  | hear _ inner | coin _ _ inner => rw [funext inner]

/-- Two hearings in step have the same bounds of blocks, at the start and inside a block. -/
theorem blocks (inStep : Hearing.InStep related hearing other) (count : Nat) :
    (other.blocksAtMost count → hearing.blocksAtMost count) ∧
      (other.blocksInside count → hearing.blocksInside count) := by
  induction inStep generalizing count with
  | done _ => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | reject => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | hear _ inner =>
    exact ⟨fun bounded message => (inner message count).1 (bounded message),
      fun bounded message => (inner message count).1 (bounded message)⟩
  | coin _ _ inner =>
    refine ⟨fun bounded => ?_, fun bounded value => (inner value count).2 (bounded value)⟩
    cases count with
    | zero => exact bounded
    | succ count => exact fun value => (inner value count).2 (bounded value)

/-- **A hearing in step with one of at most a number of blocks has at most that number.** -/
theorem blocksAtMost (inStep : Hearing.InStep related hearing other) {count : Nat}
    (bounded : other.blocksAtMost count) : hearing.blocksAtMost count :=
  (inStep.blocks count).1 bounded

/-- **A hearing in step with one that a profile permits is permitted.** -/
theorem permitsWithin {ok : CoinType → Prop} {width : Nat}
    (inStep : Hearing.InStep related hearing other) {remaining : Nat}
    (permitted : other.permitsWithin ok width remaining) :
    hearing.permitsWithin ok width remaining := by
  induction inStep generalizing remaining with
  | done _ => trivial
  | reject => trivial
  | hear _ inner => exact fun message => inner message (permitted message)
  | coin _ _ inner =>
    cases remaining with
    | zero => exact permitted
    | succ remaining => exact ⟨permitted.1, fun value => inner value (permitted.2 value)⟩

variable [DecidableEq CoinType]

/-- **A path of the second** reaches a process in step with the one that it reaches in the
first. -/
theorem follow (inStep : Hearing.InStep related hearing other) (path : Path Message CoinType Coin)
    {reached : Hearing Message CoinType Coin Later} (found : other.advance path = some reached) :
    ∃ before, hearing.advance path = some before ∧ Hearing.InStep related before reached := by
  induction inStep generalizing path with
  | done holds =>
    cases path with
    | nil => cases found; exact ⟨_, rfl, .done holds⟩
    | cons step _ => cases step <;> simp [Hearing.advance] at found
  | reject =>
    cases path with
    | nil => cases found; exact ⟨_, rfl, .reject⟩
    | cons step _ => cases step <;> simp [Hearing.advance] at found
  | hear step inner =>
    rcases path with _ | ⟨message | ⟨type, value⟩, path⟩
    · cases found; exact ⟨_, rfl, .hear step⟩
    · exact inner message path found
    · simp [Hearing.advance] at found
  | coin type step inner =>
    rcases path with _ | ⟨message | ⟨said, value⟩, path⟩
    · cases found; exact ⟨_, rfl, .coin type step⟩
    · simp [Hearing.advance] at found
    · by_cases same : said = type
      · subst same
        simp only [Hearing.advance, ↓reduceDIte] at found ⊢
        exact inner value path found
      · simp [Hearing.advance, same] at found

/-- **The ends that one path reaches** are related. -/
theorem endAt (inStep : Hearing.InStep related hearing other) (path : Path Message CoinType Coin)
    {later : Later} (found : other.advance path = some (.done later)) :
    ∃ transcript, hearing.advance path = some (.done transcript) ∧ related transcript later := by
  obtain ⟨_, reached, paired⟩ := inStep.follow path found
  cases paired with | done holds => exact ⟨_, reached, holds⟩

/-- Two hearings in step are in step at their relation where the two ends are reached by one
path. -/
theorem reached (inStep : Hearing.InStep related hearing other) :
    Hearing.InStep (fun transcript later => related transcript later ∧
      ∃ path, hearing.advance path = some (.done transcript) ∧
        other.advance path = some (.done later)) hearing other := by
  induction inStep with
  | done holds => exact .done ⟨holds, [], rfl, rfl⟩
  | reject => exact .reject
  | hear _ inner =>
    exact .hear fun message => (inner message).weaken
      fun _ _ ⟨holds, path, left, right⟩ => ⟨holds, .heard message :: path, left, right⟩
  | coin type _ inner =>
    refine .coin type fun value => (inner value).weaken ?_
    rintro _ _ ⟨holds, path, left, right⟩
    exact ⟨holds, .coin type value :: path, by simpa [Hearing.advance] using left,
      by simpa [Hearing.advance] using right⟩

end Hearing.InStep

/-- A hearing with its transcript through a function is in step with the hearing, each changed
end the change of the paired one. -/
theorem Hearing.inStep_map (hearing : Hearing Message CoinType Coin Transcript)
    (change : Transcript → Later) :
    Hearing.InStep (fun later transcript => later = change transcript) (hearing.map change)
      hearing := by
  induction hearing with
  | done => exact .done rfl
  | reject => exact .reject
  | hear _ inner => exact .hear inner
  | coin type _ inner => exact .coin type inner

/-- Two hearings of the same shape are in step at the relation that always holds. -/
theorem Hearing.inStep_of_shape {hearing : Hearing Message CoinType Coin Transcript}
    {other : Hearing Message CoinType Coin Later} (same : hearing.shape = other.shape) :
    Hearing.InStep (fun _ _ => True) hearing other := by
  have forget {Any : Type} (any : Hearing Message CoinType Coin Any) :
      Hearing.InStep (fun _ _ => True) any any.shape := by
    induction any with
    | done => exact .done trivial
    | reject => exact .reject
    | hear _ inner => exact .hear inner
    | coin type _ inner => exact .coin type inner
  have left := forget hearing
  rw [same] at left
  exact left.trans (forget other).swap fun _ _ _ _ _ => trivial

/-- **Being in step is two observations**: the same shape, and related ends where one path
reaches the two. -/
theorem Hearing.inStep_iff [DecidableEq CoinType] {hearing : Hearing Message CoinType Coin Transcript}
    {other : Hearing Message CoinType Coin Later} {related : Transcript → Later → Prop} :
    Hearing.InStep related hearing other ↔ hearing.shape = other.shape ∧
      ∀ path transcript later, hearing.advance path = some (.done transcript) →
        other.advance path = some (.done later) → related transcript later := by
  constructor
  · refine fun inStep => ⟨inStep.shape_eq, fun path transcript later left right => ?_⟩
    obtain ⟨_, found, holds⟩ := inStep.endAt path right
    rw [left] at found
    cases found
    exact holds
  · rintro ⟨same, ends⟩
    exact (Hearing.inStep_of_shape same).reached.weaken
      fun _ _ ⟨_, path, left, right⟩ => ends path _ _ left right

section Laws

variable [∀ type, SampleableType (Coin type)] {hearing : Hearing Message CoinType Coin Transcript}
  {other : Hearing Message CoinType Coin Later} {related : Transcript → Later → Prop}

/-- **The coins of a block** have the same law on two hearings in step. -/
theorem Hearing.InStep.block_prEvent (inStep : Hearing.InStep related hearing other)
    (event : Path Message CoinType Coin → Prop) :
    Pr{let drawn ← hearing.block}[event drawn.1] = Pr{let drawn ← other.block}[event drawn.1] := by
  have shapes := congrArg (fun forgotten : Hearing Message CoinType Coin Unit =>
    Pr{let drawn ← forgotten.block}[event drawn.1]) inStep.shape_eq
  simpa only [Hearing.shape, Hearing.block_map, prEvent_map] using shapes

/-- **An honest run on two hearings in step**: a prover fails on the second no more often than
on the first, where a prover that gives up on the second gives up on the first and a failing end
of the second is failing at the end that the same path reaches in the first. -/
theorem Hearing.InStep.honest_le [DecidableEq CoinType]
    (inStep : Hearing.InStep related hearing other) (speak : Path Message CoinType Coin → Option Message)
    (before : Option (Path Message CoinType Coin × Transcript) → Prop)
    (after : Option (Path Message CoinType Coin × Later) → Prop)
    (quit : after none → before none)
    (transfer : ∀ path transcript later, hearing.advance path = some (.done transcript) →
      other.advance path = some (.done later) → related transcript later →
        after (some (path, later)) → before (some (path, transcript))) :
    Pr{let ended ← other.honest speak}[after ended] ≤
      Pr{let ended ← hearing.honest speak}[before ended] := by
  let failing : Option (Path Message CoinType Coin × Unit) → Prop
    | none => before none
    | some (path, _) => ∃ transcript, hearing.advance path = some (.done transcript) ∧
        before (some (path, transcript))
  refine le_trans (b := Pr{let ended ← other.shape.honest speak}[failing ended]) ?_ ?_
  · rw [Hearing.shape, Hearing.honest_map, prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun ended inside failed => ?_
    rcases ended with _ | ⟨path, later⟩
    · exact quit failed
    · have found := Hearing.honest_reaches _ _ _ _ inside
      obtain ⟨transcript, reached, holds⟩ := inStep.endAt path found
      exact ⟨transcript, reached, transfer path transcript later reached found holds failed⟩
  · rw [← inStep.shape_eq, Hearing.shape, Hearing.honest_map, prEvent_map]
    refine prEvent_mono_of_support _ _ _ fun ended inside failed => ?_
    rcases ended with _ | ⟨path, transcript⟩
    · exact failed
    · obtain ⟨_, atEnd, fails⟩ := failed
      rw [Hearing.honest_reaches _ _ _ _ inside] at atEnd
      cases atEnd
      exact fails

end Laws

end

end Demonstrandum
