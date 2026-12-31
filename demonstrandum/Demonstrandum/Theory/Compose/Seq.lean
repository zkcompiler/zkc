module

public import Demonstrandum.Theory.Interaction
import Demonstrandum.Theory.Interaction.Paths
import Demonstrandum.Theory.StateRestoration.Replay
import VCVio.EvalDist.ProbabilityBounds

/-!
# Two interactions in sequence

Two interactions in sequence: the first is heard, and the claim of the second is what a
function, public to the verifier, reads off the first's claim and transcript. The whole
accepts where the first accepts with that claim as its output and the second accepts. A
called description is such a part; its lemma is then used in its caller through the record of
the whole.

Along a path of the whole, the seam is where the first part ends: the prefix that reaches the
first's end, its transcript, and the rest of the path, which is a path of the second. A
candidate witness of the whole is one of the first part or one of the second, a sum with no
default. Going back over the first step of the second part, a candidate of the second is
taken to a witness of the second's claim (its map at the empty path) and then into the first
by the first's map at its end. The predicate of the whole holds of a candidate of the first
up to the seam, as the first's predicate, and of a candidate of the second past the seam,
where the first accepted with the claim of the second, as the second's predicate on the rest.

A block of the whole may hold coins of both parts: where the first part ends on a coin and
the second starts on one, the last block of the first and the first block of the second are
one block, and its error is the sum of the two. The error of a position inside the first part
is the first's error, and the largest error of the second's first block at a transcript with
which coins alone end the first part from that position; nothing is added at a position from
which the block ends inside the first part.

The record of the whole follows from the records of the parts, with no further hypothesis: the
empty path from the first's law, a heard value and the end from the laws of both, and a block
from the bounds of both, by a union bound where the block is shared. A run of the whole has
at most the blocks of a run of each part together.

The steps of a description are read as this sequence (`Demonstrandum.Source.FollowsAt.seq`), and
its call of a linked description as the interaction of the called one
(`Demonstrandum.Source.FollowsAt.linked`).

Owed: a count of blocks that counts once a block that the two parts share.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type}

/-! ## The seam and the sequence -/

/-- Where a hearing process ends along a path: the prefix of the path that reaches its end,
the transcript there and the rest of the path; none where no prefix of the path reaches an
end. -/
def Hearing.seam [DecidableEq CoinType] {Transcript : Type} :
    Hearing Message CoinType Coin Transcript → Path Message CoinType Coin →
      Option (Path Message CoinType Coin × Transcript × Path Message CoinType Coin)
  | .done transcript, rest => some ([], transcript, rest)
  | .reject, _ => none
  | .hear next, .heard message :: rest =>
    ((next message).seam rest).map fun found => (.heard message :: found.1, found.2)
  | .coin type next, .coin said value :: rest =>
    if same : said = type then
      ((next (same ▸ value)).seam rest).map fun found => (.coin said value :: found.1, found.2)
    else none
  | .hear _, _ => none
  | .coin _ _, _ => none

/-- The first interaction, then the second at the claim that `output` reads off the first's
claim and transcript. The whole accepts where the first accepts with that claim as its output
and the second accepts. -/
def Interaction.seq {Claim First Middle Second Output : Type}
    (first : Interaction Message CoinType Coin Claim First Middle)
    (output : Claim → First → Middle)
    (second : Interaction Message CoinType Coin Middle Second Output) :
    Interaction Message CoinType Coin Claim (First × Second) Output where
  hearing claim := (first.hearing claim).bind fun heard =>
    (second.hearing (output claim heard)).map fun later => (heard, later)
  accepts claim transcript result :=
    first.accepts claim transcript.1 (output claim transcript.1) ∧
      second.accepts (output claim transcript.1) transcript.2 result

/-- The backward maps of a sequence. A candidate is of the first part or of the second. A
candidate of the second, going back over the first step of the second part, is taken to a
witness of the second's claim by the second's map at the empty path, and then to a candidate
of the first by the first's map at its end. -/
def Backward.seq [DecidableEq CoinType]
    {Claim First Middle Output Witness MiddleWitness OutputWitness Former Latter : Type}
    (first : Interaction Message CoinType Coin Claim First Middle)
    (output : Claim → First → Middle)
    (one : Backward Message CoinType Coin Claim Middle Witness MiddleWitness Former)
    (two : Backward Message CoinType Coin Middle Output MiddleWitness OutputWitness Latter) :
    Backward Message CoinType Coin Claim Output Witness OutputWitness (Former ⊕ Latter) where
  step claim path step candidate :=
    match candidate with
    | .inl former => (one.step claim path step former).map .inl
    | .inr latter =>
      match (first.hearing claim).seam path with
      | none => none
      | some (front, heard, []) =>
        (((two.step (output claim heard) [] step latter).bind
          (two.first (output claim heard))).bind
            (one.last claim front (output claim heard))).map .inl
      | some (_, heard, rest) => (two.step (output claim heard) rest step latter).map .inr
  first claim candidate :=
    match candidate with
    | .inl former => one.first claim former
    | .inr _ => none
  last claim path result witness :=
    match (first.hearing claim).seam path with
    | none => none
    | some (front, heard, []) =>
      (((two.last (output claim heard) [] result witness).bind
        (two.first (output claim heard))).bind (one.last claim front (output claim heard))).map
          .inl
    | some (_, heard, rest) => (two.last (output claim heard) rest result witness).map .inr

/-- The error of a position of a sequence. Past the seam it is the second's error on the rest
of the path. Inside the first part it is the first's error, and the largest error of the
second's first block at a transcript with which coins alone end the first part from here: the
coins drawn here and that block are then one block. -/
noncomputable def Interaction.seqError [DecidableEq CoinType]
    {Claim First Middle Second Output : Type}
    (first : Interaction Message CoinType Coin Claim First Middle)
    (output : Claim → First → Middle)
    (second : Interaction Message CoinType Coin Middle Second Output)
    (former : Claim → Path Message CoinType Coin → ENNReal)
    (latter : Middle → Path Message CoinType Coin → ENNReal)
    (claim : Claim) (path : Path Message CoinType Coin) : ENNReal :=
  match (first.hearing claim).seam path with
  | some (_, heard, rest) => latter (output claim heard) rest
  | none => former claim path +
      ⨆ (heard : First) (coins : Path Message CoinType Coin)
        (_ : Path.messages coins = [] ∧
          (first.hearing claim).advance (path ++ coins) = some (.done heard)),
        if (second.hearing (output claim heard)).atCoin then latter (output claim heard) []
        else 0

/-- The predicate of the record of a sequence. A candidate of the first part holds up to the
seam, where the first's predicate holds; a candidate of the second holds past the seam, where
the first accepted with the claim of the second and the second's predicate holds on the rest
of the path. -/
def RoundByRound.seqHolds [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
    {Claim First Middle Second Output Witness MiddleWitness OutputWitness Former Latter : Type}
    {first : Interaction Message CoinType Coin Claim First Middle}
    {second : Interaction Message CoinType Coin Middle Second Output}
    {relationIn : Claim → Witness → Prop} {relationMiddle : Middle → MiddleWitness → Prop}
    {relationOut : Output → OutputWitness → Prop}
    {one : Backward Message CoinType Coin Claim Middle Witness MiddleWitness Former}
    {two : Backward Message CoinType Coin Middle Output MiddleWitness OutputWitness Latter}
    {former : Claim → Path Message CoinType Coin → ENNReal}
    {latter : Middle → Path Message CoinType Coin → ENNReal}
    (output : Claim → First → Middle)
    (sound : RoundByRound first relationIn relationMiddle one former)
    (later : RoundByRound second relationMiddle relationOut two latter)
    (claim : Claim) (path : Path Message CoinType Coin) : Former ⊕ Latter → Prop
  | .inl candidate => sound.holds claim path candidate ∧
      ∀ front heard rest, (first.hearing claim).seam path = some (front, heard, rest) → rest = []
  | .inr candidate => ∃ front heard rest,
      (first.hearing claim).seam path = some (front, heard, rest) ∧ rest ≠ [] ∧
        first.accepts claim heard (output claim heard) ∧
          later.holds (output claim heard) rest candidate

/-! ## Following a path through a seam -/

namespace Hearing

variable {Transcript Later : Type}

section Followed

variable [DecidableEq CoinType]

/-- The seam of a path is a prefix that the process follows to an end, with its transcript
and the rest of the path; there is at most one such prefix, since nothing follows an end. -/
theorem seam_eq_some {hearing : Hearing Message CoinType Coin Transcript}
    {path front rest : Path Message CoinType Coin} {transcript : Transcript} :
    hearing.seam path = some (front, transcript, rest) ↔
      path = front ++ rest ∧ hearing.advance front = some (.done transcript) := by
  induction hearing generalizing path front rest with
  | done t =>
    cases front with
    | nil => simp [seam, advance, eq_comm, and_comm]
    | cons step front => simp [seam, advance]
  | reject => cases front <;> simp [seam, advance]
  | hear next ih =>
    rcases path with _ | ⟨_ | ⟨type, value⟩, path⟩ <;>
      rcases front with _ | ⟨_ | ⟨type', value'⟩, front⟩ <;> simp [seam, advance, ih]
    constructor
    · rintro ⟨⟨same, found⟩, rfl⟩
      exact ⟨⟨rfl, same⟩, found⟩
    · rintro ⟨⟨rfl, same⟩, found⟩
      exact ⟨⟨same, found⟩, rfl⟩
  | coin type next ih =>
    rcases path with _ | ⟨_ | ⟨said, value⟩, path⟩ <;>
      rcases front with _ | ⟨_ | ⟨said', value'⟩, front⟩ <;> simp [seam, advance]
    by_cases same : said = type
    · subst same
      by_cases same' : said' = said
      · subst same'
        simp only [ih, heq_eq_eq, exists_const, true_and]
        constructor
        · rintro ⟨found, rfl⟩
          exact ⟨⟨rfl, found.1⟩, found.2⟩
        · rintro ⟨⟨rfl, found⟩, reached⟩
          exact ⟨⟨found, reached⟩, rfl⟩
      · simp [same']
        intro _ equal
        exact absurd equal.symm same'
    · simp [same]
      intro equal
      subst equal
      simp [same]

/-- The seam of a path followed by more steps: the same prefix and transcript, with the more
steps after the rest. -/
theorem seam_append {hearing : Hearing Message CoinType Coin Transcript}
    {path front rest : Path Message CoinType Coin} {transcript : Transcript}
    (found : hearing.seam path = some (front, transcript, rest))
    (more : Path Message CoinType Coin) :
    hearing.seam (path ++ more) = some (front, transcript, rest ++ more) := by
  obtain ⟨rfl, reached⟩ := seam_eq_some.mp found
  exact seam_eq_some.mpr ⟨List.append_assoc _ _ _, reached⟩

/-- A path that the process follows to an end is its own seam, with nothing after it. -/
theorem seam_of_advance {hearing : Hearing Message CoinType Coin Transcript}
    {path : Path Message CoinType Coin} {transcript : Transcript}
    (reached : hearing.advance path = some (.done transcript)) :
    hearing.seam path = some (path, transcript, []) :=
  seam_eq_some.mpr ⟨(List.append_nil _).symm, reached⟩

/-- A path that does not reach the end, followed by more steps to a process: where the longer
path reaches the end, it does so at its last step, and the process is that end. -/
theorem seam_of_seam_none {hearing : Hearing Message CoinType Coin Transcript}
    {path more front rest : Path Message CoinType Coin}
    {after : Hearing Message CoinType Coin Transcript} {transcript : Transcript}
    (none : hearing.seam path = none) (reached : hearing.advance (path ++ more) = some after)
    (found : hearing.seam (path ++ more) = some (front, transcript, rest)) :
    rest = [] ∧ after = .done transcript := by
  obtain ⟨joined, ended⟩ := seam_eq_some.mp found
  rcases List.append_eq_append_iff.mp joined with ⟨between, -, -⟩ | ⟨between, inside, -⟩
  · rw [joined, advance_append, ended] at reached
    rcases rest with _ | ⟨step, rest⟩
    · simp [advance] at reached
      exact ⟨rfl, reached.symm⟩
    · simp [advance] at reached
  · have := seam_eq_some.mpr ⟨inside, ended⟩
    rw [none] at this
    cases this

/-- A path that a process follows, followed in the process and then another from its
transcript. -/
theorem advance_bind_of_advance (hearing : Hearing Message CoinType Coin Transcript)
    (after : Transcript → Hearing Message CoinType Coin Later)
    {path : Path Message CoinType Coin} {reached : Hearing Message CoinType Coin Transcript}
    (found : hearing.advance path = some reached) :
    (hearing.bind after).advance path = some (reached.bind after) := by
  induction path generalizing hearing with
  | nil =>
    simp only [advance, Option.some.injEq] at found
    subst found
    simp [advance]
  | cons step path ih =>
    cases hearing <;> cases step <;> simp [advance, bind] at found ⊢
    · exact ih _ found
    · rename_i type next said value
      by_cases same : said = type
      · subst same
        simp at found ⊢
        exact ih _ found
      · simp [same] at found

/-- A path past the end of a process, followed in the process and then another from its
transcript: the rest of the path is followed in the other. -/
theorem advance_bind_of_seam (hearing : Hearing Message CoinType Coin Transcript)
    (after : Transcript → Hearing Message CoinType Coin Later)
    {path front rest : Path Message CoinType Coin} {transcript : Transcript}
    (found : hearing.seam path = some (front, transcript, rest)) :
    (hearing.bind after).advance path = (after transcript).advance rest := by
  obtain ⟨rfl, reached⟩ := seam_eq_some.mp found
  rw [advance_append, advance_bind_of_advance hearing after reached]
  rfl

/-- A path that does not reach the end of a process, followed in the process and then another
from its transcript: it is followed in the first process alone. -/
theorem advance_bind_of_seam_none (hearing : Hearing Message CoinType Coin Transcript)
    (after : Transcript → Hearing Message CoinType Coin Later)
    {path : Path Message CoinType Coin} (none : hearing.seam path = none) :
    (hearing.bind after).advance path = (hearing.advance path).map (·.bind after) := by
  induction hearing generalizing path with
  | done transcript => simp [seam] at none
  | reject => cases path <;> simp [advance, bind]
  | hear next ih =>
    rcases path with _ | ⟨_ | ⟨type, value⟩, path⟩ <;> simp [advance, bind]
    simp [seam] at none
    exact ih _ none
  | coin type next ih =>
    rcases path with _ | ⟨_ | ⟨said, value⟩, path⟩ <;> simp [advance, bind]
    by_cases same : said = type
    · subst same
      simp [seam] at none
      simp [ih _ none]
    · simp [same]

/-- A path followed in a process with its transcript through a function. -/
theorem advance_map (hearing : Hearing Message CoinType Coin Transcript)
    (change : Transcript → Later) (path : Path Message CoinType Coin) :
    (hearing.map change).advance path = (hearing.advance path).map (·.map change) := by
  induction hearing generalizing path with
  | done transcript => cases path <;> simp [advance, map]
  | reject => cases path <;> simp [advance, map]
  | hear next ih =>
    rcases path with _ | ⟨_ | ⟨type, value⟩, path⟩ <;> simp [advance, map, ih]
  | coin type next ih =>
    rcases path with _ | ⟨_ | ⟨said, value⟩, path⟩ <;> simp [advance, map]
    by_cases same : said = type
    · subst same
      simp [ih]
    · simp [same]

end Followed

/-- A process with its transcript through a function stands at a coin where the process
does. -/
@[simp] theorem atCoin_map (hearing : Hearing Message CoinType Coin Transcript)
    (change : Transcript → Later) : (hearing.map change).atCoin = hearing.atCoin := by
  cases hearing <;> rfl

/-! ## The coins of a block -/

section Blocks

variable [∀ type, SampleableType (Coin type)]

/-- The block of a process with its transcript through a function. -/
theorem block_map (hearing : Hearing Message CoinType Coin Transcript)
    (change : Transcript → Later) :
    (hearing.map change).block =
      (fun drawn => (drawn.1, drawn.2.map change)) <$> hearing.block := by
  induction hearing with
  | done _ => simp [map, block]
  | reject => simp [map, block]
  | hear _ _ => simp [map, block]
  | coin type next ih => simp [map, block, ih]

/-- The block of a process and then another from its transcript: the coins of the first's
block, and where they end it, the coins of the other's first block after them. -/
theorem block_bind (hearing : Hearing Message CoinType Coin Transcript)
    (after : Transcript → Hearing Message CoinType Coin Later) :
    (hearing.bind after).block = hearing.block >>= fun drawn =>
      (fun more => (drawn.1 ++ more.1, more.2)) <$> (drawn.2.bind after).block := by
  induction hearing with
  | done _ => simp [bind, block]
  | reject => simp [bind, block]
  | hear _ _ => simp [bind, block]
  | coin type next ih => simp [bind, block, ih]

/-- The coins of a block are coins alone, the process follows them to where the block leaves
it, and that is no coin. -/
theorem advance_of_mem_support_block [DecidableEq CoinType]
    {hearing : Hearing Message CoinType Coin Transcript}
    {drawn : Path Message CoinType Coin × Hearing Message CoinType Coin Transcript}
    (mem : drawn ∈ support hearing.block) :
    hearing.advance drawn.1 = some drawn.2 ∧ Path.messages drawn.1 = [] ∧
      drawn.2.atCoin = false := by
  induction hearing generalizing drawn with
  | done _ => simp [block] at mem; subst mem; simp [advance, atCoin]
  | reject => simp [block] at mem; subst mem; simp [advance, atCoin]
  | hear _ _ => simp [block] at mem; subst mem; simp [advance, atCoin]
  | coin type next ih =>
    simp only [block, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at mem
    obtain ⟨value, -, ⟨rest, after⟩, inner, rfl⟩ := mem
    obtain ⟨reached, coins, stops⟩ := ih value inner
    simp [advance, reached, coins, stops]

/-- A block drawn at a coin has a coin. -/
theorem ne_nil_of_mem_support_block {hearing : Hearing Message CoinType Coin Transcript}
    (coin : hearing.atCoin = true)
    {drawn : Path Message CoinType Coin × Hearing Message CoinType Coin Transcript}
    (mem : drawn ∈ support hearing.block) : drawn.1 ≠ [] := by
  cases hearing with
  | coin type next =>
    simp only [block, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at mem
    obtain ⟨value, -, ⟨rest, after⟩, -, rfl⟩ := mem
    simp
  | _ => simp [atCoin] at coin

end Blocks

/-! ## The number of blocks -/

mutual

/-- A bound on the number of blocks holds of any larger number. -/
theorem blocksAtMost_mono : (hearing : Hearing Message CoinType Coin Transcript) →
    {count more : Nat} → hearing.blocksAtMost count → count ≤ more → hearing.blocksAtMost more
  | .done _, _, _, _, _ => trivial
  | .reject, _, _, _, _ => trivial
  | .hear next, _, _, within, le => fun message =>
    blocksAtMost_mono (next message) (within message) le
  | .coin _ _, 0, _, within, _ => within.elim
  | .coin _ _, _ + 1, 0, _, le => absurd le (by omega)
  | .coin _ next, _ + 1, _ + 1, within, le => fun value =>
    blocksInside_mono (next value) (within value) (by omega)

/-- The same inside a block. -/
theorem blocksInside_mono : (hearing : Hearing Message CoinType Coin Transcript) →
    {count more : Nat} → hearing.blocksInside count → count ≤ more → hearing.blocksInside more
  | .done _, _, _, _, _ => trivial
  | .reject, _, _, _, _ => trivial
  | .hear next, _, _, within, le => fun message =>
    blocksAtMost_mono (next message) (within message) le
  | .coin _ next, _, _, within, le => fun value =>
    blocksInside_mono (next value) (within value) le

end

/-- A process of at most a number of blocks has at most that number inside a block that is
counted already. -/
theorem blocksInside_of_blocksAtMost : (hearing : Hearing Message CoinType Coin Transcript) →
    {count : Nat} → hearing.blocksAtMost count → hearing.blocksInside count
  | .done _, _, _ => trivial
  | .reject, _, _ => trivial
  | .hear _, _, within => within
  | .coin _ _, 0, within => within.elim
  | .coin _ next, _ + 1, within => fun value =>
    blocksInside_mono (next value) (within value) (Nat.le_succ _)

mutual

/-- A process with its transcript through a function has the blocks of the process. -/
theorem blocksAtMost_map (change : Transcript → Later) :
    (hearing : Hearing Message CoinType Coin Transcript) → {count : Nat} →
    hearing.blocksAtMost count → (hearing.map change).blocksAtMost count
  | .done _, _, _ => trivial
  | .reject, _, _ => trivial
  | .hear next, _, within => fun message =>
    blocksAtMost_map change (next message) (within message)
  | .coin _ _, 0, within => within.elim
  | .coin _ next, _ + 1, within => fun value =>
    blocksInside_map change (next value) (within value)

/-- The same inside a block. -/
theorem blocksInside_map (change : Transcript → Later) :
    (hearing : Hearing Message CoinType Coin Transcript) → {count : Nat} →
    hearing.blocksInside count → (hearing.map change).blocksInside count
  | .done _, _, _ => trivial
  | .reject, _, _ => trivial
  | .hear next, _, within => fun message =>
    blocksAtMost_map change (next message) (within message)
  | .coin _ next, _, within => fun value =>
    blocksInside_map change (next value) (within value)

end

mutual

/-- A process and then another from its transcript has at most the blocks of the two
together; where the first ends inside a block and the other starts on a coin, the two blocks
are one. -/
theorem blocksAtMost_bind {after : Transcript → Hearing Message CoinType Coin Later}
    {later : Nat} (each : ∀ transcript, (after transcript).blocksAtMost later) :
    (hearing : Hearing Message CoinType Coin Transcript) → {count : Nat} →
    hearing.blocksAtMost count → (hearing.bind after).blocksAtMost (later + count)
  | .done transcript, _, _ =>
    blocksAtMost_mono (after transcript) (each transcript) (Nat.le_add_right _ _)
  | .reject, _, _ => trivial
  | .hear next, _, within => fun message =>
    blocksAtMost_bind each (next message) (within message)
  | .coin _ _, 0, within => within.elim
  | .coin _ next, _ + 1, within => fun value =>
    blocksInside_bind each (next value) (within value)

/-- The same inside a block. -/
theorem blocksInside_bind {after : Transcript → Hearing Message CoinType Coin Later}
    {later : Nat} (each : ∀ transcript, (after transcript).blocksAtMost later) :
    (hearing : Hearing Message CoinType Coin Transcript) → {count : Nat} →
    hearing.blocksInside count → (hearing.bind after).blocksInside (later + count)
  | .done transcript, _, _ => blocksInside_mono (after transcript)
      (blocksInside_of_blocksAtMost (after transcript) (each transcript)) (Nat.le_add_right _ _)
  | .reject, _, _ => trivial
  | .hear next, _, within => fun message =>
    blocksAtMost_bind each (next message) (within message)
  | .coin _ next, _, within => fun value =>
    blocksInside_bind each (next value) (within value)

end

end Hearing

/-! ## The backward maps of a sequence -/

section Maps

variable [DecidableEq CoinType]
  {Claim First Middle Second Output Witness MiddleWitness OutputWitness Former Latter : Type}
  (first : Interaction Message CoinType Coin Claim First Middle)
  (output : Claim → First → Middle)
  (one : Backward Message CoinType Coin Claim Middle Witness MiddleWitness Former)
  (two : Backward Message CoinType Coin Middle Output MiddleWitness OutputWitness Latter)

/-- A candidate of the first part goes back by the first's maps. -/
theorem Backward.seq_along_inl (claim : Claim) (before segment : Path Message CoinType Coin)
    (candidate : Former) :
    (Backward.seq first output one two).along claim before segment (.inl candidate) =
      (one.along claim before segment candidate).map .inl := by
  induction segment generalizing before with
  | nil => rfl
  | cons step segment ih =>
    simp only [Backward.along, ih]
    cases one.along claim (before ++ [step]) segment candidate <;> rfl

/-- A candidate of the second part, past the first step of the second part, goes back one
step by the second's map. -/
theorem Backward.seq_step_past {claim : Claim} {path front rest : Path Message CoinType Coin}
    {heard : First} (found : (first.hearing claim).seam path = some (front, heard, rest))
    (nonempty : rest ≠ []) (step : Path.Step Message CoinType Coin) (candidate : Latter) :
    (Backward.seq first output one two).step claim path step (.inr candidate) =
      (two.step (output claim heard) rest step candidate).map .inr := by
  obtain ⟨head, tail, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  simp [Backward.seq, found]

/-- A candidate of the second part, over the first step of the second part, goes to the
first part. -/
theorem Backward.seq_step_seam {claim : Claim} {path front : Path Message CoinType Coin}
    {heard : First} (found : (first.hearing claim).seam path = some (front, heard, []))
    (step : Path.Step Message CoinType Coin) (candidate : Latter) :
    (Backward.seq first output one two).step claim path step (.inr candidate) =
      (((two.step (output claim heard) [] step candidate).bind
        (two.first (output claim heard))).bind (one.last claim front (output claim heard))).map
          .inl := by
  simp [Backward.seq, found]

/-- At an end past the first step of the second part, a candidate of the second. -/
theorem Backward.seq_last_past {claim : Claim} {path front rest : Path Message CoinType Coin}
    {heard : First} (found : (first.hearing claim).seam path = some (front, heard, rest))
    (nonempty : rest ≠ []) (result : Output) (witness : OutputWitness) :
    (Backward.seq first output one two).last claim path result witness =
      (two.last (output claim heard) rest result witness).map .inr := by
  obtain ⟨head, tail, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  simp [Backward.seq, found]

/-- At an end at the seam, where the second part hears nothing, a candidate of the first. -/
theorem Backward.seq_last_seam {claim : Claim} {path front : Path Message CoinType Coin}
    {heard : First} (found : (first.hearing claim).seam path = some (front, heard, []))
    (result : Output) (witness : OutputWitness) :
    (Backward.seq first output one two).last claim path result witness =
      (((two.last (output claim heard) [] result witness).bind
        (two.first (output claim heard))).bind (one.last claim front (output claim heard))).map
          .inl := by
  simp [Backward.seq, found]

/-- A candidate of the second part along a segment past the first step of the second part
goes back by the second's maps. -/
theorem Backward.seq_along_past {claim : Claim} {front : Path Message CoinType Coin}
    {heard : First} (segment : Path Message CoinType Coin) :
    ∀ {path rest : Path Message CoinType Coin},
    (first.hearing claim).seam path = some (front, heard, rest) → rest ≠ [] →
    ∀ candidate : Latter,
    (Backward.seq first output one two).along claim path segment (.inr candidate) =
      (two.along (output claim heard) rest segment candidate).map .inr := by
  induction segment with
  | nil => intros; rfl
  | cons step segment ih =>
    intro path rest found nonempty candidate
    simp only [Backward.along]
    rw [ih (Hearing.seam_append found [step]) (by simp)]
    cases two.along (output claim heard) (rest ++ [step]) segment candidate with
    | none => rfl
    | some later =>
      simp only [Option.map_some, Option.bind_some]
      exact Backward.seq_step_past first output one two found nonempty step later

/-- A candidate of the second part along the second part from its start goes back by the
second's maps, to a witness of the second's claim, and to the first part. -/
theorem Backward.seq_along_seam {claim : Claim} {path front : Path Message CoinType Coin}
    {heard : First} (found : (first.hearing claim).seam path = some (front, heard, []))
    (step : Path.Step Message CoinType Coin) (segment : Path Message CoinType Coin)
    (candidate : Latter) :
    (Backward.seq first output one two).along claim path (step :: segment) (.inr candidate) =
      (((two.along (output claim heard) [] (step :: segment) candidate).bind
        (two.first (output claim heard))).bind (one.last claim front (output claim heard))).map
          .inl := by
  simp only [Backward.along]
  rw [Backward.seq_along_past first output one two segment (Hearing.seam_append found [step])
    (by simp)]
  cases two.along (output claim heard) ([] ++ [step]) segment candidate with
  | none => rfl
  | some later =>
    simp only [Option.map_some, Option.bind_some]
    exact Backward.seq_step_seam first output one two found step later

variable {first output} {second : Interaction Message CoinType Coin Middle Second Output}

/-- Where the hearing process of a sequence stands after a path that does not reach the end
of the first part: the first's, followed by the second. -/
theorem Interaction.seq_advance_inside {claim : Claim} {path : Path Message CoinType Coin}
    (none : (first.hearing claim).seam path = none) :
    ((first.seq output second).hearing claim).advance path =
      ((first.hearing claim).advance path).map fun hearing => hearing.bind fun heard =>
        (second.hearing (output claim heard)).map fun later => (heard, later) :=
  Hearing.advance_bind_of_seam_none _ _ none

/-- Where the hearing process of a sequence stands after a path past the end of the first
part: the second's after the rest of the path, with the first's transcript kept. -/
theorem Interaction.seq_advance_past {claim : Claim}
    {path front rest : Path Message CoinType Coin} {heard : First}
    (found : (first.hearing claim).seam path = some (front, heard, rest)) :
    ((first.seq output second).hearing claim).advance path =
      ((second.hearing (output claim heard)).advance rest).map
        (·.map fun later => (heard, later)) := by
  rw [Interaction.seq, Hearing.advance_bind_of_seam _ _ found, Hearing.advance_map]

end Maps

/-! ## The record of a sequence -/

section Record

variable [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
  {Claim First Middle Second Output Witness MiddleWitness OutputWitness Former Latter : Type}
  {first : Interaction Message CoinType Coin Claim First Middle}
  {output : Claim → First → Middle}
  {second : Interaction Message CoinType Coin Middle Second Output}
  {relationIn : Claim → Witness → Prop} {relationMiddle : Middle → MiddleWitness → Prop}
  {relationOut : Output → OutputWitness → Prop}
  {one : Backward Message CoinType Coin Claim Middle Witness MiddleWitness Former}
  {two : Backward Message CoinType Coin Middle Output MiddleWitness OutputWitness Latter}
  {former : Claim → Path Message CoinType Coin → ENNReal}
  {latter : Middle → Path Message CoinType Coin → ENNReal}
  (sound : RoundByRound first relationIn relationMiddle one former)
  (later : RoundByRound second relationMiddle relationOut two latter)

/-- A candidate of the second part at the empty path of the second, where its predicate holds
and the first accepted with the second's claim: the second's map at the empty path and the
first's map at its end give a candidate of the first part, at which the predicate of the
whole holds at the seam. -/
theorem RoundByRound.seq_back_seam {claim : Claim} {path : Path Message CoinType Coin}
    {heard : First} (found : (first.hearing claim).seam path = some (path, heard, []))
    (accepted : first.accepts claim heard (output claim heard)) {candidate : Latter}
    (held : later.holds (output claim heard) [] candidate) :
    ∃ former, ((two.first (output claim heard) candidate).bind
        (one.last claim path (output claim heard))) = some former ∧
      sound.seqHolds output later claim path (.inl former) := by
  obtain ⟨witness, taken, related⟩ := later.start _ candidate held
  obtain ⟨former, last, holds⟩ :=
    sound.finish claim path heard _ witness (Hearing.seam_eq_some.mp found).2 accepted related
  refine ⟨former, by simp [taken, last], holds, fun front heard' rest again => ?_⟩
  rw [found] at again
  cases again
  rfl

/-- The law of the empty path of the record of a sequence: the first's. -/
theorem RoundByRound.seq_start : ∀ claim candidate,
    sound.seqHolds output later claim [] candidate →
    ∃ witness, (Backward.seq first output one two).first claim candidate = some witness ∧
      relationIn claim witness
  | claim, .inl candidate, held => sound.start claim candidate held.1
  | _, .inr _, ⟨_, _, _, found, nonempty, _⟩ =>
    absurd (List.append_eq_nil_iff.mp (Hearing.seam_eq_some.mp found).1.symm).2 nonempty

/-- The law of a heard value of the record of a sequence. -/
theorem RoundByRound.seq_heard : ∀ claim path message candidate,
    sound.seqHolds output later claim (path ++ [.heard message]) candidate →
    ∃ before, (Backward.seq first output one two).step claim path (.heard message) candidate =
      some before ∧ sound.seqHolds output later claim path before
  | claim, path, message, .inl candidate, ⟨held, upTo⟩ => by
    obtain ⟨before, step, holds⟩ := sound.heard claim path message candidate held
    refine ⟨.inl before, by simp [Backward.seq, step], holds, fun front heard rest found => ?_⟩
    have := upTo _ _ _ (Hearing.seam_append found [.heard message])
    simp at this
  | claim, path, message, .inr candidate,
      ⟨front, heard, rest', found, nonempty, accepted, held⟩ => by
    obtain ⟨joined, reached⟩ := Hearing.seam_eq_some.mp found
    obtain ⟨rest, last, rfl⟩ : ∃ rest last, rest' = rest ++ [last] := by
      rcases List.eq_nil_or_concat rest' with empty | ⟨rest, last, rfl⟩
      · exact absurd empty nonempty
      · exact ⟨rest, last, List.concat_eq_append ..⟩
    rw [← List.append_assoc] at joined
    obtain ⟨rfl, same⟩ := List.append_inj' joined rfl
    cases same
    have before : (first.hearing claim).seam (front ++ rest) = some (front, heard, rest) :=
      Hearing.seam_eq_some.mpr ⟨rfl, reached⟩
    rcases rest with _ | ⟨head, tail⟩
    · obtain ⟨back, step, holds⟩ := later.heard _ [] message candidate held
      obtain ⟨former, taken, holds'⟩ :=
        sound.seq_back_seam later (by simpa using before) accepted holds
      refine ⟨.inl former, ?_, by simpa using holds'⟩
      rw [Backward.seq_step_seam first output one two before]
      simp [step, taken]
    · obtain ⟨back, step, holds⟩ := later.heard _ _ message candidate held
      refine ⟨.inr back, ?_, front, heard, _, before, by simp, accepted, holds⟩
      rw [Backward.seq_step_past first output one two before (by simp)]
      simp [step]

/-- The law of the end of the record of a sequence. -/
theorem RoundByRound.seq_finish : ∀ claim path transcript result witness,
    ((first.seq output second).hearing claim).advance path = some (.done transcript) →
    (first.seq output second).accepts claim transcript result → relationOut result witness →
    ∃ candidate, (Backward.seq first output one two).last claim path result witness =
      some candidate ∧ sound.seqHolds output later claim path candidate := by
  intro claim path transcript result witness reached accepted related
  cases found : (first.hearing claim).seam path with
  | none =>
    rw [Interaction.seq_advance_inside found] at reached
    obtain ⟨inside, there, ended⟩ := Option.map_eq_some_iff.mp reached
    cases inside with
    | done heard => simp [Hearing.seam_of_advance there] at found
    | reject => cases ended
    | hear _ => cases ended
    | coin _ _ => cases ended
  | some seam =>
    obtain ⟨front, heard, rest⟩ := seam
    rw [Interaction.seq_advance_past found] at reached
    obtain ⟨inside, there, ended⟩ := Option.map_eq_some_iff.mp reached
    cases inside with
    | done ending =>
      cases ended
      obtain ⟨firstAccepts, secondAccepts⟩ := accepted
      obtain ⟨joined, _⟩ := Hearing.seam_eq_some.mp found
      rcases rest with _ | ⟨head, tail⟩
      · obtain ⟨back, last, holds⟩ :=
          later.finish _ [] ending result witness there secondAccepts related
        rw [List.append_nil] at joined
        subst joined
        obtain ⟨former, taken, holds'⟩ := sound.seq_back_seam later found firstAccepts holds
        refine ⟨.inl former, ?_, holds'⟩
        rw [Backward.seq_last_seam first output one two found]
        simp [last, taken]
      · obtain ⟨back, last, holds⟩ :=
          later.finish _ _ ending result witness there secondAccepts related
        refine ⟨.inr back, ?_, front, heard, _, found, by simp, firstAccepts, holds⟩
        rw [Backward.seq_last_past first output one two found (by simp)]
        simp [last]
    | reject => cases ended
    | hear _ => cases ended
    | coin _ _ => cases ended

/-- The law of a block of the record of a sequence. Past the seam the block is the second's.
Inside the first part, the predicate of the whole holds after the block and not before it
only where the first's does so on the coins of the first part, or the coins end the first
part and the second's does so on the coins of its first block. -/
theorem RoundByRound.seq_bound : ∀ claim path hearing,
    ((first.seq output second).hearing claim).advance path = some hearing →
    hearing.atCoin = true →
    Pr{let drawn ← hearing.block}[
      ∃ candidate, sound.seqHolds output later claim (path ++ drawn.1) candidate ∧
        ¬ ∃ before, (Backward.seq first output one two).along claim path drawn.1 candidate =
          some before ∧ sound.seqHolds output later claim path before] ≤
      first.seqError output second former latter claim path := by
  intro claim path hearing reached coin
  cases found : (first.hearing claim).seam path with
  | some seam =>
    obtain ⟨front, heard, rest⟩ := seam
    rw [Interaction.seq_advance_past found] at reached
    obtain ⟨inside, there, rfl⟩ := Option.map_eq_some_iff.mp reached
    rw [Hearing.atCoin_map] at coin
    have error : first.seqError output second former latter claim path =
        latter (output claim heard) rest := by
      simp [Interaction.seqError, found]
    rw [error, Hearing.block_map, prEvent_map]
    refine le_trans (prEvent_mono_of_support _ _ _ fun drawn mem event => ?_)
      (later.bound _ rest inside there coin)
    obtain ⟨candidate, held, lost⟩ := event
    have nonempty := Hearing.ne_nil_of_mem_support_block coin mem
    have extended := Hearing.seam_append found drawn.1
    cases candidate with
    | inl candidate => exact absurd (held.2 _ _ _ extended) (by simp [nonempty])
    | inr candidate =>
      obtain ⟨front', heard', rest', again, -, accepted, holds⟩ := held
      rw [extended] at again
      cases again
      refine ⟨candidate, holds, fun ⟨before, along, kept⟩ => lost ?_⟩
      rcases rest with _ | ⟨head, tail⟩
      · obtain ⟨step, segment, split⟩ := List.exists_cons_of_ne_nil nonempty
        have joined := (Hearing.seam_eq_some.mp found).1
        rw [List.append_nil] at joined
        subst joined
        obtain ⟨former, taken, kept'⟩ := sound.seq_back_seam later found accepted kept
        refine ⟨.inl former, ?_, kept'⟩
        rw [split, Backward.seq_along_seam first output one two found, ← split]
        simp [along, taken]
      · refine ⟨.inr before, ?_, front, heard, _, found, by simp, accepted, kept⟩
        rw [Backward.seq_along_past first output one two _ found (by simp)]
        simp [along]
  | none =>
    rw [Interaction.seq_advance_inside found] at reached
    obtain ⟨inside, there, rfl⟩ := Option.map_eq_some_iff.mp reached
    have atCoin : inside.atCoin = true := by
      cases inside with
      | done heard => simp [Hearing.seam_of_advance there] at found
      | coin _ _ => rfl
      | reject => simp [Hearing.bind, Hearing.atCoin] at coin
      | hear _ => simp [Hearing.bind, Hearing.atCoin] at coin
    have error : first.seqError output second former latter claim path = former claim path +
        ⨆ (heard : First) (coins : Path Message CoinType Coin)
          (_ : Path.messages coins = [] ∧
            (first.hearing claim).advance (path ++ coins) = some (.done heard)),
          if (second.hearing (output claim heard)).atCoin then latter (output claim heard) []
          else 0 := by
      simp only [Interaction.seqError, found]
    rw [error, Hearing.block_bind]
    refine le_trans (prEvent_bind_le_prEvent_add_of_support _ _
      (fun drawn => ∃ candidate, sound.holds claim (path ++ drawn.1) candidate ∧
        ¬ ∃ before, one.along claim path drawn.1 candidate = some before ∧
          sound.holds claim path before) _ ?_)
      (add_le_add (sound.bound claim path inside there atCoin) le_rfl)
    rintro ⟨coins, ending⟩ mem notFirst
    obtain ⟨reachedDrawn, coinsOnly, stopped⟩ := Hearing.advance_of_mem_support_block mem
    have advanced : (first.hearing claim).advance (path ++ coins) = some ending := by
      rw [Hearing.advance_append, there]
      exact reachedDrawn
    have alone : ∀ candidate, sound.seqHolds output later claim (path ++ coins) candidate →
        ∃ before, (Backward.seq first output one two).along claim path coins candidate =
          some before ∧ sound.seqHolds output later claim path before := by
      rintro (candidate | candidate) held
      · by_contra lost
        exact notFirst ⟨candidate, held.1, fun ⟨before, along, kept⟩ => lost
          ⟨.inl before, by simp [Backward.seq_along_inl, along], kept,
            fun _ _ _ again => by simp [found] at again⟩⟩
      · obtain ⟨front, heard, rest, again, nonempty, -⟩ := held
        exact absurd (Hearing.seam_of_seam_none found advanced again).1 nonempty
    have empty : ∀ more : Path Message CoinType Coin × Hearing Message CoinType Coin
        (First × Second), more.1 = [] →
        ¬ ∃ candidate, sound.seqHolds output later claim (path ++ (coins ++ more.1)) candidate ∧
          ¬ ∃ before, (Backward.seq first output one two).along claim path (coins ++ more.1)
            candidate = some before ∧ sound.seqHolds output later claim path before := by
      rintro more nothing ⟨candidate, held, lost⟩
      rw [nothing, List.append_nil] at held lost
      exact lost (alone candidate held)
    rw [prEvent_map]
    cases ending with
    | done heard =>
      simp only [Hearing.bind]
      rw [Hearing.block_map, prEvent_map]
      by_cases secondCoin : (second.hearing (output claim heard)).atCoin = true
      · have charged : latter (output claim heard) [] ≤
            ⨆ (heard : First) (coins : Path Message CoinType Coin)
              (_ : Path.messages coins = [] ∧
                (first.hearing claim).advance (path ++ coins) = some (.done heard)),
              if (second.hearing (output claim heard)).atCoin then
                latter (output claim heard) [] else 0 :=
          le_iSup_of_le heard (le_iSup_of_le coins
            (le_iSup_of_le ⟨coinsOnly, advanced⟩ (by simp [secondCoin])))
        refine le_trans ?_ charged
        refine le_trans (prEvent_mono_of_support _ _ _ fun more memMore event => ?_)
          (later.bound _ [] _ (by simp [Hearing.advance]) secondCoin)
        obtain ⟨candidate, held, lost⟩ := event
        have nonempty := Hearing.ne_nil_of_mem_support_block secondCoin memMore
        have atEnd := Hearing.seam_of_advance advanced
        have extended := Hearing.seam_append atEnd more.1
        rw [List.append_assoc] at extended
        cases candidate with
        | inl candidate => exact absurd (held.2 _ _ _ extended) (by simpa using nonempty)
        | inr candidate =>
          obtain ⟨front', heard', rest', again, -, accepted, holds⟩ := held
          rw [extended] at again
          cases again
          refine ⟨candidate, holds, fun ⟨before, along, kept⟩ => lost ?_⟩
          obtain ⟨former, taken, kept'⟩ := sound.seq_back_seam later atEnd accepted kept
          obtain ⟨earlier, alongFirst, keptFirst⟩ :
              ∃ earlier, one.along claim path coins former = some earlier ∧
                sound.holds claim path earlier := by
            by_contra lost'
            exact notFirst ⟨former, kept'.1, lost'⟩
          obtain ⟨step, segment, split⟩ := List.exists_cons_of_ne_nil nonempty
          refine ⟨.inl earlier, ?_, keptFirst, fun _ _ _ again => by simp [found] at again⟩
          rw [Backward.along_append, split, Backward.seq_along_seam first output one two atEnd,
            ← split]
          simp [along, taken, Backward.seq_along_inl, alongFirst]
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _
          fun more memMore => empty _ ?_) zero_le
        cases h : second.hearing (output claim heard) <;>
          simp_all [Hearing.atCoin, Hearing.block]
    | reject =>
      refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _
        fun more memMore => empty _ ?_) zero_le
      simp_all [Hearing.bind, Hearing.block]
    | hear _ =>
      refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _
        fun more memMore => empty _ ?_) zero_le
      simp_all [Hearing.bind, Hearing.block]
    | coin _ _ => simp [Hearing.atCoin] at stopped

variable (output) in
/-- The record of a sequence from the records of its parts, which meet at one relation: the
first's output relation is the second's input relation. -/
def RoundByRound.seq :
    RoundByRound (first.seq output second) relationIn relationOut
      (Backward.seq first output one two) (first.seqError output second former latter) where
  holds := sound.seqHolds output later
  start := sound.seq_start later
  heard := sound.seq_heard later
  finish := sound.seq_finish later
  bound := sound.seq_bound later

end Record

/-! ## Bounds of a sequence -/

/-- The error of a position of a sequence is at most the sum of bounds on the errors of the
parts, which the bound of state restoration asks of a record. -/
theorem Interaction.seqError_le [DecidableEq CoinType] {Claim First Middle Second Output : Type}
    {first : Interaction Message CoinType Coin Claim First Middle}
    {output : Claim → First → Middle}
    {second : Interaction Message CoinType Coin Middle Second Output}
    {former : Claim → Path Message CoinType Coin → ENNReal}
    {latter : Middle → Path Message CoinType Coin → ENNReal} {formerLargest latterLargest : ENNReal}
    (formerBelow : ∀ claim path, former claim path ≤ formerLargest)
    (latterBelow : ∀ claim path, latter claim path ≤ latterLargest)
    (claim : Claim) (path : Path Message CoinType Coin) :
    first.seqError output second former latter claim path ≤ formerLargest + latterLargest := by
  unfold Interaction.seqError
  split
  · exact le_add_left (latterBelow _ _)
  · refine add_le_add (formerBelow _ _) (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_)
    split
    · exact latterBelow _ _
    · exact zero_le

/-- One bound of the errors of both parts bounds the error of a position of their sequence, where
the second part never starts at a coin: a position is then charged the error of its own part
alone. -/
theorem Interaction.seqError_le_of_start [DecidableEq CoinType]
    {Claim First Middle Second Output : Type}
    {first : Interaction Message CoinType Coin Claim First Middle}
    {output : Claim → First → Middle}
    {second : Interaction Message CoinType Coin Middle Second Output}
    {former : Claim → Path Message CoinType Coin → ENNReal}
    {latter : Middle → Path Message CoinType Coin → ENNReal} {largest : ENNReal}
    (formerBelow : ∀ claim path, former claim path ≤ largest)
    (latterBelow : ∀ claim path, latter claim path ≤ largest)
    (start : ∀ claim, (second.hearing claim).atCoin = false)
    (claim : Claim) (path : Path Message CoinType Coin) :
    first.seqError output second former latter claim path ≤ largest := by
  unfold Interaction.seqError
  split
  · exact latterBelow _ _
  · refine le_of_le_of_eq (add_le_add (formerBelow claim path)
      (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_)) (add_zero _)
    rw [start]
    exact le_rfl

/-- A run of a sequence has at most the blocks of a run of each part together. -/
theorem Interaction.seq_blocksAtMost {Claim First Middle Second Output : Type}
    {first : Interaction Message CoinType Coin Claim First Middle}
    {output : Claim → First → Middle}
    {second : Interaction Message CoinType Coin Middle Second Output} {former latter : Nat}
    (firstAtMost : ∀ claim, (first.hearing claim).blocksAtMost former)
    (secondAtMost : ∀ claim, (second.hearing claim).blocksAtMost latter) (claim : Claim) :
    ((first.seq output second).hearing claim).blocksAtMost (former + latter) := by
  rw [Nat.add_comm]
  exact Hearing.blocksAtMost_bind
    (fun heard => Hearing.blocksAtMost_map _ _ (secondAtMost (output claim heard)))
    _ (firstAtMost claim)

end

end Demonstrandum
