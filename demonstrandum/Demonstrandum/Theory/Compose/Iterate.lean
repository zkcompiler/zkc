module

public import Demonstrandum.Theory.Compose.Seq

/-!
# Rounds of a body: the iteration

A loop of calls of one protocol, where the claim of each call is the output of the call
before it, is the iteration of the protocol's interaction: no round is the interaction that
hears nothing and accepts its claim as its output, and one round more is the body in sequence
(`Interaction.seq`) with the rounds after it, at the claim that the body's output function reads
off the round. Each round has its index, so the body may differ from round to round, as a body
heard at the index of its round does.

The transcript of rounds is the transcript of the first round with the transcripts of the
rest (`Rounds`), which a list of them reads back (`Rounds.ofList_toList`). A transcript of
other shape, such as the sequence that a description binds, is the same interaction through a
function of transcripts with a left inverse (`Interaction.throughTranscript`), which agrees with
it, so every record carries over (`Interaction.throughTranscript_inside` in
`Demonstrandum.Theory.Compose.Inside`): the paths do not change.

The backward maps, the error and the record of the rounds are those of the sequence, round by
round, from the record of each round, which meet at the relations of the rounds: round `round`
reduces a claim of relation `round` to one of relation `round + 1`. A block that ends one round
and starts the next is one block, charged with both errors as the sequence charges it. The
error of a position is at most the number of rounds times the largest error of a round
(`Interaction.iterateError_le`), and a run has at most the number of rounds times the blocks of
a round (`Interaction.iterate_blocksAtMost`). The output that the rounds accept is the one that
the output functions give round by round (`Interaction.iterate_accepts`); where a step of each
round gives the output that it accepts, it is the fold of the steps (`Interaction.iterate_accepts_fold`).
Where each round's hearing turns only on a part of its claim that the output functions keep, the
rounds' hearing is the rounds' hearings at that part in turn (`Interaction.iterate_hearing_by`).
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type}

/-! ## No round -/

/-- The interaction of no round: it hears nothing and accepts its claim as its output. -/
def Interaction.identity {Claim : Type} : Interaction Message CoinType Coin Claim Unit Claim where
  hearing _ := .done ()
  accepts claim _ result := result = claim

/-- The backward maps of no round: a witness is its own candidate. -/
def Backward.identity {Claim Witness : Type} :
    Backward Message CoinType Coin Claim Claim Witness Witness Witness where
  step _ _ _ _ := none
  first _ witness := some witness
  last _ _ _ witness := some witness

/-- The record of no round, at one relation, with no error. -/
def RoundByRound.identity [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
    {Claim Witness : Type} (relation : Claim → Witness → Prop) :
    RoundByRound (Interaction.identity (Message := Message) (Coin := Coin)) relation relation
      Backward.identity (fun _ _ => 0) where
  holds claim path witness := path = [] ∧ relation claim witness
  start _ witness held := ⟨witness, rfl, held.2⟩
  heard _ _ _ _ held := by simp at held
  finish claim path _ result witness reached accepted related := by
    cases path with
    | nil =>
      refine ⟨witness, rfl, rfl, ?_⟩
      have same : result = claim := accepted
      exact same ▸ related
    | cons _ _ => simp [Interaction.identity, Hearing.advance] at reached
  bound _ path hearing reached atCoin := by
    cases path with
    | nil =>
      simp only [Interaction.identity, Hearing.advance, Option.some.injEq] at reached
      subst reached
      simp [Hearing.atCoin] at atCoin
    | cons _ _ => simp [Interaction.identity, Hearing.advance] at reached

/-! ## The rounds -/

/-- The transcripts of a number of rounds: the first round's, then the rest's. -/
def Rounds (Transcript : Type) : Nat → Type
  | 0 => Unit
  | rounds + 1 => Transcript × Rounds Transcript rounds

/-- The transcripts of rounds as a list, the first round's first. -/
def Rounds.toList {Transcript : Type} :
    (rounds : Nat) → Rounds Transcript rounds → List Transcript
  | 0, _ => []
  | rounds + 1, transcript => transcript.1 :: Rounds.toList rounds transcript.2

/-- The transcripts of rounds from a list: its items in order, and a default past its end. -/
def Rounds.ofList {Transcript : Type} [Inhabited Transcript] :
    (rounds : Nat) → List Transcript → Rounds Transcript rounds
  | 0, _ => ()
  | rounds + 1, items => (items.headD default, Rounds.ofList rounds items.tail)

/-- The list of transcripts of rounds reads back as the transcripts. -/
theorem Rounds.ofList_toList {Transcript : Type} [Inhabited Transcript] :
    (rounds : Nat) → (transcript : Rounds Transcript rounds) →
      Rounds.ofList rounds (Rounds.toList rounds transcript) = transcript
  | 0, () => rfl
  | rounds + 1, (first, rest) => by
    simp only [Rounds.toList, Rounds.ofList, List.headD_cons, List.tail_cons,
      Rounds.ofList_toList rounds rest]
    rfl

/-- The list of transcripts of rounds has one per round. -/
theorem Rounds.length_toList {Transcript : Type} :
    (rounds : Nat) → (transcript : Rounds Transcript rounds) →
      (Rounds.toList rounds transcript).length = rounds
  | 0, () => rfl
  | rounds + 1, (_, rest) => congrArg (· + 1) (Rounds.length_toList rounds rest)

/-- The transcripts of rounds, each through a function. -/
def Rounds.map {Transcript Later : Type} (change : Transcript → Later) :
    (rounds : Nat) → Rounds Transcript rounds → Rounds Later rounds
  | 0, _ => ()
  | rounds + 1, transcript => (change transcript.1, Rounds.map change rounds transcript.2)

/-- The list of transcripts of rounds through a function is the list through it. -/
theorem Rounds.toList_map {Transcript Later : Type} (change : Transcript → Later) :
    (rounds : Nat) → (transcript : Rounds Transcript rounds) →
      Rounds.toList rounds (Rounds.map change rounds transcript) =
        (Rounds.toList rounds transcript).map change
  | 0, _ => rfl
  | rounds + 1, transcript => congrArg (change transcript.1 :: ·)
    (Rounds.toList_map change rounds transcript.2)

/-- The candidate witnesses of a number of rounds from the round `first`: one of the first
round or one of the rest, and a witness after the last round. -/
def RoundsCandidate (Candidate : Nat → Type) (Witness : Type) : (rounds first : Nat) → Type
  | 0, _ => Witness
  | rounds + 1, first => Candidate first ⊕ RoundsCandidate Candidate Witness rounds (first + 1)

/-- The index of the round after a number of rounds from a first one, by the recursion of the
rounds, so that it unfolds with them; it is their sum (`roundAfter_eq`). -/
def roundAfter (first : Nat) : Nat → Nat
  | 0 => first
  | rounds + 1 => roundAfter (first + 1) rounds

theorem roundAfter_eq (first rounds : Nat) : roundAfter first rounds = first + rounds := by
  induction rounds generalizing first with
  | zero => rfl
  | succ rounds ih => rw [roundAfter, ih]; omega

variable {Claim Transcript : Type}

/-- **Rounds of a body** from the round `first`: none is the identity, and one more is the
body at its index in sequence with the rest, at the claim that the round's output function
reads off its claim and transcript. -/
def Interaction.iterate (body : Nat → Interaction Message CoinType Coin Claim Transcript Claim)
    (output : Nat → Claim → Transcript → Claim) :
    (rounds first : Nat) →
      Interaction Message CoinType Coin Claim (Rounds Transcript rounds) Claim
  | 0, _ => Interaction.identity
  | rounds + 1, first =>
    (body first).seq (output first) (Interaction.iterate body output rounds (first + 1))

/-- The output of rounds: each round's output function in turn. -/
def Interaction.iterateOutput (output : Nat → Claim → Transcript → Claim) :
    (rounds first : Nat) → Claim → Rounds Transcript rounds → Claim
  | 0, _, claim, _ => claim
  | rounds + 1, first, claim, transcript =>
    Interaction.iterateOutput output rounds (first + 1) (output first claim transcript.1)
      transcript.2

/-- The rounds accept at most the output that the rounds' output functions give. -/
theorem Interaction.iterate_accepts
    (body : Nat → Interaction Message CoinType Coin Claim Transcript Claim)
    (output : Nat → Claim → Transcript → Claim) :
    (rounds first : Nat) → (claim : Claim) → (transcript : Rounds Transcript rounds) →
    (result : Claim) → (Interaction.iterate body output rounds first).accepts claim transcript
      result → result = Interaction.iterateOutput output rounds first claim transcript
  | 0, _, _, _, _, accepted => accepted
  | rounds + 1, first, _, transcript, result, accepted =>
    Interaction.iterate_accepts body output rounds (first + 1) _ transcript.2 result accepted.2

/-- Rounds whose hearing at each round is a process of the round and of what a key reads off the
claim, where every round's output keeps the key, hear those processes at each round in order:
with their transcripts as a list, the process of each round at the key of the claim. A body
whose hearing is one process at every claim is the case of a key that reads nothing. -/
theorem Interaction.iterate_hearing_by {Key : Type}
    {body : Nat → Interaction Message CoinType Coin Claim Transcript Claim}
    {output : Nat → Claim → Transcript → Claim} (key : Claim → Key)
    {heard : Nat → Key → Hearing Message CoinType Coin Transcript}
    (same : ∀ round claim, (body round).hearing claim = heard round (key claim))
    (keeps : ∀ round claim transcript, key (output round claim transcript) = key claim) :
    (rounds first : Nat) → (claim : Claim) →
      Rounds.toList rounds <$> (Interaction.iterate body output rounds first).hearing claim =
        (List.range' first rounds).mapM fun round => heard round (key claim)
  | 0, _, _ => rfl
  | rounds + 1, first, claim => by
    have toMap : ∀ {α β : Type} (change : α → β) (hearing : Hearing Message CoinType Coin α),
        hearing.map change = change <$> hearing :=
      fun change hearing => Hearing.map_eq_bind change hearing
    change (fun pair : Transcript × Rounds Transcript rounds =>
        pair.1 :: Rounds.toList rounds pair.2) <$>
      ((body first).hearing claim >>= fun transcript =>
        Hearing.map (fun later => (transcript, later))
          ((Interaction.iterate body output rounds (first + 1)).hearing
            (output first claim transcript))) = _
    simp only [toMap, same first claim, map_bind, Functor.map_map, List.range'_succ,
      List.mapM_cons]
    congr 1
    funext transcript
    rw [← keeps first claim transcript, ← Interaction.iterate_hearing_by key same keeps rounds
      (first + 1) (output first claim transcript), bind_pure_comp, Functor.map_map]

/-- The fold of rounds from a round on: the step of each round at its index, in order, from a
claim; nothing where a round's step gives nothing. -/
def Rounds.fold (step : Nat → Claim → Transcript → Option Claim) :
    Nat → List Transcript → Claim → Option Claim
  | _, [], claim => some claim
  | first, transcript :: rest, claim =>
    (step first claim transcript).bind (Rounds.fold step (first + 1) rest)

/-- The fold of rounds whose step is the same at every round is the fold of the list. -/
theorem Rounds.fold_same (step : Claim → Transcript → Option Claim) :
    (first : Nat) → (transcripts : List Transcript) → (claim : Claim) →
      Rounds.fold (fun _ => step) first transcripts claim = transcripts.foldlM step claim
  | _, [], _ => rfl
  | first, transcript :: rest, claim => by
    simp only [Rounds.fold, List.foldlM_cons]
    cases step claim transcript with
    | none => rfl
    | some next => exact Rounds.fold_same step (first + 1) rest next

/-- Rounds whose body accepts the output that a partial step of the round gives, at an output
function fixed by that acceptance, accept the fold of the steps, and nothing where a round gives
none. -/
theorem Interaction.iterate_accepts_fold
    {body : Nat → Interaction Message CoinType Coin Claim Transcript Claim}
    {output : Nat → Claim → Transcript → Claim}
    (step : Nat → Claim → Transcript → Option Claim)
    (stepped : ∀ round claim transcript result,
      (body round).accepts claim transcript result ↔ step round claim transcript = some result)
    (fixes : ∀ round claim transcript result, (body round).accepts claim transcript result →
      output round claim transcript = result) :
    (rounds first : Nat) → (claim : Claim) → (transcript : Rounds Transcript rounds) →
    (result : Claim) →
      ((Interaction.iterate body output rounds first).accepts claim transcript result ↔
        Rounds.fold step first (Rounds.toList rounds transcript) claim = some result)
  | 0, _, claim, _, result => ⟨fun same => by rw [same]; rfl, fun found => by
      simp only [Rounds.toList, Rounds.fold] at found
      exact (Option.some.inj found).symm⟩
  | rounds + 1, first, claim, transcript, result => by
    show (body first).accepts claim transcript.1 _ ∧ _ ↔ _
    rw [stepped, Rounds.toList, Rounds.fold]
    cases found : step first claim transcript.1 with
    | none => simp
    | some next =>
      have same : output first claim transcript.1 = next :=
        fixes first claim transcript.1 next ((stepped _ _ _ _).mpr found)
      rw [same, Option.bind_some]
      simp only [true_and]
      exact Interaction.iterate_accepts_fold step stepped fixes rounds (first + 1) next
        transcript.2 result

/-- Rounds whose body does not stand at a coin where it starts do not either: where a round
hears nothing, the next one starts at once. -/
theorem Interaction.iterate_atCoin
    {body : Nat → Interaction Message CoinType Coin Claim Transcript Claim}
    {output : Nat → Claim → Transcript → Claim}
    (start : ∀ round claim, ((body round).hearing claim).atCoin = false) :
    (rounds first : Nat) → (claim : Claim) →
      ((Interaction.iterate body output rounds first).hearing claim).atCoin = false
  | 0, _, _ => rfl
  | rounds + 1, first, claim => by
    have starts := start first claim
    change (((body first).hearing claim).bind fun heard =>
      ((Interaction.iterate body output rounds (first + 1)).hearing
        (output first claim heard)).map fun later => (heard, later)).atCoin = false
    cases found : (body first).hearing claim with
    | done heard =>
      change (((Interaction.iterate body output rounds (first + 1)).hearing
        (output first claim heard)).map fun later => (heard, later)).atCoin = false
      rw [Hearing.atCoin_map]
      exact Interaction.iterate_atCoin start rounds (first + 1) _
    | reject => rfl
    | hear _ => rfl
    | coin _ _ =>
      rw [found] at starts
      cases starts

section Record

variable [DecidableEq CoinType] {Witness : Type} {Candidate : Nat → Type}
  (body : Nat → Interaction Message CoinType Coin Claim Transcript Claim)
  (output : Nat → Claim → Transcript → Claim)

/-- The backward maps of rounds: those of the sequence, round by round. -/
def Backward.iterate
    (back : (round : Nat) → Backward Message CoinType Coin Claim Claim Witness Witness
      (Candidate round)) :
    (rounds first : Nat) → Backward Message CoinType Coin Claim Claim Witness Witness
      (RoundsCandidate Candidate Witness rounds first)
  | 0, _ => Backward.identity
  | rounds + 1, first =>
    Backward.seq (body first) (output first) (back first)
      (Backward.iterate back rounds (first + 1))

/-- The error of a position of rounds: that of the sequence, round by round. -/
noncomputable def Interaction.iterateError
    (error : Nat → Claim → Path Message CoinType Coin → ENNReal) :
    (rounds first : Nat) → Claim → Path Message CoinType Coin → ENNReal
  | 0, _ => fun _ _ => 0
  | rounds + 1, first =>
    (body first).seqError (output first) (Interaction.iterate body output rounds (first + 1))
      (error first) (Interaction.iterateError error rounds (first + 1))

/-- **The record of rounds** from the record of each round, where round `round` reduces a claim
of relation `round` to one of relation `round + 1`: a claim of the first round's relation to
one of the relation after the last. -/
noncomputable def RoundByRound.iterate [∀ type, SampleableType (Coin type)]
    {back : (round : Nat) → Backward Message CoinType Coin Claim Claim Witness Witness
      (Candidate round)}
    {error : Nat → Claim → Path Message CoinType Coin → ENNReal}
    (relation : Nat → Claim → Witness → Prop)
    (sound : ∀ round, RoundByRound (body round) (relation round) (relation (round + 1))
      (back round) (error round)) :
    (rounds first : Nat) →
      RoundByRound (Interaction.iterate body output rounds first) (relation first)
        (relation (roundAfter first rounds)) (Backward.iterate body output back rounds first)
        (Interaction.iterateError body output error rounds first)
  | 0, first => RoundByRound.identity (relation first)
  | rounds + 1, first =>
    (sound first).seq (output first) (RoundByRound.iterate relation sound rounds (first + 1))

/-- The error of a position of rounds is at most the number of rounds times a bound on the
error of every round. -/
theorem Interaction.iterateError_le
    {error : Nat → Claim → Path Message CoinType Coin → ENNReal} {largest : ENNReal}
    (below : ∀ round claim path, error round claim path ≤ largest) :
    (rounds first : Nat) → (claim : Claim) → (path : Path Message CoinType Coin) →
      Interaction.iterateError body output error rounds first claim path ≤ rounds * largest
  | 0, _, _, _ => zero_le
  | rounds + 1, first, claim, path => by
    refine (Interaction.seqError_le (below first)
      (Interaction.iterateError_le below rounds (first + 1)) claim path).trans (le_of_eq ?_)
    push_cast
    rw [add_mul, one_mul, add_comm]

/-- The error of a position of rounds is at most a bound on the error of every round, where no
round's hearing stands at a coin where it starts: no block of the rounds holds coins of two
rounds, so the error of a round's first block is never added to the error of the round before
it, and a position is charged the error of its own round alone. -/
theorem Interaction.iterateError_le_of_start
    {error : Nat → Claim → Path Message CoinType Coin → ENNReal} {largest : ENNReal}
    (below : ∀ round claim path, error round claim path ≤ largest)
    (start : ∀ round claim, ((body round).hearing claim).atCoin = false) :
    (rounds first : Nat) → (claim : Claim) → (path : Path Message CoinType Coin) →
      Interaction.iterateError body output error rounds first claim path ≤ largest
  | 0, _, _, _ => zero_le
  | rounds + 1, first, claim, path => by
    change (body first).seqError (output first) (Interaction.iterate body output rounds (first + 1))
      (error first) (Interaction.iterateError body output error rounds (first + 1)) claim path ≤
        largest
    unfold Interaction.seqError
    split
    · exact Interaction.iterateError_le_of_start below start rounds (first + 1) _ _
    · refine le_of_le_of_eq (add_le_add (below first claim path)
        (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_)) (add_zero _)
      rw [Interaction.iterate_atCoin start]
      exact le_rfl

end Record

/-- A run of rounds has at most the number of rounds times a bound on the blocks of a run of
every round. -/
theorem Interaction.iterate_blocksAtMost
    {body : Nat → Interaction Message CoinType Coin Claim Transcript Claim}
    {output : Nat → Claim → Transcript → Claim} {blocks : Nat}
    (atMost : ∀ round claim, ((body round).hearing claim).blocksAtMost blocks) :
    (rounds first : Nat) → (claim : Claim) →
      ((Interaction.iterate body output rounds first).hearing claim).blocksAtMost
        (rounds * blocks)
  | 0, _, _ => trivial
  | rounds + 1, first, claim => by
    rw [show (rounds + 1) * blocks = blocks + rounds * blocks by
      rw [Nat.succ_mul, Nat.add_comm]]
    exact Interaction.seq_blocksAtMost (atMost first)
      (Interaction.iterate_blocksAtMost atMost rounds (first + 1)) claim

/-! ## Transcripts through a function -/

/-- An interaction with its transcript through a function with a left inverse: it hears as the
interaction does, ends with the changed transcript, and accepts a transcript where the
interaction accepts the one that the inverse gives back. -/
def Interaction.throughTranscript {Later Output : Type}
    (interaction : Interaction Message CoinType Coin Claim Transcript Output)
    (change : Transcript → Later) (restore : Later → Transcript) :
    Interaction Message CoinType Coin Claim Later Output where
  hearing claim := (interaction.hearing claim).map change
  accepts claim later result := interaction.accepts claim (restore later) result

/-! ## Nothing extracted, at an output -/

/-- The backward maps of soundness of an interaction with an output, of any type: nothing is
extracted, so each is the unit. A round of rounds has its claim's type as its output. -/
def Backward.unitTo (Message CoinType : Type) (Coin : CoinType → Type) (Claim Output : Type) :
    Backward Message CoinType Coin Claim Output Unit Unit Unit where
  step _ _ _ _ := some ()
  first _ _ := some ()
  last _ _ _ _ := some ()

/-- Along any segment, the unit goes back to the unit. -/
theorem Backward.unitTo_along {Claim Output : Type} (claim : Claim) :
    (segment before : Path Message CoinType Coin) → (candidate : Unit) →
      (Backward.unitTo Message CoinType Coin Claim Output).along claim before segment
        candidate = some ()
  | [], _, () => rfl
  | step :: rest, before, () => by
    simp only [Backward.along, Backward.unitTo_along claim rest (before ++ [step])]
    rfl

end

end Demonstrandum
