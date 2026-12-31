module

public import Demonstrandum.Theory.Transport.Stream

/-!
# The verifier of a line

The non-interactive verifier of an interaction holds a claim and the messages of a proof.
It replays the hearing of the claim on the messages, and asks a random function, at the
line of the claim and the messages heard before a block, for the seed of that block's
coins. A false claim wins where the decision accepts the transcript. `lineScore` is that
verifier against whatever the random function already holds, with a proof that did not
read as messages losing at once.

A verifier in code holds bytes. Read through the guard of a format of frames, with the
cell of a block at its line, it is the same computation (`Frames.guarded_score`): this is
the equation that a bound asks of code, stated with no code in it.

A verifier in code also knows no relation: it accepts or rejects. `lineAccepts` is the
verifier of a line with no relation in it, and the score is its acceptance of a claim that
is not valid (`lineScore_eq`).

The second half of the module prepares the bound. A random function is asked at any
string, and only some strings are lines. The strings that are no line are made claims of
their own beside the real ones, with a hearing that rejects at once, so that every string
has the cell of one claim and one list of messages, and a record of soundness carries over
with no error at the claims that were added.

What is here is for soundness, where the witness and the output are the unit.

Owed: the same with an extractor, for a statement of knowledge.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type} {Claim Transcript X : Type}

/-- The backward maps of soundness: nothing is extracted, so each is the unit. -/
def Backward.unit (Message CoinType : Type) (Coin : CoinType → Type) (Claim : Type) :
    Backward Message CoinType Coin Claim Unit Unit Unit Unit where
  step := fun _ _ _ _ => some ()
  first := fun _ _ => some ()
  last := fun _ _ _ _ => some ()

theorem Backward.unit_along (claim : Claim) :
    (segment before : Path Message CoinType Coin) → (candidate : Unit) →
      (Backward.unit Message CoinType Coin Claim).along claim before segment candidate = some ()
  | [], _, () => rfl
  | step :: rest, before, () => by
    simp only [Backward.along, Backward.unit_along claim rest (before ++ [step])]; rfl

theorem Backward.unit_extract (claim : Claim) (path : Path Message CoinType Coin) :
    (Backward.unit Message CoinType Coin Claim).extract claim path () () = some () := by
  simp only [Backward.extract]
  change (some ()).bind _ = _
  simp only [Option.bind_some, Backward.unit_along]; rfl

section Score

variable [∀ type, SampleableType (Coin type)] [DecidableEq X]

/-- What a run of the verifier is worth to a player: nothing where it gave no transcript,
and a win where the decision accepts the transcript of a claim that is not valid. -/
noncomputable def lineOutcome {State : Type} (accepts : Claim → Transcript → Unit → Prop)
    (valid : Claim → Prop) (claim : Claim)
    (result : Option (Path Message CoinType Coin × Transcript) × State) : Bool :=
  open Classical in
  match result.1 with
  | none => false
  | some (_, transcript) => decide (accepts claim transcript () ∧ ¬ valid claim)

/-- The non-interactive verifier at a line, against what the random function holds. A proof
that is no list of messages loses. Otherwise the hearing of the claim is replayed on the
messages, the seed of each block asked at the line of the claim and the messages heard
before the block. -/
noncomputable def lineScore (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (drawing : Drawing CoinType Coin) (write : Claim × List Message → X) (valid : Claim → Prop)
    (input : Claim × Option (List Message)) (cache : (X →ₒ drawing.Seed).QueryCache) :
    ProbComp Bool :=
  match input.2 with
  | none => pure false
  | some heard =>
    lineOutcome interaction.accepts valid input.1 <$>
      (replay drawing.draw
        (fun before => (X →ₒ drawing.Seed).randomOracle (write (input.1, before)))
        (interaction.hearing input.1) [] heard).run cache

/-- A verifier that reads the bytes of a proof through the guard of a format of frames, and
asks the random function at the line of the messages read so far, is the verifier of the
line at the parsed proof. -/
theorem Frames.guarded_score (F : Frames Message)
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (drawing : Drawing CoinType Coin) (write : Claim × List Message → X) (valid : Claim → Prop)
    (claim : Claim) (bytes : List UInt8) (cache : (X →ₒ drawing.Seed).QueryCache) :
    lineOutcome interaction.accepts valid claim <$>
        (F.guarded drawing.draw
          (fun before => (X →ₒ drawing.Seed).randomOracle (write (claim, before)))
          (interaction.hearing claim) bytes).run cache =
      lineScore interaction drawing write valid (claim, F.parse bytes) cache := by
  rw [Frames.guarded_eq]
  unfold lineScore
  cases F.parse bytes with
  | none => simp [lineOutcome]
  | some heard => rfl

/-- Whether the verifier of a line accepts, against what the random function holds, with no
relation in it. This is what a verifier in code does: the relation of a goal is no part of
its run. -/
noncomputable def lineAccepts
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (drawing : Drawing CoinType Coin) (write : Claim × List Message → X)
    (input : Claim × Option (List Message)) (cache : (X →ₒ drawing.Seed).QueryCache) :
    ProbComp Bool :=
  open Classical in
  match input.2 with
  | none => pure false
  | some heard =>
    (fun result : Option (Path Message CoinType Coin × Transcript) × _ => match result.1 with
      | none => false
      | some (_, transcript) => decide (interaction.accepts input.1 transcript ())) <$>
      (replay drawing.draw
        (fun before => (X →ₒ drawing.Seed).randomOracle (write (input.1, before)))
        (interaction.hearing input.1) [] heard).run cache

/-- The score of the verifier of a line is its acceptance of a claim that is not valid. -/
theorem lineScore_eq (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (drawing : Drawing CoinType Coin) (write : Claim × List Message → X) (valid : Claim → Prop)
    (input : Claim × Option (List Message)) (cache : (X →ₒ drawing.Seed).QueryCache) :
    lineScore interaction drawing write valid input cache =
      open Classical in
      (fun accepted => accepted && decide (¬ valid input.1)) <$>
        lineAccepts interaction drawing write input cache := by
  classical
  obtain ⟨claim, _ | heard⟩ := input
  · simp [lineScore, lineAccepts]
  · simp only [lineScore, lineAccepts, Functor.map_map]
    refine congrArg (· <$> _) (funext fun result => ?_)
    rcases result with ⟨_ | ⟨path, transcript⟩, state⟩
    · simp [lineOutcome]
    · simp [lineOutcome, Bool.decide_and]

end Score

/-! ## Strings that are no line -/

/-- The claims of an interaction beside strings that are no line. A string is rejected at
once and nothing accepts it. -/
def Interaction.besideRaw (interaction : Interaction Message CoinType Coin Claim Transcript Unit)
    (X : Type) : Interaction Message CoinType Coin (Claim ⊕ X) Transcript Unit where
  hearing := Sum.elim interaction.hearing fun _ => .reject
  accepts := Sum.elim interaction.accepts fun _ _ _ => False

theorem Hearing.advance_reject [DecidableEq CoinType] :
    (path : Path Message CoinType Coin) →
      (Hearing.reject : Hearing Message CoinType Coin Transcript).advance path = none ∨
        (Hearing.reject : Hearing Message CoinType Coin Transcript).advance path = some .reject
  | [] => .inr rfl
  | _ :: _ => .inl rfl

/-- A record of soundness carries to the claims beside strings, with no error at a
string. -/
def RoundByRound.besideRaw [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
    {interaction : Interaction Message CoinType Coin Claim Transcript Unit}
    {valid : Claim → Prop} {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction (fun claim (_ : Unit) => valid claim)
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin Claim) error) :
    RoundByRound (interaction.besideRaw X)
      (fun claim (_ : Unit) => Sum.elim valid (fun _ => True) claim)
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin (Claim ⊕ X))
      (Sum.elim error fun _ _ => 0) where
  holds := Sum.elim sound.holds fun _ _ _ => False
  start := by
    rintro (claim | raw) candidate held
    · exact sound.start claim candidate held
    · exact held.elim
  heard := by
    rintro (claim | raw) path message candidate held
    · exact sound.heard claim path message candidate held
    · exact held.elim
  finish := by
    rintro (claim | raw) path transcript output witness advanced accepted related
    · exact sound.finish claim path transcript output witness advanced accepted related
    · rcases Hearing.advance_reject (Transcript := Transcript) path with stuck | stuck <;>
        simp [Interaction.besideRaw, stuck] at advanced
  bound := by
    rintro (claim | raw) path hearing advanced atCoin
    · have known := sound.bound claim path hearing advanced atCoin
      simpa only [Backward.unit_along, Sum.elim_inl, Option.some.injEq, exists_eq_left]
        using known
    · rcases Hearing.advance_reject (Transcript := Transcript) path with stuck | stuck <;>
        simp [Interaction.besideRaw, stuck] at advanced
      subst advanced; simp [Hearing.atCoin] at atCoin

/-! ## Claims read through a map -/

/-- The interaction at other claims, each read as a claim of this one. -/
def Interaction.comap {Other : Type} (change : Other → Claim)
    (interaction : Interaction Message CoinType Coin Claim Transcript Unit) :
    Interaction Message CoinType Coin Other Transcript Unit where
  hearing other := interaction.hearing (change other)
  accepts other := interaction.accepts (change other)

/-- A record of soundness carries to claims read through a map: the tag of a line is a claim
whose part that the interaction reads is the claim. -/
def RoundByRound.comap [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
    {Other : Type} (change : Other → Claim)
    {interaction : Interaction Message CoinType Coin Claim Transcript Unit}
    {valid : Claim → Prop} {error : Claim → Path Message CoinType Coin → ENNReal}
    (sound : RoundByRound interaction (fun claim (_ : Unit) => valid claim)
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin Claim) error) :
    RoundByRound (interaction.comap change) (fun other (_ : Unit) => valid (change other))
      (fun _ (_ : Unit) => True) (Backward.unit Message CoinType Coin Other)
      (fun other => error (change other)) where
  holds other := sound.holds (change other)
  start other := sound.start (change other)
  heard other := sound.heard (change other)
  finish other := sound.finish (change other)
  bound other path hearing advanced atCoin := by
    have known := sound.bound (change other) path hearing advanced atCoin
    simpa only [Backward.unit_along] using known

/-- The cell of a string: where it is the line of a claim and messages, their cell; any
other string has a cell of its own, as a claim that is no claim. Only that lines are
written injectively is used. -/
noncomputable def linePlace (write : Claim × List Message → X) (raw : X) :
    (Claim ⊕ X) × List Message :=
  open Classical in
  if seen : ∃ key, write key = raw then (.inl seen.choose.1, seen.choose.2) else (.inr raw, [])

theorem linePlace_write {write : Claim × List Message → X} (canonical : Function.Injective write)
    (key : Claim × List Message) : linePlace write (write key) = (.inl key.1, key.2) := by
  have seen : ∃ other, write other = write key := ⟨key, rfl⟩
  rw [linePlace, dite_eq_left seen, canonical seen.choose_spec]

theorem linePlace_injective (write : Claim × List Message → X) :
    Function.Injective (linePlace write) := by
  intro first second same
  unfold linePlace at same
  split at same <;> split at same
  · rename_i isFirst isSecond
    simp only [Prod.mk.injEq, Sum.inl.injEq] at same
    exact isFirst.choose_spec.symm.trans
      ((congrArg write (Prod.ext same.1 same.2)).trans isSecond.choose_spec)
  · cases (Prod.mk.inj same).1
  · cases (Prod.mk.inj same).1
  · exact Sum.inr.inj (Prod.mk.inj same).1

end

end Demonstrandum
