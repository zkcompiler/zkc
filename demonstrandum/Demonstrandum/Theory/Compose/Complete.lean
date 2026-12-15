module

public import Demonstrandum.Theory.Compose.Iterate
import Demonstrandum.Theory.StateRestoration.Replay
import VCVio.EvalDist.Monad.Disagreement.Measure

/-!
# Completeness as a record

Soundness is a record over the verifier's interaction alone; completeness needs the honest
prover as well. An honest prover here is a function that gives the value to be heard at each
path of the interaction, or nothing where the prover gives up, and the honest run
(`Hearing.honest`) hears what the prover says and draws each coin uniformly, to the path and the
transcript at the end; a rejection of the hearing and a prover that gives up both end the run
with nothing. The run is read through the decision: an end passes where the interaction accepts
the transcript with the output that the output function reads off it, and the prover carries a
witness of that output to the end (`Interaction.passes`).

The record of completeness (`Complete`) is the prover, the witness that it carries, and a bound
on the chance that its run at a claim with a witness does not pass. An error of zero is perfect
completeness: then every end of the honest run passes (`Complete.passes_of_zero`).

Two records in sequence give the record of the sequence, with the errors added
(`Complete.seq`): the prover of the whole is the first part's up to the seam and the second's
past it, at the claim that the first's output function reads off its transcript and the witness
that the first part carries to its end. The honest run of a sequence is the honest run of the
first part followed by that of the second (`Hearing.honest_bind`), the first prover is never
asked past its seam (`Hearing.honest_congr`), and a union bound over the two parts gives the
error. Rounds of a body give the record of the iteration with the number of rounds times the
error of a round (`Complete.iterate`), round by round.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

variable {Message CoinType : Type} {Coin : CoinType → Type}

/-! ## The honest run -/

namespace Hearing

variable {Transcript Later : Type} [∀ type, SampleableType (Coin type)]

/-- **The honest run** of a hearing process against a prover that says a value at each path,
or nothing where it gives up: at a heard value the prover's value at the path so far, at a coin
one drawn uniformly; the path and the transcript at the end, and nothing at a rejection or where
the prover gives up. -/
def honest : (Path Message CoinType Coin → Option Message) →
    Hearing Message CoinType Coin Transcript →
      ProbComp (Option (Path Message CoinType Coin × Transcript))
  | _, .done transcript => pure (some ([], transcript))
  | _, .reject => pure none
  | speak, .hear next =>
    match speak [] with
    | some message =>
      (Option.map fun ended => (.heard message :: ended.1, ended.2)) <$>
        honest (fun path => speak (.heard message :: path)) (next message)
    | none => pure none
  | speak, .coin type next => do
    let value ← $ᵗ (Coin type)
    (Option.map fun ended => (.coin type value :: ended.1, ended.2)) <$>
      honest (fun path => speak (.coin type value :: path)) (next value)

/-- Two provers that say the same where the process hears have the same honest run. -/
theorem honest_congr [DecidableEq CoinType] :
    (hearing : Hearing Message CoinType Coin Transcript) →
    {speak other : Path Message CoinType Coin → Option Message} →
    (∀ path next, hearing.advance path = some (.hear next) → speak path = other path) →
      hearing.honest speak = hearing.honest other
  | .done _, _, _, _ => rfl
  | .reject, _, _, _ => rfl
  | .hear next, speak, other, agree => by
    have first : speak [] = other [] := agree [] next rfl
    simp only [honest, first]
    cases other [] with
    | none => rfl
    | some message =>
      dsimp only
      rw [honest_congr (next message) fun path later reached =>
        agree (.heard message :: path) later (by simpa [advance] using reached)]
  | .coin type next, speak, other, agree => by
    simp only [honest]
    congr 1
    funext value
    rw [honest_congr (next value) fun path later reached =>
      agree (.coin type value :: path) later (by simpa [advance] using reached)]

/-- The honest run of a process with its transcript through a function. -/
theorem honest_map (change : Transcript → Later) :
    (hearing : Hearing Message CoinType Coin Transcript) →
    (speak : Path Message CoinType Coin → Option Message) →
      (hearing.map change).honest speak =
        (Option.map fun ended => (ended.1, change ended.2)) <$> hearing.honest speak
  | .done _, _ => by simp [map, honest]
  | .reject, _ => by simp [map, honest]
  | .hear next, speak => by
    simp only [map, honest]
    cases speak [] with
    | none => simp
    | some message =>
      dsimp only
      rw [honest_map change (next message), Functor.map_map, Functor.map_map]
      congr 1
      funext ended
      cases ended <;> rfl
  | .coin type next, speak => by
    simp only [map, honest, _root_.map_bind]
    congr 1
    funext value
    rw [honest_map change (next value), Functor.map_map, Functor.map_map]
    congr 1
    funext ended
    cases ended <;> rfl

/-- What an honest run does after an end: nothing after nothing, and after an end with its
path, the honest run of the process that follows, the prover asked past that path. -/
def honestAfter (after : Transcript → Hearing Message CoinType Coin Later)
    (speak : Path Message CoinType Coin → Option Message) :
    Option (Path Message CoinType Coin × Transcript) →
      ProbComp (Option (Path Message CoinType Coin × Later))
  | none => pure none
  | some (front, transcript) =>
    (Option.map fun ended => (front ++ ended.1, ended.2)) <$>
      (after transcript).honest fun path => speak (front ++ path)

/-- **The honest run of a process followed by another** is the honest run of the first, then
that of the second from the transcript and the path of the first's end. -/
theorem honest_bind (after : Transcript → Hearing Message CoinType Coin Later) :
    (hearing : Hearing Message CoinType Coin Transcript) →
    (speak : Path Message CoinType Coin → Option Message) →
      (hearing.bind after).honest speak =
        hearing.honest speak >>= honestAfter after speak
  | .done transcript, speak => by
    simp only [bind, honest, pure_bind, honestAfter, List.nil_append]
    simp
  | .reject, speak => by simp [bind, honest, honestAfter]
  | .hear next, speak => by
    simp only [bind, honest]
    cases speak [] with
    | none => simp [honestAfter]
    | some message =>
      dsimp only
      rw [honest_bind after (next message), _root_.map_bind, _root_.bind_map_left]
      congr 1
      funext ended
      rcases ended with _ | ⟨front, transcript⟩
      · simp [honestAfter]
      · simp only [honestAfter, Option.map_some, Functor.map_map]
        congr 1
        funext ended
        cases ended <;> simp
  | .coin type next, speak => by
    simp only [bind, honest, LawfulMonad.bind_assoc]
    congr 1
    funext value
    rw [honest_bind after (next value), _root_.map_bind, _root_.bind_map_left]
    congr 1
    funext ended
    rcases ended with _ | ⟨front, transcript⟩
    · simp [honestAfter]
    · simp only [honestAfter, Option.map_some, Functor.map_map]
      congr 1
      funext ended
      cases ended <;> simp

/-- An end of an honest run is one that the process reaches along its path. -/
theorem honest_reaches [DecidableEq CoinType] :
    (hearing : Hearing Message CoinType Coin Transcript) →
    (speak : Path Message CoinType Coin → Option Message) →
    (path : Path Message CoinType Coin) → (transcript : Transcript) →
      some (path, transcript) ∈ support (hearing.honest speak) →
        hearing.advance path = some (.done transcript)
  | .done _, _, path, transcript, found => by
    simp only [honest, support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    rfl
  | .reject, _, _, _, found => by simp [honest] at found
  | .hear next, speak, path, transcript, found => by
    simp only [honest] at found
    cases spoken : speak [] with
    | none => simp [spoken] at found
    | some message =>
      simp only [spoken, support_map, Set.mem_image] at found
      obtain ⟨ended, inside, mapped⟩ := found
      rcases ended with _ | ⟨front, ended⟩
      · cases mapped
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at mapped
        obtain ⟨rfl, rfl⟩ := mapped
        exact honest_reaches (next message) _ front ended inside
  | .coin type next, speak, path, transcript, found => by
    simp only [honest, support_bind, support_map, Set.mem_iUnion, Set.mem_image] at found
    obtain ⟨value, -, ended, inside, mapped⟩ := found
    rcases ended with _ | ⟨front, ended⟩
    · cases mapped
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at mapped
      obtain ⟨rfl, rfl⟩ := mapped
      simpa [advance] using honest_reaches (next value) _ front ended inside

omit [∀ type, SampleableType (Coin type)] in
/-- A path along which the process stands at a heard value has no seam: no prefix of it reaches
an end. -/
theorem seam_eq_none_of_hear [DecidableEq CoinType]
    {hearing : Hearing Message CoinType Coin Transcript} {path : Path Message CoinType Coin}
    {next : Message → Hearing Message CoinType Coin Transcript}
    (reached : hearing.advance path = some (.hear next)) : hearing.seam path = none := by
  cases found : hearing.seam path with
  | none => rfl
  | some split =>
    obtain ⟨front, transcript, rest⟩ := split
    obtain ⟨rfl, ended⟩ := seam_eq_some.mp found
    rw [Hearing.advance_append, ended] at reached
    cases rest <;> simp [advance] at reached

end Hearing

/-! ## The record -/

section Record

variable [∀ type, SampleableType (Coin type)]
  {Claim Transcript Output Witness OutputWitness : Type}

/-- Whether an end of an honest run passes, read through the decision: it is a transcript that
the interaction accepts with the output that the output function reads off it, and the witness
that the prover carries to its path is a witness of that output. -/
def Interaction.passes (interaction : Interaction Message CoinType Coin Claim Transcript Output)
    (output : Claim → Transcript → Output) (relationOut : Output → OutputWitness → Prop)
    (carry : Path Message CoinType Coin → Option OutputWitness) (claim : Claim) :
    Option (Path Message CoinType Coin × Transcript) → Prop
  | none => False
  | some (path, transcript) =>
    interaction.accepts claim transcript (output claim transcript) ∧
      ∃ witness, carry path = some witness ∧ relationOut (output claim transcript) witness

/-- **The record of completeness** of an interaction, read with an output function: an honest
prover at each claim and witness, the witness of the output that it carries to each path, and a
bound on the chance that its run at a claim with a witness does not pass (a rejection, a prover
that gives up, a decision that does not accept, or no witness of the output). -/
structure Complete (interaction : Interaction Message CoinType Coin Claim Transcript Output)
    (output : Claim → Transcript → Output) (relationIn : Claim → Witness → Prop)
    (relationOut : Output → OutputWitness → Prop) (error : ENNReal) where
  /-- The honest prover: the value it says at a path, or nothing where it gives up. -/
  speak : Claim → Witness → Path Message CoinType Coin → Option Message
  /-- The witness of the output that the prover carries to a path. -/
  carry : Claim → Witness → Path Message CoinType Coin → Option OutputWitness
  /-- The honest run at a claim with a witness fails with at most the error. -/
  fails : ∀ claim witness, relationIn claim witness →
    Pr{let ended ← (interaction.hearing claim).honest (speak claim witness)}[
      ¬ interaction.passes output relationOut (carry claim witness) claim ended] ≤ error

variable {interaction : Interaction Message CoinType Coin Claim Transcript Output}
  {output : Claim → Transcript → Output} {relationIn : Claim → Witness → Prop}
  {relationOut : Output → OutputWitness → Prop}

/-- A record of completeness with a larger error. -/
def Complete.mono {error larger : ENNReal}
    (complete : Complete interaction output relationIn relationOut error)
    (le : error ≤ larger) : Complete interaction output relationIn relationOut larger where
  speak := complete.speak
  carry := complete.carry
  fails claim witness related := (complete.fails claim witness related).trans le

/-- **Perfect completeness**: with the error zero, every end of the honest run at a claim with a
witness passes. -/
theorem Complete.passes_of_zero
    (complete : Complete interaction output relationIn relationOut 0) {claim : Claim}
    {witness : Witness} (related : relationIn claim witness)
    {ended : Option (Path Message CoinType Coin × Transcript)}
    (inside : ended ∈ support ((interaction.hearing claim).honest
      (complete.speak claim witness))) :
    interaction.passes output relationOut (complete.carry claim witness) claim ended := by
  have zero := nonpos_iff_eq_zero.mp (complete.fails claim witness related)
  exact not_not.mp ((prEvent_eq_zero_iff _ _).mp zero ended inside)

/-- The record of no round, at one relation, with no error: the prover says nothing, and the
witness of the claim is the witness of the output. -/
def Complete.identity (relation : Claim → Witness → Prop) :
    Complete (Interaction.identity (Message := Message) (Coin := Coin)) (fun claim _ => claim)
      relation relation 0 where
  speak _ _ _ := none
  carry _ witness _ := some witness
  fails claim witness related := by
    simp [Interaction.identity, Hearing.honest, Interaction.passes, related]

/-- The chance of an event after a bind is at most the chance of a bad first result and a
bound on the event after every first result that is not bad. -/
theorem prEvent_bind_le_add {α β : Type} (first : ProbComp α) (after : α → ProbComp β)
    (bad : α → Prop) (event : β → Prop) {before later : ENNReal}
    (badly : Pr{let value ← first}[bad value] ≤ before)
    (then_ : ∀ value ∈ support first, ¬ bad value → Pr{let result ← after value}[event result] ≤
      later) :
    Pr{let result ← first >>= after}[event result] ≤ before + later := by
  classical
  refine (prEvent_bind_le_sum_add_of_support first after event
    (fun (_ : Unit) value => pure (bad value)) later fun value inside => ?_).trans ?_
  · by_cases isBad : bad value
    · simp only [Finset.univ_unique, Finset.sum_singleton, prEvent_pure_prop, isBad, ite_true]
      exact (prEvent_le_one _).trans le_self_add
    · simp only [Finset.univ_unique, Finset.sum_singleton, prEvent_pure_prop, isBad, ite_false,
        zero_add]
      exact then_ value inside isBad
  · simp only [Finset.univ_unique, Finset.sum_singleton, bind_pure_comp]
    exact add_le_add badly le_rfl

end Record

/-! ## Sequence and rounds -/

section Compose

variable [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]

/-- **The record of completeness of a sequence** from the records of its parts, the errors
added: the whole is read with the second's output function at the claim that the first's reads
off its transcript. -/
noncomputable def Complete.seq
    {Claim First Middle Second Output Witness MiddleWitness OutputWitness : Type}
    {first : Interaction Message CoinType Coin Claim First Middle}
    {second : Interaction Message CoinType Coin Middle Second Output}
    {output : Claim → First → Middle} {secondOutput : Middle → Second → Output}
    {relationIn : Claim → Witness → Prop} {relationMiddle : Middle → MiddleWitness → Prop}
    {relationOut : Output → OutputWitness → Prop} {formerError latterError : ENNReal}
    (former : Complete first output relationIn relationMiddle formerError)
    (latter : Complete second secondOutput relationMiddle relationOut latterError) :
    Complete (first.seq output second)
      (fun claim transcript => secondOutput (output claim transcript.1) transcript.2)
      relationIn relationOut (formerError + latterError) where
  speak claim witness path :=
    match (first.hearing claim).seam path with
    | some (front, heard, rest) =>
      (former.carry claim witness front).bind fun middle =>
        latter.speak (output claim heard) middle rest
    | none => former.speak claim witness path
  carry claim witness path :=
    match (first.hearing claim).seam path with
    | some (front, heard, rest) =>
      (former.carry claim witness front).bind fun middle =>
        latter.carry (output claim heard) middle rest
    | none => none
  fails claim witness related := by
    set speak : Path Message CoinType Coin → Option Message := fun path =>
      match (first.hearing claim).seam path with
      | some (front, heard, rest) =>
        (former.carry claim witness front).bind fun middle =>
          latter.speak (output claim heard) middle rest
      | none => former.speak claim witness path with speakIs
    have firstRun : (first.hearing claim).honest speak =
        (first.hearing claim).honest (former.speak claim witness) :=
      Hearing.honest_congr _ fun path next reached => by
        simp only [speakIs, Hearing.seam_eq_none_of_hear reached]
    show Pr{let ended ← ((first.hearing claim).bind fun heard =>
        (second.hearing (output claim heard)).map fun later => (heard, later)).honest speak}[_]
      ≤ _
    rw [Hearing.honest_bind, firstRun]
    refine prEvent_bind_le_add _ _
      (fun ended => ¬ first.passes output relationMiddle (former.carry claim witness) claim
        ended) _ (former.fails claim witness related) fun ended inside passed => ?_
    rcases ended with _ | ⟨front, heard⟩
    · exact absurd passed (by simp [Interaction.passes])
    obtain ⟨accepted, middle, carried, middleRelated⟩ := not_not.mp passed
    have reached := Hearing.honest_reaches _ _ front heard inside
    have seamAt : ∀ rest, (first.hearing claim).seam (front ++ rest) =
        some (front, heard, rest) := fun rest => by
      simpa using Hearing.seam_append (Hearing.seam_of_advance reached) (more := rest)
    have latterSpeak : (fun path => speak (front ++ path)) =
        latter.speak (output claim heard) middle := by
      funext path
      simp only [speakIs, seamAt, carried, Option.bind_some]
    simp only [Hearing.honestAfter, latterSpeak, Hearing.honest_map, Functor.map_map]
    refine le_trans (prEvent_mono_of_support _ _ _ fun later _ failed => ?_)
      (latter.fails (output claim heard) middle middleRelated)
    rcases later with _ | ⟨rest, transcript⟩
    · simp [Interaction.passes]
    · intro passes
      apply failed
      obtain ⟨acceptedLater, outputWitness, carriedLater, relatedLater⟩ := passes
      refine ⟨⟨accepted, acceptedLater⟩, outputWitness, ?_, relatedLater⟩
      simp only [seamAt, carried, Option.bind_some]
      exact carriedLater

/-- **The record of completeness of rounds** from the record of each round, where round `round`
takes a claim of relation `round` to one of relation `round + 1`: the number of rounds times the
error of a round. -/
noncomputable def Complete.iterate {Claim Transcript Witness : Type}
    {body : Nat → Interaction Message CoinType Coin Claim Transcript Claim}
    {output : Nat → Claim → Transcript → Claim} {error : ENNReal}
    (relation : Nat → Claim → Witness → Prop)
    (each : ∀ round, Complete (body round) (output round) (relation round) (relation (round + 1))
      error) :
    (rounds first : Nat) →
      Complete (Interaction.iterate body output rounds first)
        (Interaction.iterateOutput output rounds first) (relation first)
        (relation (roundAfter first rounds)) (rounds * error)
  | 0, first => (Complete.identity (relation first)).mono (by simp)
  | rounds + 1, first =>
    ((each first).seq (Complete.iterate relation each rounds (first + 1))).mono
      (le_of_eq (by push_cast; rw [add_mul, one_mul, add_comm]))

end Compose

end

end Demonstrandum
