module

public import Demonstrandum.Theory.Provider.Package
public import Demonstrandum.Theory.Provider.Split
import Demonstrandum.Theory.Commitment.Notes

/-!
# The replay of a process with its transcript through a function, and the log of a commitment noted

A process and the process with its transcript through a function hear alike (`Hearing.along_map`),
so the replay of the second is the replay of the first with its transcript through the function
(`replay_map`).

A commitment among those taken note of has, afterwards, the log it was seen with, or the log of the
note (`Seen.lookup_note_of_mem`), so two notes at one log give a commitment that both hold one log
(`Seen.logOf_note_of_mem`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

section Mapped

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}

public section

/-- A process and the process with its transcript through a function hear alike, through no
map of heard values. -/
theorem Hearing.along_map (through : Transcript → Later) :
    ∀ hearing : Hearing Message CoinType Coin Transcript,
      Hearing.Along id through hearing (hearing.map through)
  | .done transcript => .done transcript
  | .reject => .reject
  | .hear next => .hear fun message => Hearing.along_map through (next message)
  | .coin type next => .coin type fun value => Hearing.along_map through (next value)

/-- The replay of a process with its transcript through a function is the replay of the
process, its transcript through the function. -/
theorem replay_map {m : Type → Type} [Monad m] [LawfulMonad m] {Seed : Type}
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (cell : List Message → m Seed)
    (through : Transcript → Later) (hearing : Hearing Message CoinType Coin Transcript)
    (before rest : List Message) :
    replay draw cell (hearing.map through) before rest =
      Option.map (fun found => (found.1, through found.2)) <$>
        replay draw cell hearing before rest := by
  have along := replay_along draw cell rest (Hearing.along_map through hearing) before
  simp only [List.map_id_fun, id_eq] at along
  rw [along]
  congr 1
  funext found
  rcases found with _ | ⟨path, transcript⟩
  · rfl
  · simp only [Option.map_some]
    rw [Path.map_eq_self id path fun _ _ => rfl]

end

end Mapped

section Seen

variable {ι : Type} {hash : OracleSpec.{0, 0} ι} {Label : Type} {Com : Label → Type}
  [DecidableEq Label] [∀ label, DecidableEq (Com label)]

public section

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

end

end Seen

end Demonstrandum
