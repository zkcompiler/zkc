module

public import DemonstrandumTests.Theory.Opening.Examples
public import Demonstrandum.Theory.Opening.Completeness

/-!
# An accepting run of the folding protocol at symbolic sizes

One accepting family for every number of rounds and samples and every sequence of coins, however
chosen (`Zeros`): the matrix of zero columns and the layers of zero pairs (`column`, `layer`,
`all`). Answered by name at these payloads (`answers`, which is `NamedReading.atName` at the read of
the rules), a column is zero and a pair is two zeros (`ask_matrix`, `ask_layer`); a fold of zeros is
zero (`horner`), so the decision says yes at every view whose final value is zero (`layers_true`,
`samples_true`), and the ideal interaction accepts (`ideal`): it accepts where the decision, each
query answered by reading the payload of the handle at its name, gives the output
(`NamedReading.accepts_iff`).

The speaker (`speaker`, `sendLayers`) says the zero matrix, awaits its seed, says each zero layer
and awaits the round's seed, and then says the final value zero and awaits the sample positions.
Against any answers of its own oracle and any chooser of coins, its run ends the interaction at
unsalted payloads at a transcript whose view it returns and which the ideal interaction accepts
(`sendLayers_ends`, `start`). Compiled with the prover of the rules (`speaking`), it ends the
compiled interaction at a transcript that the compiled decision accepts, at every fixed hash
function (`complete`, by `speaking_ends` and `opens`).

The compiled hearing hears at most `r + 2 + t * (r + 1)` values, in at most `r + 2` blocks of
one coin each (`compiled_bounds`, by `Rules.resources`).
-/

namespace DemonstrandumTests.Theory.Opening.Folding

open Demonstrandum Demonstrandum.Opening OracleSpec OracleComp

@[expose] public section

/-! ## The decision read by name -/

namespace NamedReading

variable {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Payload Salt : Label → Type} {Claim View Output : Type}
  (read : ∀ l, Payload l → Position l → Reply l)
  (handles : Handles Label (Salted Salt Payload))

/-- Read each question by its actual name and label. -/
def atName [DecidableEq Label] : QueryImpl (Queries Label (Name Label) Position Reply) Option :=
  ⟨fun q =>
    match handles[q.2.1]? with
    | some ⟨l, pair⟩ =>
      if eq : l = q.1 then some (read q.1 (eq ▸ pair.2) q.2.2) else none
    | none => none⟩

variable [DecidableEq Label]

/-- A program at names run under `byPosition` and then under `reads` runs as it does under
`atName`. -/
theorem read_names {α : Type} (p : OracleComp (Queries Label (Name Label) Position Reply) α) :
    (simulateQ (reads read) (simulateQ (byPosition handles) p).run).run =
      simulateQ (atName read handles) p := by
  induction p using OracleComp.inductionOn with
  | pure v => rfl
  | query_bind q next ih =>
    obtain ⟨l, name, pos⟩ := q
    rw [simulateQ_query_bind, simulateQ_query_bind, OptionT.run_bind]
    rcases h : handles[name]? with _ | ⟨k, pair⟩
    · simp [byPosition, atName, h, Option.elimM]
    by_cases eq : k = l
    · subst k
      simp [byPosition, atName, h, Option.elimM, reads] at ih ⊢
      exact ih _
    · simp [byPosition, atName, h, eq, Option.elimM]

/-- The ideal interaction accepts at a view, handles and output exactly where the decision at
the view, answered by `atName` at the handles, gives that output. -/
theorem accepts_iff
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (claim : Claim) (view : View) (output : Output) :
    (names.ideal Salt read).accepts claim (view, handles) output ↔
      simulateQ (atName read handles) (names.decision claim view).run = some (some output) := by
  simp only [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over,
    decideWith, OptionT.run_mk, simulateQ_map, Id.run_map, read_names]
  cases simulateQ (atName read handles) (names.decision claim view).run with
  | none => simp
  | some result => simp

end NamedReading

/-! ## The run -/

variable {m n r t : Nat}

/- One accepting family, for any number of rounds and samples and any sequence
of (possibly adaptively chosen) coins. -/
namespace Zeros

/-- A handle at payloads with no salt: the matrix or a layer. -/
abbrev Unsalted (m n r : Nat) := Provider.Unsalted (Data m n r)
/-- A value that the speaker says: plain, or a payload at a label. -/
abbrev Message (m n r : Nat) := Heard Nat (Kind r) (Unsalted m n r)
/-- The coins of the protocol: one seed a block. -/
abbrev Coins (n t : Nat) := fun _ : Unit => Seed n t

/-- The zero matrix. -/
def column (m n r : Nat) : Unsalted m n r (.inl ()) := ((), fun _ _ => 0)
/-- The zero layer of round `i`. -/
def layer (m n : Nat) (i : Fin r) : Unsalted m n r (.inr i) := ((), fun _ => (0, 0))

/-- The handle of the zero layer of round `i`. -/
def entry (m n : Nat) (i : Fin r) : (k : Kind r) × Unsalted m n r k :=
  ⟨.inr i, layer m n i⟩

/-- The handles heard in order: the zero matrix, then the zero layer of each round. -/
def all (m n r : Nat) : Handles (Kind r) (Unsalted m n r) :=
  ⟨.inl (), column m n r⟩ :: (List.finRange r).map (entry m n)

/-- The handle at name `i + 1` is the zero layer of round `i`. -/
theorem lookup (i : Fin r) : (all m n r)[i.val + 1]? = some (entry m n i) := by
  simp [all, i.isLt]

variable (Digest : Type) [DecidableEq Digest]

/-- The answers by name at the zero payloads, read by the rules (`NamedReading.atName`). -/
def answers (m n r : Nat) : QueryImpl (Questions m n r) Option :=
  NamedReading.atName (rules Digest m n r).read (all m n r)

/-- A column of the zero matrix is zero. -/
theorem ask_matrix (j : Fin (2 ^ n)) :
    answers Digest m n r ⟨.inl (), 0, j⟩ = some (fun _ => 0) := rfl

/-- A pair of the zero layer of round `i`, at name `i + 1`, is two zeros. -/
theorem ask_layer (i : Fin r) (j : Fin (2 ^ (n - (i.val + 1)))) :
    answers Digest m n r ⟨.inr i, i.val + 1, j⟩ = some (0, 0) := by
  simp only [answers, NamedReading.atName, lookup, entry, ↓reduceDIte]
  rfl

/-- At the zero payloads, the check of the rounds from the value zero passes where the final
value is zero. -/
theorem layers_true (v : View n r t) (zero : v.last = 0) (j : Fin (2 ^ n))
    (rounds : List (Fin r)) :
    simulateQ (answers Digest m n r) (layers m v j rounds 0) = some true := by
  induction rounds with
  | nil => simp [layers, zero]
  | cons i rest ih =>
    rw [layers, simulateQ_bind, simulateQ_spec_query, ask_layer]
    erw [Option.bind_eq_bind, Option.bind_some]
    simp [ih]

/-- A fold of zeros by any weight is zero. -/
theorem horner (mix : Nat) (xs : List (Fin m)) :
    xs.foldl (fun acc _ => mix * acc) 0 = 0 := by
  induction xs <;> simp_all

/-- At the zero payloads, the check at every sample position passes where the final value is
zero. -/
theorem samples_true (v : View n r t) (zero : v.last = 0) (indices : List (Fin t)) :
    simulateQ (answers Digest m n r) (samples m v indices) = some true := by
  induction indices with
  | nil => rfl
  | cons s rest ih =>
    rw [samples, simulateQ_bind, simulateQ_spec_query, ask_matrix]
    erw [Option.bind_eq_bind, Option.bind_some]
    simp [simulateQ_bind, horner, layers_true Digest v zero, ih]

/-- The ideal interaction accepts the zero payloads at every view whose final value is zero. -/
theorem ideal (v : View n r t) (zero : v.last = 0) :
    ((protocol m n r t).ideal (fun _ => Unit) (rules Digest m n r).read).accepts
      () (v, all m n r) () := by
  rw [NamedReading.accepts_iff]
  change simulateQ (answers Digest m n r)
    (samples m v (List.finRange t) >>= fun ok => pure (if ok then some () else none)) = _
  rw [simulateQ_bind, samples_true Digest v zero]
  rfl

variable {κ : Type} {own : OracleSpec.{0, 0} κ}

/-- The speaker of the rounds: says each zero layer and awaits the round's seed, then says the
final value zero and awaits the sample positions. -/
def sendLayers (m n t : Nat) (mix : Fin 16) :
    List (Fin r) → (Fin r → Fin 16) → Speaking own (Message m n r) (Coins n t) (View n r t)
  | [], weights => do
    Speaking.say (.plain 0)
    let sampled ← Speaking.await ()
    pure ⟨mix, weights, 0, sampled.2⟩
  | i :: rest, weights => do
    Speaking.say (.oracle (.inr i) (layer m n i))
    let seed ← Speaking.await ()
    sendLayers m n t mix rest (Function.update weights i seed.1)

/-- The speaker of the protocol: says the zero matrix, awaits the mixing weight, then speaks
the rounds (`sendLayers`). -/
def speaker (m n r t : Nat) : Speaking own (Message m n r) (Coins n t) (View n r t) := do
  Speaking.say (.oracle (.inl ()) (column m n r))
  let seed ← Speaking.await ()
  sendLayers m n t seed.1 (List.finRange r) (fun _ => 0)

variable (fixed : QueryImpl own Option)
  (choose : Path (Message m n r) Unit (Coins n t) → Unit → Seed n t)

omit [DecidableEq Digest] in
/-- From any path, the run of `sendLayers` adds a path along which the positioned hearing of the
rounds ends at the view that the run returns, whose final value is zero, with the zero layers
added to the handles. -/
theorem sendLayers_ends (rounds : List (Fin r)) (mix : Fin 16) (weights : Fin r → Fin 16)
    (start : Path (Message m n r) Unit (Coins n t)) (roots : Handles (Kind r) (Unsalted m n r)) :
    ∃ v path, v.last = 0 ∧
      Speaking.said fixed (fun p u => some (choose p u)) (sendLayers m n t mix rounds weights)
          start = some (v, start ++ path) ∧
      ((hearLayers n t mix rounds weights).positioned roots).advance path =
        some (.done (v, roots ++ rounds.map (entry m n))) := by
  induction rounds generalizing weights start roots with
  | nil =>
    let seed := choose (start ++ [.heard (.plain 0)]) ()
    refine ⟨⟨mix, weights, 0, seed.2⟩, [.heard (.plain 0), .coin () seed], rfl, ?_, ?_⟩
    · rw [sendLayers, Speaking.say, Speaking.said_say, Speaking.await, Speaking.said_coin]
      simp only [List.append_assoc]
      rfl
    · rfl
  | cons i rest ih =>
    let message : Message m n r := .oracle (.inr i) (layer m n i)
    let seed := choose (start ++ [.heard message]) ()
    obtain ⟨v, path, zero, ran, ended⟩ := ih (Function.update weights i seed.1)
      ((start ++ [.heard message]) ++ [.coin () seed]) (roots ++ [entry m n i])
    refine ⟨v, .heard message :: .coin () seed :: path, zero, ?_, ?_⟩
    · rw [sendLayers, Speaking.say, Speaking.said_say, Speaking.await, Speaking.said_coin]
      simp only [List.append_assoc, List.singleton_append] at ran ⊢
      exact ran
    · simp only [hearLayers, Hearing.positioned, Hearing.advance, message, Heard.named,
        ↓reduceIte, ↓reduceDIte, Heard.handles, List.map_cons]
      simp only [List.append_assoc, List.singleton_append] at ended
      exact ended

/-- The run of `speaker` ends the interaction at unsalted payloads at a transcript whose view
it returns and which the ideal interaction accepts. -/
theorem start :
    Ends (((protocol m n r t).over (Unsalted m n r)).hearing ())
      (fun transcript result => result = transcript.1 ∧
        ((protocol m n r t).ideal (fun _ => Unit) (rules Digest m n r).read).accepts
          () transcript ())
      (Speaking.said fixed (fun p u => some (choose p u)) (speaker m n r t) []) := by
  let message : Message m n r := .oracle (.inl ()) (column m n r)
  let seed := choose [.heard message] ()
  obtain ⟨v, path, zero, ran, ended⟩ :=
    sendLayers_ends fixed choose (List.finRange r) seed.1 (fun _ => 0)
      [.heard message, .coin () seed]
      [⟨.inl (), column m n r⟩]
  refine ⟨v, .heard message :: .coin () seed :: path, (v, all m n r), ?_, ?_, rfl,
    ideal Digest v zero⟩
  · rw [speaker, Speaking.say, Speaking.said_say, Speaking.await, Speaking.said_coin]
    exact ran
  · exact ended

/-- The speaker commits the zero matrix and every layer, hears each challenge
and answers the resulting decision successfully for every fixed hash. -/
theorem complete [Encodable Digest] (m n r t : Nat) (functions : QueryImpl (family m n r Digest) Id)
    (draw : Path (Heard Nat (Kind r) (Root Digest r)) Unit (Coins n t) → Unit → Seed n t) :
    let P := rules Digest m n r
    let A := prover Digest m n r
    let interaction := P.compile (format Digest m n r) (protocol m n r t)
    Ends (interaction.hearing ())
      (fun transcript (_ : Unit) => (interaction.answered functions).accepts () transcript ())
      (Speaking.said (fixed + answering functions) (fun p u => some (draw p u))
        (speaking P A (format Digest m n r) (protocol m n r t) (speaker m n r t) ()) []) :=
  speaking_ends _ _ _ _ (opens Digest m n r) functions (speaker m n r t) fixed () () draw
    (start Digest fixed _)

end Zeros

/-- The compiled hearing hears at most `r + 2 + count r t` values, in at most `r + 2` blocks of
one coin each (`Rules.resources`). -/
theorem compiled_bounds (Digest : Type) [DecidableEq Digest] [Encodable Digest] (m n r t : Nat) :
    let h := ((rules Digest m n r).compile (format Digest m n r) (protocol m n r t)).hearing ()
    h.heardAtMost (r + 2 + count r t) ∧ h.blocksAtMost (r + 2) ∧
      h.permitsWithin (fun _ => True) 1 1 := by
  obtain ⟨bounded, heard, blocks, slots⟩ := bounds m n r t
  exact (rules Digest m n r).resources (format Digest m n r) (protocol m n r t)
    (r + 2) (r + 2) 1 (count r t) (work n r t) (tariff n r) (fun _ => True) ()
    heard blocks slots bounded

end

end DemonstrandumTests.Theory.Opening.Folding
