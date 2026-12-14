module

public import Demonstrandum.Probability

/-!
# Public-coin interactions

The subject of the theory. A verifier of a public-coin interaction hears values and says
coins, and decides once, at the end. Its part of the interaction is a tree, the hearing
process: at a node a value is heard or a coin of some type is said, and a branch ends with a
transcript or with a rejection. A coin may select what follows, a later coin's type
included. The type of what is heard, the types of coins and their values are parameters: the
theory reads no value. An oracle message, a commitment and a plain value are what is heard at
different instances.

A path is a list of steps, each a heard value or a coin with its type. No type depends on a
prefix. A partial transcript, the argument of a proof's state predicate and what a replay
returns are paths.

A block is the coins between two heard values. The coins of a block are drawn from one seed,
one after another, by the drawing of a model; a draw may give nothing, which is a rejection
by the verifier. The ratio of a drawing bounds every event of the coins of a block, under a
uniform seed, by that multiple of its probability under independent uniform coins. A lemma
about a protocol is stated over uniform coins and does not know the model; the ratio enters
once, in the route to state restoration.

The round-by-round notion is one notion for soundness and knowledge of a reduction of
claims with witnesses. Its statement is the type of a record: the two relations, the
backward maps and the error of each block are parameters, so a lemma of a protocol states
what it claims before it is proved and a game reads none of it from a proof. The record holds the
predicate on a claim, a path and a candidate witness, and its laws: from a path that the
verifier accepts with an output in the relation the predicate holds; a heard value keeps it,
going back by the map of that step; at the empty path it gives a witness of the claim; and
over the uniform coins of a block, the chance that it holds after the block for some
candidate and not before it at the candidate taken back is at most the error of the block.
The backward maps may give nothing, so that the candidates of two reductions in sequence are
a sum with no default. The extractor is the maps folded along a path, a named term.
Soundness is the instance whose witness is a unit.

SKELETON: real. Owed:

- The prover's side. An interaction here is what the verifier hears and whether it accepts,
  so completeness and zero knowledge have no notion over it: they need the honest prover's
  process and, for zero knowledge, the view that a simulator is compared with.
- The reading of a description's call as two interactions in sequence
  (`Demonstrandum.Theory.Compose.Seq`). Until then a lemma about a called description is not
  used in its caller.
- Knowledge as a statement. The backward maps are any functions of Lean, so a record with a
  witness follows from the record of soundness by a choice of the maps, and the record does
  not rewind. It is the form of a protocol's lemma, which a route uses; the statement of
  knowledge is a game with an extractor that is code, which does not exist yet.
- A record over code. The records of the tests are of interactions written by hand, two of
  them with an error above zero; one of the two is tied to a verifier in code by a theorem
  about that verifier's run.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-- A step of a path: a value that is heard, or a coin with its type. -/
inductive Path.Step (Message CoinType : Type) (Coin : CoinType → Type) : Type where
  | heard (message : Message)
  | coin (type : CoinType) (value : Coin type)

/-- A step with what is heard through a function. -/
def Path.Step.map {Message Other CoinType : Type} {Coin : CoinType → Type} (change : Message →
    Other) :
    Path.Step Message CoinType Coin → Path.Step Other CoinType Coin
  | .heard message => .heard (change message)
  | .coin type value => .coin type value

/-- A path of an interaction. -/
abbrev Path (Message CoinType : Type) (Coin : CoinType → Type) : Type :=
  List (Path.Step Message CoinType Coin)

/-- The values heard along a path, in order. -/
def Path.messages {Message CoinType : Type} {Coin : CoinType → Type} :
    Path Message CoinType Coin → List Message
  | [] => []
  | .heard message :: rest => message :: Path.messages rest
  | .coin _ _ :: rest => Path.messages rest

/-- The hearing process of a verifier: it hears a value, says a coin of a type, ends with a
transcript, or rejects. -/
inductive Hearing (Message CoinType : Type) (Coin : CoinType → Type) (Transcript : Type) :
    Type where
  | done (transcript : Transcript)
  | reject
  | hear (next : Message → Hearing Message CoinType Coin Transcript)
  | coin (type : CoinType) (next : Coin type → Hearing Message CoinType Coin Transcript)

namespace Hearing

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}

/-- Whether a hearing process stands at a coin. -/
def atCoin : Hearing Message CoinType Coin Transcript → Bool
  | .coin _ _ => true
  | _ => false

/-- A hearing process with its transcript through a function. -/
def map (change : Transcript → Later) :
    Hearing Message CoinType Coin Transcript → Hearing Message CoinType Coin Later
  | .done transcript => .done (change transcript)
  | .reject => .reject
  | .hear next => .hear fun message => (next message).map change
  | .coin type next => .coin type fun value => (next value).map change

/-- A hearing process that hears other values, each read as a value that this one hears: a
value that does not read is a rejection. -/
def reading {Other : Type} (read : Other → Option Message) :
    Hearing Message CoinType Coin Transcript → Hearing Other CoinType Coin Transcript
  | .done transcript => .done transcript
  | .reject => .reject
  | .hear next => .hear fun other =>
    match read other with
    | some message => (next message).reading read
    | none => .reject
  | .coin type next => .coin type fun value => (next value).reading read

/-- A hearing process, and then another from its transcript. -/
def bind : Hearing Message CoinType Coin Transcript →
    (Transcript → Hearing Message CoinType Coin Later) → Hearing Message CoinType Coin Later
  | .done transcript, after => after transcript
  | .reject, _ => .reject
  | .hear next, after => .hear fun message => (next message).bind after
  | .coin type next, after => .coin type fun value => (next value).bind after

/-- The hearing process after a path; none where the path is not one of it. -/
def advance [DecidableEq CoinType] (hearing : Hearing Message CoinType Coin Transcript) :
    Path Message CoinType Coin → Option (Hearing Message CoinType Coin Transcript)
  | [] => some hearing
  | step :: rest =>
    match hearing, step with
    | .hear next, .heard message => advance (next message) rest
    | .coin type next, .coin said value =>
      if same : said = type then advance (next (same ▸ value)) rest else none
    | _, _ => none

/-- The coins of the block at which a hearing process stands, each drawn uniformly, with the
hearing process after the block. -/
def block [∀ type, SampleableType (Coin type)] :
    Hearing Message CoinType Coin Transcript →
      ProbComp (Path Message CoinType Coin × Hearing Message CoinType Coin Transcript)
  | .coin type next => do
    let value ← $ᵗ (Coin type)
    let (rest, after) ← block (next value)
    pure (.coin type value :: rest, after)
  | hearing => pure ([], hearing)

/-- The coins of the block at which a hearing process stands, each drawn from one seed, with
the hearing process after the block; none where a draw gives nothing. `index` is the
position of the next coin in the block. -/
def blockFrom {Seed : Type} (draw : Nat → (type : CoinType) → Seed → Option (Coin type))
    (index : Nat) : Hearing Message CoinType Coin Transcript → Seed →
      Option (Path Message CoinType Coin × Hearing Message CoinType Coin Transcript)
  | .coin type next, seed =>
    match draw index type seed with
    | none => none
    | some value =>
      match blockFrom draw (index + 1) (next value) seed with
      | none => none
      | some (rest, after) => some (.coin type value :: rest, after)
  | hearing, _ => some ([], hearing)

/-- No branch of a hearing process hears more than a number of values. -/
def heardAtMost : Hearing Message CoinType Coin Transcript → Nat → Prop
  | .done _, _ => True
  | .reject, _ => True
  | .hear _, 0 => False
  | .hear next, count + 1 => ∀ message, (next message).heardAtMost count
  | .coin _ next, count => ∀ value, (next value).heardAtMost count

mutual

/-- No branch of a hearing process has more than a number of blocks. -/
def blocksAtMost : Hearing Message CoinType Coin Transcript → Nat → Prop
  | .done _, _ => True
  | .reject, _ => True
  | .hear next, blocks => ∀ message, (next message).blocksAtMost blocks
  | .coin _ _, 0 => False
  | .coin _ next, blocks + 1 => ∀ value, (next value).blocksInside blocks

/-- The same for a hearing process inside a block that is counted already: the coins that
follow are of that block. -/
def blocksInside : Hearing Message CoinType Coin Transcript → Nat → Prop
  | .done _, _ => True
  | .reject, _ => True
  | .hear next, blocks => ∀ message, (next message).blocksAtMost blocks
  | .coin _ next, blocks => ∀ value, (next value).blocksInside blocks

end

mutual

/-- The errors of the blocks of every branch of a hearing process sum to at most a bound.
`keyed` is the error of a block that starts after heard values, and `heard` the values heard
so far. -/
def errorsAtMost (keyed : List Message → ENNReal) :
    Hearing Message CoinType Coin Transcript → List Message → ENNReal → Prop
  | .done _, _, _ => True
  | .reject, _, _ => True
  | .hear next, heard, bound =>
    ∀ message, (next message).errorsAtMost keyed (heard ++ [message]) bound
  | .coin _ next, heard, bound =>
    ∃ rest, keyed heard + rest ≤ bound ∧ ∀ value, (next value).errorsInside keyed heard rest

/-- The same for a hearing process inside a block whose error is counted already. -/
def errorsInside (keyed : List Message → ENNReal) :
    Hearing Message CoinType Coin Transcript → List Message → ENNReal → Prop
  | .done _, _, _ => True
  | .reject, _, _ => True
  | .hear next, heard, bound =>
    ∀ message, (next message).errorsAtMost keyed (heard ++ [message]) bound
  | .coin _ next, heard, bound => ∀ value, (next value).errorsInside keyed heard bound

end

end Hearing

/-- A hearing process is a monad: one ends with its transcript, and through a bind the hearing
of the transcript follows. -/
instance {Message CoinType : Type} {Coin : CoinType → Type} :
    Monad (Hearing Message CoinType Coin) where
  pure := .done
  bind := Hearing.bind

theorem Hearing.bind_assoc {Message CoinType : Type} {Coin : CoinType → Type} {α β γ : Type}
    (hearing : Hearing Message CoinType Coin α) (first : α → Hearing Message CoinType Coin β)
    (second : β → Hearing Message CoinType Coin γ) :
    (hearing.bind first).bind second = hearing.bind fun value => (first value).bind second := by
  induction hearing with
  | done _ => rfl
  | reject => rfl
  | hear next ih => simp only [Hearing.bind] at ih ⊢; congr 1; funext message; exact ih message
  | coin _ next ih => simp only [Hearing.bind] at ih ⊢; congr 1; funext value; exact ih value

theorem Hearing.bind_done {Message CoinType : Type} {Coin : CoinType → Type} {α : Type}
    (hearing : Hearing Message CoinType Coin α) : hearing.bind Hearing.done = hearing := by
  induction hearing with
  | done _ => rfl
  | reject => rfl
  | hear next ih => simp only [Hearing.bind] at ih ⊢; congr 1; funext message; exact ih message
  | coin _ next ih => simp only [Hearing.bind] at ih ⊢; congr 1; funext value; exact ih value

theorem Hearing.map_eq_bind {Message CoinType : Type} {Coin : CoinType → Type} {α β : Type}
    (change : α → β) (hearing : Hearing Message CoinType Coin α) :
    hearing.map change = hearing.bind fun value => .done (change value) := by
  induction hearing with
  | done _ => rfl
  | reject => rfl
  | hear next ih =>
    simp only [Hearing.map, Hearing.bind] at ih ⊢; congr 1; funext message; exact ih message
  | coin _ next ih =>
    simp only [Hearing.map, Hearing.bind] at ih ⊢; congr 1; funext value; exact ih value

instance {Message CoinType : Type} {Coin : CoinType → Type} :
    LawfulMonad (Hearing Message CoinType Coin) := LawfulMonad.mk'
  (id_map := fun hearing => Hearing.bind_done hearing)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun hearing first second => Hearing.bind_assoc hearing first second)

/-- A hearing process mapped and then followed by another is the process followed by the other
at the mapped transcript. -/
theorem Hearing.bind_map {Message CoinType : Type} {Coin : CoinType → Type} {α β γ : Type}
    (change : α → β) (after : β → Hearing Message CoinType Coin γ)
    (hearing : Hearing Message CoinType Coin α) :
    (hearing.map change).bind after = hearing.bind fun value => after (change value) := by
  rw [Hearing.map_eq_bind, Hearing.bind_assoc]
  rfl

/-- A hearing process with its transcript through two functions, one after the other. -/
theorem Hearing.map_map {Message CoinType : Type} {Coin : CoinType → Type} {α β γ : Type}
    (first : α → β) (second : β → γ) (hearing : Hearing Message CoinType Coin α) :
    (hearing.map first).map second = hearing.map (second ∘ first) := by
  rw [Hearing.map_eq_bind second, Hearing.bind_map, Hearing.map_eq_bind]
  rfl

/-- A hearing process with its transcript through the identity is the process. -/
theorem Hearing.map_id {Message CoinType : Type} {Coin : CoinType → Type} {α : Type}
    (hearing : Hearing Message CoinType Coin α) : hearing.map id = hearing := by
  rw [Hearing.map_eq_bind]
  exact Hearing.bind_done hearing

/-- A hearing process that draws no coin before it hears its first value: it ends, rejects or
hears. -/
def Hearing.HearsFirst {Message CoinType : Type} {Coin : CoinType → Type} {α : Type} :
    Hearing Message CoinType Coin α → Prop
  | .coin _ _ => False
  | _ => True

/-! ## A hearing process run with a speaker

A hearing process run with a speaker and a chooser of coins (`Hearing.spoken`) hears at each
value what the speaker says at the path so far, and draws at each coin what the chooser gives.
With its path (`Hearing.spokenPath`) the run carries the step from one process to the next: a
process followed by another runs the other from the path at which the first ended
(`Hearing.spoken_bind_spokenPath`), two speakers that agree wherever the process has not ended
run it alike (`Hearing.spokenPath_congr`), and after that path the process has ended
(`Hearing.after_spokenPath`). A number of values heard in turn (`hearList`) and lists of them
(`hearEach`), run with a speaker that says the item at the length of the path so far, hear those
items. -/

section Spoken

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}

/-- A hearing process run with a speaker and a chooser of coins: at a heard value the value
that the speaker says at the path so far, and at a coin the coin that the chooser gives. None
where the speaker has nothing to say or the process rejects. `before` is the path so far. -/
def Hearing.spoken (speak : Path Message CoinType Coin → Option Message)
    (choose : Path Message CoinType Coin → (type : CoinType) → Coin type) :
    Hearing Message CoinType Coin Transcript → Path Message CoinType Coin → Option Transcript
  | .done transcript, _ => some transcript
  | .reject, _ => none
  | .hear next, before =>
    match speak before with
    | some message => (next message).spoken speak choose (before ++ [.heard message])
    | none => none
  | .coin type next, before =>
    (next (choose before type)).spoken speak choose (before ++ [.coin type (choose before type)])

/-- Where a path runs a hearing process to its end, the transcript and the rest of the path
after the end; none where the path leaves the process or stops before its end. -/
def Hearing.after [DecidableEq CoinType] :
    Hearing Message CoinType Coin Transcript → Path Message CoinType Coin →
      Option (Transcript × Path Message CoinType Coin)
  | .done transcript, rest => some (transcript, rest)
  | .hear next, .heard message :: rest => (next message).after rest
  | .coin type next, .coin said value :: rest =>
    if same : said = type then (next (same ▸ value)).after rest else none
  | _, _ => none

/-- A hearing process run with a speaker and a chooser of coins, with its path: the path so far
and then what the process heard and drew, at its end, and the transcript. -/
def Hearing.spokenPath (speak : Path Message CoinType Coin → Option Message)
    (choose : Path Message CoinType Coin → (type : CoinType) → Coin type) :
    Hearing Message CoinType Coin Transcript → Path Message CoinType Coin →
      Option (Path Message CoinType Coin × Transcript)
  | .done transcript, before => some (before, transcript)
  | .reject, _ => none
  | .hear next, before =>
    match speak before with
    | some message => (next message).spokenPath speak choose (before ++ [.heard message])
    | none => none
  | .coin type next, before =>
    (next (choose before type)).spokenPath speak choose
      (before ++ [.coin type (choose before type)])

section Laws

variable (speak : Path Message CoinType Coin → Option Message)
  (choose : Path Message CoinType Coin → (type : CoinType) → Coin type)

/-- The run of a hearing process is its run with its path, without the path. -/
theorem Hearing.spoken_eq_spokenPath :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      hearing.spoken speak choose before = (hearing.spokenPath speak choose before).map Prod.snd
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.spoken, Hearing.spokenPath]
    cases speak before with
    | none => rfl
    | some message => exact Hearing.spoken_eq_spokenPath (next message) _
  | .coin type next, before => by
    simp only [Hearing.spoken, Hearing.spokenPath]
    exact Hearing.spoken_eq_spokenPath (next _) _

/-- A hearing process mapped, run with a speaker and a chooser, is the run mapped. -/
theorem Hearing.spoken_map (change : Transcript → Later) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      (hearing.map change).spoken speak choose before =
        (hearing.spoken speak choose before).map change
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.map, Hearing.spoken]
    cases speak before with
    | none => rfl
    | some message => exact Hearing.spoken_map change (next message) _
  | .coin type next, before => by
    simp only [Hearing.map, Hearing.spoken]
    exact Hearing.spoken_map change (next _) _

/-- A hearing process followed by another, run with a speaker and a chooser: the other one at
the transcript of the first, from the path at its end. -/
theorem Hearing.spoken_bind_spokenPath (after : Transcript → Hearing Message CoinType Coin Later) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      (hearing.bind after).spoken speak choose before =
        match hearing.spokenPath speak choose before with
        | some (path, transcript) => (after transcript).spoken speak choose path
        | none => none
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.bind, Hearing.spoken, Hearing.spokenPath]
    cases speak before with
    | none => rfl
    | some message => exact Hearing.spoken_bind_spokenPath after (next message) _
  | .coin type next, before => by
    simp only [Hearing.bind, Hearing.spoken, Hearing.spokenPath]
    exact Hearing.spoken_bind_spokenPath after (next _) _

/-- A run from a path is the run from the rest of it, with the speaker and the chooser told the
start. -/
theorem Hearing.spoken_shift (start : Path Message CoinType Coin) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      hearing.spoken speak choose (start ++ before) =
        hearing.spoken (fun path => speak (start ++ path)) (fun path => choose (start ++ path))
          before
  | .done _, _ => rfl
  | .reject, _ => rfl
  | .hear next, before => by
    simp only [Hearing.spoken]
    cases speak (start ++ before) with
    | none => rfl
    | some message =>
      dsimp only
      rw [List.append_assoc]
      exact Hearing.spoken_shift start (next message) _
  | .coin type next, before => by
    simp only [Hearing.spoken]
    rw [List.append_assoc]
    exact Hearing.spoken_shift start (next _) _

variable [DecidableEq CoinType]

/-- Two speakers that agree wherever a hearing process has not ended run it alike. `root` is
the process from the start, and `hearing` the process after `before`. -/
theorem Hearing.spokenPath_congr (root : Hearing Message CoinType Coin Transcript)
    (other : Path Message CoinType Coin → Option Message)
    (agree : ∀ path, root.after path = none → speak path = other path) :
    (hearing : Hearing Message CoinType Coin Transcript) → (before : Path Message CoinType Coin) →
      (∀ rest, root.after (before ++ rest) = hearing.after rest) →
        hearing.spokenPath speak choose before = hearing.spokenPath other choose before
  | .done _, _, _ => rfl
  | .reject, _, _ => rfl
  | .hear next, before, along => by
    have same : speak before = other before :=
      agree before (by simpa [Hearing.after] using along [])
    simp only [Hearing.spokenPath, same]
    cases other before with
    | none => rfl
    | some message =>
      exact Hearing.spokenPath_congr root other agree (next message) _ fun rest => by
        rw [List.append_assoc, along]
        simp [Hearing.after]
  | .coin type next, before, along => by
    simp only [Hearing.spokenPath]
    exact Hearing.spokenPath_congr root other agree (next _) _ fun rest => by
      rw [List.append_assoc, along]
      simp [Hearing.after]

/-- Where a run ends, the process ends after the path that it heard and drew, whatever comes
after. -/
theorem Hearing.after_spokenPath :
    (hearing : Hearing Message CoinType Coin Transcript) →
      (before path : Path Message CoinType Coin) → (transcript : Transcript) →
      hearing.spokenPath speak choose before = some (path, transcript) →
        ∃ own, path = before ++ own ∧ ∀ rest, hearing.after (own ++ rest) = some (transcript, rest)
  | .done _, before, path, transcript, ended => by
    simp only [Hearing.spokenPath, Option.some.injEq, Prod.mk.injEq] at ended
    obtain ⟨rfl, rfl⟩ := ended
    exact ⟨[], by simp, fun rest => by simp [Hearing.after]⟩
  | .reject, _, _, _, ended => by simp [Hearing.spokenPath] at ended
  | .hear next, before, path, transcript, ended => by
    simp only [Hearing.spokenPath] at ended
    cases said : speak before with
    | none => simp [said] at ended
    | some message =>
      simp only [said] at ended
      obtain ⟨own, rfl, ends⟩ := Hearing.after_spokenPath (next message) _ _ _ ended
      exact ⟨.heard message :: own, by simp, fun rest => by simpa [Hearing.after] using ends rest⟩
  | .coin type next, before, path, transcript, ended => by
    simp only [Hearing.spokenPath] at ended
    obtain ⟨own, rfl, ends⟩ := Hearing.after_spokenPath (next _) _ _ _ ended
    exact ⟨.coin type (choose before type) :: own, by simp,
      fun rest => by simpa [Hearing.after] using ends rest⟩

end Laws

/-- A number of values heard in turn, in order. -/
def hearList (count : Nat) : Hearing Message CoinType Coin (List Message) :=
  (List.replicate count ()).foldr (fun _ rest => .hear fun value => rest.map (value :: ·))
    (.done [])

theorem hearList_zero : hearList (Message := Message) (Coin := Coin) 0 = .done [] := rfl

theorem hearList_succ (count : Nat) :
    hearList (Message := Message) (Coin := Coin) (count + 1) =
      .hear fun value => (hearList count).map (value :: ·) := rfl

/-- Lists of values of given lengths heard in turn, in order. -/
def hearEach (counts : List Nat) : Hearing Message CoinType Coin (List (List Message)) :=
  counts.foldr (fun count rest => (hearList count).bind fun first => rest.map (first :: ·))
    (.done [])

/-- A number of values heard from a speaker that says the item at the length of the path so
far: the items from that length on. -/
theorem hearList_spoken (items : List Message)
    (choose : Path Message CoinType Coin → (type : CoinType) → Coin type) :
    (count : Nat) → (before : Path Message CoinType Coin) → before.length + count = items.length →
      (hearList count).spoken (fun path => items[path.length]?) choose before =
        some (items.drop before.length)
  | 0, before, total => by
    simp only [Nat.add_zero] at total
    simp [hearList_zero, Hearing.spoken, total]
  | count + 1, before, total => by
    have inside : before.length < items.length := by omega
    simp only [hearList_succ, Hearing.spoken, List.getElem?_eq_getElem inside]
    rw [Hearing.spoken_map, hearList_spoken items choose count _ (by simp; omega),
      List.length_append, List.length_singleton, List.drop_eq_getElem_cons inside]
    rfl

/-- A number of values heard from a speaker that says the item at the length of the path so
far, and then another process: the other process at the items heard, after them. -/
theorem hearList_bind_spoken (items : List Message)
    (choose : Path Message CoinType Coin → (type : CoinType) → Coin type)
    (after : List Message → Hearing Message CoinType Coin Later) :
    (count : Nat) → (before : Path Message CoinType Coin) → count ≤ items.length - before.length →
      ((hearList count).bind after).spoken (fun path => items[path.length]?) choose before =
        (after ((items.drop before.length).take count)).spoken (fun path => items[path.length]?)
          choose (before ++ ((items.drop before.length).take count).map .heard)
  | 0, before, _ => by simp [hearList_zero, Hearing.bind]
  | count + 1, before, total => by
    have inside : before.length < items.length := by omega
    simp only [hearList_succ, Hearing.bind, Hearing.spoken, List.getElem?_eq_getElem inside]
    rw [Hearing.bind_map, hearList_bind_spoken items choose _ count _ (by simp; omega)]
    have first : (items.drop before.length).take (count + 1) =
        items[before.length] :: (items.drop (before.length + 1)).take count := by
      rw [List.drop_eq_getElem_cons inside, List.take_succ_cons]
    simp only [List.length_append, List.length_singleton, first, List.map_cons,
      List.append_assoc, List.singleton_append]

/-- Lists heard in turn from a speaker that says the item at the length of the path so far,
where the items from there on are the lists one after another: the lists. -/
theorem hearEach_spoken (items : List Message)
    (choose : Path Message CoinType Coin → (type : CoinType) → Coin type) :
    (chunks : List (List Message)) → (before : Path Message CoinType Coin) →
      items.drop before.length = chunks.flatten →
      (hearEach (chunks.map List.length)).spoken (fun path => items[path.length]?) choose
        before = some chunks
  | [], _, _ => rfl
  | chunk :: rest, before, rests => by
    have total : chunk.length ≤ items.length - before.length := by
      have := congrArg List.length rests
      simp only [List.length_drop, List.flatten_cons, List.length_append] at this
      omega
    have taken : (items.drop before.length).take chunk.length = chunk := by
      rw [rests, List.flatten_cons, List.take_left]
    have dropped : items.drop (before ++ chunk.map Path.Step.heard).length = rest.flatten := by
      rw [List.length_append, List.length_map, ← List.drop_drop, rests, List.flatten_cons,
        List.drop_left]
    change ((hearList chunk.length).bind fun first =>
      (hearEach (rest.map List.length)).map (first :: ·)).spoken _ choose before = _
    rw [hearList_bind_spoken items choose _ chunk.length before total, taken, Hearing.spoken_map,
      hearEach_spoken items choose rest _ dropped]
    rfl

end Spoken

/-! ## Bounds on the values heard -/

section Heard

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}

/-- A bound on the values heard holds at every larger number. -/
theorem Hearing.heardAtMost_mono : (hearing : Hearing Message CoinType Coin Transcript) →
    (few many : Nat) → hearing.heardAtMost few → few ≤ many → hearing.heardAtMost many
  | .done _, _, _, _, _ => trivial
  | .reject, _, _, _, _ => trivial
  | .hear _, 0, _, bounded, _ => bounded.elim
  | .hear next, few + 1, many + 1, bounded, below => fun message =>
    heardAtMost_mono (next message) few many (bounded message) (by omega)
  | .hear _, _ + 1, 0, _, below => absurd below (by omega)
  | .coin _ next, few, many, bounded, below => fun value =>
    heardAtMost_mono (next value) few many (bounded value) below

/-- A change of the transcript keeps a bound on the values heard. -/
theorem Hearing.heardAtMost_map (change : Transcript → Later) :
    (hearing : Hearing Message CoinType Coin Transcript) → (count : Nat) →
      hearing.heardAtMost count → (hearing.map change).heardAtMost count
  | .done _, _, _ => trivial
  | .reject, _, _ => trivial
  | .hear _, 0, bounded => bounded.elim
  | .hear next, _ + 1, bounded => fun message =>
    heardAtMost_map change (next message) _ (bounded message)
  | .coin _ next, _, bounded => fun value => heardAtMost_map change (next value) _ (bounded value)

/-- Hearing other values, each read as a value or rejected, keeps a bound on the values
heard. -/
theorem Hearing.heardAtMost_reading {Other : Type} (read : Other → Option Message) :
    (hearing : Hearing Message CoinType Coin Transcript) → (count : Nat) →
      hearing.heardAtMost count → (hearing.reading read).heardAtMost count
  | .done _, _, _ => trivial
  | .reject, _, _ => trivial
  | .hear _, 0, bounded => bounded.elim
  | .hear next, count + 1, bounded => by
    simp only [Hearing.reading, Hearing.heardAtMost]
    intro other
    split
    · exact heardAtMost_reading read (next _) _ (bounded _)
    · trivial
  | .coin _ next, _, bounded => fun value =>
    heardAtMost_reading read (next value) _ (bounded value)

/-- A process and then another hear at most the sum of their bounds. -/
theorem Hearing.heardAtMost_bind (after : Transcript → Hearing Message CoinType Coin Later) (later : Nat)
    (bounded : ∀ transcript, (after transcript).heardAtMost later) :
    (hearing : Hearing Message CoinType Coin Transcript) → (count : Nat) →
      hearing.heardAtMost count → (hearing.bind after).heardAtMost (count + later)
  | .done transcript, count, _ =>
    heardAtMost_mono _ later _ (bounded transcript) (by omega)
  | .reject, _, _ => trivial
  | .hear _, 0, first => first.elim
  | .hear next, count + 1, first => by
    rw [Nat.add_right_comm]
    exact fun message => heardAtMost_bind after later bounded (next message) count (first message)
  | .coin _ next, count, first => fun value =>
    heardAtMost_bind after later bounded (next value) count (first value)

/-- Hearing a number of values in turn hears at most that number. -/
theorem hearList_heardAtMost :
    (count : Nat) → (hearList count : Hearing Message CoinType Coin _).heardAtMost count
  | 0 => trivial
  | count + 1 => fun _ => Hearing.heardAtMost_map _ _ count (hearList_heardAtMost count)

/-- Hearing lists of given lengths hears at most the sum of the lengths. -/
theorem hearEach_heardAtMost :
    (counts : List Nat) → (hearEach counts : Hearing Message CoinType Coin _).heardAtMost counts.sum
  | [] => trivial
  | count :: rest => by
    rw [List.sum_cons, Nat.add_comm count]
    have bound := Hearing.heardAtMost_bind (fun first => (hearEach rest).map (first :: ·)) rest.sum
      (fun _ => Hearing.heardAtMost_map _ _ _ (hearEach_heardAtMost rest)) (hearList count) count
      (hearList_heardAtMost count)
    rw [Nat.add_comm count] at bound
    exact bound

end Heard

/-- A draw is within a ratio at a hearing process: every event of the coins of its block has,
under a uniform seed, at most the ratio times its probability under uniform coins. A seed
that gives no coin adds nothing to the left side. -/
def DrawWithin {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Seed : Type}
    [∀ type, SampleableType (Coin type)] [SampleableType Seed]
    (draw : Nat → (type : CoinType) → Seed → Option (Coin type)) (ratio : ENNReal)
    (hearing : Hearing Message CoinType Coin Transcript) : Prop :=
  ∀ event : Path Message CoinType Coin → Prop,
    Pr{let seed ← $ᵗ Seed}[
      ∃ coins after, Hearing.blockFrom draw 0 hearing seed = some (coins, after) ∧ event coins] ≤
      ratio * Pr{let drawn ← Hearing.block hearing}[event drawn.1]

/-- The drawing of a model: the seed of a cell, the draw of each coin of a block from it, and
the ratio, held where a block starts, whatever is heard. -/
structure Drawing (CoinType : Type) (Coin : CoinType → Type)
    [∀ type, SampleableType (Coin type)] where
  Seed : Type
  [sampleable : SampleableType Seed]
  draw : Nat → (type : CoinType) → Seed → Option (Coin type)
  ratio : ENNReal
  within : ∀ {Message Transcript : Type} (hearing : Hearing Message CoinType Coin Transcript),
    hearing.atCoin = true → DrawWithin draw ratio hearing

attribute [instance] Drawing.sampleable

/-- A public-coin interaction: the hearing process of a claim, and which outputs the
decision accepts a transcript with. The decision reads no world: an interaction whose
decision asks one is a game's matter. -/
structure Interaction (Message CoinType : Type) (Coin : CoinType → Type)
    (Claim Transcript Output : Type) where
  hearing : Claim → Hearing Message CoinType Coin Transcript
  accepts : Claim → Transcript → Output → Prop

/-- The backward maps of a reduction of claims: a candidate witness after a step gives one
before it; a candidate at the empty path gives a witness of the claim; a witness of an
accepted output gives a candidate at the end. Each may give nothing. -/
structure Backward (Message CoinType : Type) (Coin : CoinType → Type)
    (Claim Output Witness OutputWitness Candidate : Type) where
  step : Claim → Path Message CoinType Coin → Path.Step Message CoinType Coin → Candidate →
    Option Candidate
  first : Claim → Candidate → Option Witness
  last : Claim → Path Message CoinType Coin → Output → OutputWitness → Option Candidate

namespace Backward

variable {Message CoinType : Type} {Coin : CoinType → Type}
  {Claim Output Witness OutputWitness Candidate : Type}

/-- The backward maps at other heard values, through a function to these. -/
def comap {Other : Type} (change : Other → Message)
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate) :
    Backward Other CoinType Coin Claim Output Witness OutputWitness Candidate where
  step := fun claim path step =>
    back.step claim (path.map (Path.Step.map change)) (step.map change)
  first := back.first
  last := fun claim path => back.last claim (path.map (Path.Step.map change))

/-- A candidate after a segment of a path taken back to the path before the segment. -/
def along (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (claim : Claim) : (before segment : Path Message CoinType Coin) → Candidate →
      Option Candidate
  | _, [], candidate => some candidate
  | before, step :: rest, candidate =>
    (along back claim (before ++ [step]) rest candidate).bind (back.step claim before step)

/-- The extractor of the maps: from a witness of the output of a path, the witness of the
claim that the maps give along the path. -/
def extract (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (claim : Claim) (path : Path Message CoinType Coin) (output : Output)
    (witness : OutputWitness) : Option Witness :=
  (back.last claim path output witness).bind fun candidate =>
    (back.along claim [] path candidate).bind (back.first claim)

end Backward

/-- The round-by-round notion of an interaction, for two relations, backward maps and an
error of each block. -/
structure RoundByRound {Message CoinType : Type} {Coin : CoinType → Type}
    [DecidableEq CoinType] [∀ type, SampleableType (Coin type)]
    {Claim Transcript Output Witness OutputWitness Candidate : Type}
    (interaction : Interaction Message CoinType Coin Claim Transcript Output)
    (relationIn : Claim → Witness → Prop) (relationOut : Output → OutputWitness → Prop)
    (back : Backward Message CoinType Coin Claim Output Witness OutputWitness Candidate)
    (error : Claim → Path Message CoinType Coin → ENNReal) where
  /-- The predicate on a claim, a path and a candidate witness. -/
  holds : Claim → Path Message CoinType Coin → Candidate → Prop
  start : ∀ claim candidate, holds claim [] candidate →
    ∃ witness, back.first claim candidate = some witness ∧ relationIn claim witness
  heard : ∀ claim path message candidate, holds claim (path ++ [.heard message]) candidate →
    ∃ before, back.step claim path (.heard message) candidate = some before ∧
      holds claim path before
  finish : ∀ claim path transcript output witness,
    (interaction.hearing claim).advance path = some (.done transcript) →
    interaction.accepts claim transcript output → relationOut output witness →
    ∃ candidate, back.last claim path output witness = some candidate ∧
      holds claim path candidate
  bound : ∀ claim path hearing,
    (interaction.hearing claim).advance path = some hearing → hearing.atCoin = true →
    Pr{let drawn ← hearing.block}[
      ∃ candidate, holds claim (path ++ drawn.1) candidate ∧
        ¬ ∃ before, back.along claim path drawn.1 candidate = some before ∧
          holds claim path before] ≤ error claim path

end

end Demonstrandum
