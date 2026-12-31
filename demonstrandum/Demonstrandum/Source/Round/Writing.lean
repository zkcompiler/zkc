module

public import Demonstrandum.Source.Round.Ideal
public import Demonstrandum.Source.Round.Steps
public import Demonstrandum.Bridge.Program.Samples
public import Demonstrandum.Bridge.Program.Speaking

/-!
# How what a group says is written

A round is heard through a reading (`Round.Reading`): the value that a message says at a type, and
what stands behind one heard as a handle. **A writing is its dual** (`Round.Writing`). It is how the
operations of a group that speaks become messages, with the number of the messages that the group
committed as its state, and it is given with the reading that hears what it writes.

A round needs two of them, and the prover of a round is one theorem over any
(`Demonstrandum.Source.Round.Prover`):

- **over universal values** (`Round.Writing.values`), where a message is the value it says. The
  rules of a call and of a loop, and a line that commits to nothing, are over it. Nothing is
  committed there;
- **at names over chunks** (`Round.Writing.sent`, in `Demonstrandum.Source.Round.Sent`), where a
  value is said as its chunk and a committed message as its payload in the clear. The route of a
  commitment is over it.

**What a writing owes** is said entry by entry of the wire (`Round.Writing.Writes`). A value said at
a type is a message that reads back as that value. A payload committed at a label is a message
behind which that payload stands, and the group is given the handle whose name is the number of the
payloads committed before it. That a coin is awaited is a law of every writing. So a writing that
serves some labels alone, or that reads back at some types alone, is one, and a round asks of it
what is on its own wire.

What stands behind a handle for the reading is not always a payload: it may be a payload with the
fact that its label is served, and over universal values it is a name with no payload. `payloads`
takes the payloads out of what stands behind messages, and a query is answered as they answer it.
So a query that is answered stays answered as more is committed (`Round.Writing.grows`).

**The run of a process at a writing** (`Round.Writing.run`) is the process at a tape of samples,
with its operations written. It goes on from the number of payloads committed before it and returns
the number after it. A step of the group is a leaf of a speaker and then the run of what follows it
(`Round.Writing.run_say`, `Round.Writing.run_coin`), or nothing where it samples
(`Round.Writing.run_sample`).
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary}

/-- **How what a group says is written as messages**, and how they are read.

- `speak` answers an operation of the group with what it puts on the wire. Its state is the number
  of the payloads that the group committed.
- `reading` and `behind` are how the round reads what is written.
- `payloads` are the payloads that stand behind messages, one part after the other (`append`), and a
  query is answered as they answer it (`answers`).
- `awaits`: at the draw of a challenge the coin of its type is awaited. -/
structure Writing (I : Interpretation v) (Message : Type) (At : OracleLabel → Type) where
  speak : QueryImpl (signature I) (StateT Nat (Speaking (signature I) Message (CoinOf I)))
  reading : Reading I Message At
  behind : Behind I At
  payloads : Handles OracleLabel At → Handles OracleLabel (PayloadOf I)
  append : ∀ before more, payloads (before ++ more) = payloads before ++ payloads more
  answers : ∀ before, behind.answers before = (Behind.payloads I.read).answers (payloads before)
  awaits : ∀ (operation : Operation I)
    (coin : GroundTy.isCoin v.coinType operation.reply = true) (count : Nat),
    operation.declaration.key = Core.getCoin.key →
    (speak (.inl operation)).run count =
      (·, count) <$> Speaking.await (⟨operation.reply, coin⟩ : CoinTypeOf v)

variable {I : Interpretation v} {Message : Type} {At : OracleLabel → Type}

/-- **What a writing owes of an entry of the wire.**

- Of a value said, where its type is of data: sending a value of the type is one message, the
  reading reads it back, and nothing is committed.
- Of a committed message: committing to a payload of the label is one message. After the messages
  `before` it, something stands behind it, whose payload is the one committed and whose name is the
  number of the payloads before it. The group is given the handle of that name.

Of a challenge and of a row it owes nothing here: that is the law `awaits`. -/
def Writing.Writes (writing : Writing I Message At) : Entry → Prop
  | .said type => type.isData = true → ∀ (value : El I.carrier type) (operation : Operation I),
      operation.declaration.key = Core.send.key →
      encodeAll I.carrier _ operation.arguments = [encode I.carrier type value] →
      ∀ count, ∃ message reply,
        (writing.speak (.inl operation)).run count =
          (Speaking.say message >>= fun _ => pure (reply, count)) ∧
        writing.reading.said type message = some value
  | .committed label => ∀ (kind : Key) (operation : Operation I),
      operation.declaration.key = .ofKind kind .send → operation.label kind = label →
      ∀ payload : PayloadOf I label,
      encodeAll I.carrier _ operation.arguments = [encode I.carrier _ payload] →
      ∀ before : Handles OracleLabel At, ∃ message reply stood,
        (writing.speak (.inl operation)).run (writing.payloads before).length =
          (Speaking.say message >>= fun _ =>
            pure (reply, (writing.payloads before).length + 1)) ∧
        encode I.carrier operation.reply reply =
          handleAt label (writing.payloads before).length ∧
        writing.reading.committed before label message = some stood ∧
        writing.behind.name before label stood = (writing.payloads before).length ∧
        writing.payloads [⟨label, stood⟩] = [⟨label, payload⟩]
  | .drawn _ | .row _ _ => True

/-- **The run of a process at a writing**: at a tape of samples and after a number of payloads
committed, what the process does with its operations written as messages. It returns the number of
the payloads committed after it too. -/
def Writing.run (writing : Writing I Message At) (tape : Tape I) {α : Type}
    (process : Process I α) (count : Nat) : Speaking (signature I) Message (CoinOf I) (α × Nat) :=
  (simulateQ writing.speak (resolved I tape process)).run count

/-- **Over universal values**: a message is the value it says (`Demonstrandum.classify`), and
nothing is committed. -/
def Writing.values (I : Interpretation v) : Writing I (Val I.carrier) (Name OracleLabel) where
  speak := ⟨fun asked => StateT.mk fun count => (·, count) <$> classify I asked⟩
  reading := .names (decode I.carrier)
  behind := .names (nothingKnown I)
  payloads _ := []
  append _ _ := rfl
  answers _ := by
    show nothingKnown I = _
    unfold nothingKnown Behind.payloads
    congr 1
  awaits operation coin count hears := by
    show (·, count) <$> classify I (.inl operation) = _
    rw [classify_getCoin operation hears coin]
    rfl

end

public section

variable {v : Vocabulary} {I : Interpretation v} {Message : Type} {At : OracleLabel → Type}

/-! ## What is committed answers more and more -/

/-- What payloads answer they answer as more is committed after them. -/
theorem payloads_grows {Payload : OracleLabel → Type}
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (before more : Handles OracleLabel Payload) :
    ((Behind.payloads read).answers before).Grows
      ((Behind.payloads read).answers (before ++ more)) := by
  intro asked answer found
  simp only [Behind.payloads] at found ⊢
  cases here : before[asked.2.1]? with
  | none => simp [here] at found
  | some held =>
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1, here]
    simpa only [here] using found

/-- The messages committed at the end of a wire are those before it and then others. -/
theorem committed_after : (wire : List Entry) → (before : Handles OracleLabel At) →
    (values : Values I At wire) → ∃ more, committed wire before values = before ++ more
  | [], _, _ => ⟨[], (List.append_nil _).symm⟩
  | .committed label :: rest, before, values => by
    obtain ⟨more, same⟩ := committed_after rest (before ++ [⟨label, values.1⟩]) values.2
    exact ⟨⟨label, values.1⟩ :: more, by simpa [committed] using same⟩
  | .said _ :: rest, before, values | .drawn _ :: rest, before, values
  | .row _ _ :: rest, before, values => committed_after rest before values.2

/-- **What answers a query before some entries of a wire answers it after them**, at a writing. -/
theorem Writing.grows (writing : Writing I Message At) (wire : List Entry)
    (before : Handles OracleLabel At) (values : Values I At wire) :
    (writing.behind.answers before).Grows
      (writing.behind.answers (committed wire before values)) := by
  obtain ⟨more, same⟩ := committed_after wire before values
  rw [same, writing.answers, writing.answers, writing.append]
  exact payloads_grows _ _ _

/-- Where nothing is committed there is no payload. -/
theorem Writing.payloads_nil (writing : Writing I Message At) : writing.payloads [] = [] := by
  have twice := congrArg List.length (writing.append [] [])
  rw [List.append_nil, List.length_append] at twice
  exact List.eq_nil_of_length_eq_zero (by omega)

/-! ## The run of a process, step by step -/

section Runs

variable (writing : Writing I Message At) (tape : Tape I) {α β : Type}

theorem Writing.run_pure (value : α) (count : Nat) :
    writing.run tape (pure value) count = pure (value, count) := by
  unfold Writing.run
  rw [resolved_pure, simulateQ_pure, StateT.run_pure]

/-- A run whose result goes through a function. -/
theorem Writing.run_map (change : α → β) (process : Process I α) (count : Nat) :
    writing.run tape (change <$> process) count =
      (fun ended => (change ended.1, ended.2)) <$> writing.run tape process count := by
  unfold Writing.run
  rw [resolved_map, simulateQ_map, StateT.run_map]

/-- **An operation written as one message**: the message said, and then what follows the reply,
after the payloads that the writing counts then. -/
theorem Writing.run_say {operation : Operation I}
    (other : operation.declaration.key ≠ Core.sample.key) {count later : Nat} {message : Message}
    {reply : El I.carrier operation.reply}
    (written : (writing.speak (.inl operation)).run count =
      (Speaking.say message >>= fun _ => pure (reply, later)))
    (next : (signature I).Range (.inl operation) → Process I α) :
    writing.run tape (liftM ((signature I).query (.inl operation)) >>= next) count =
      (Speaking.say message >>= fun _ => writing.run tape (next reply) later) := by
  unfold Writing.run
  rw [resolved_other operation other, run_simulateQ_query_bind]
  exact (congrArg (· >>= _) written).trans
    ((bind_assoc _ _ _).trans (bind_congr fun _ => pure_bind _ _))

/-- **A coin awaited**: the coin of the type of the reply, and then what follows it. -/
theorem Writing.run_coin {operation : Operation I}
    (hears : operation.declaration.key = Core.getCoin.key)
    (coin : GroundTy.isCoin v.coinType operation.reply = true)
    (next : (signature I).Range (.inl operation) → Process I α) (count : Nat) :
    writing.run tape (liftM ((signature I).query (.inl operation)) >>= next) count =
      (Speaking.await ⟨operation.reply, coin⟩ >>= fun value : El I.carrier operation.reply =>
        writing.run tape (next value) count) := by
  have other : operation.declaration.key ≠ Core.sample.key := by
    rw [hears]
    decide
  unfold Writing.run
  rw [resolved_other operation other, run_simulateQ_query_bind]
  exact (congrArg (· >>= _) (writing.awaits operation coin count hears)).trans
    (bind_map_left _ _ _)

/-- **A sample** is the value of the tape at its first place, and what follows it is run at the tape
after that place. Nothing is written. -/
theorem Writing.run_sample {operation : Operation I}
    (asks : operation.declaration.key = Core.sample.key)
    (coin : GroundTy.isCoin v.coinType operation.reply = true)
    (next : (signature I).Range (.inl operation) → Process I α) (count : Nat) :
    writing.run tape (liftM ((signature I).query (.inl operation)) >>= next) count =
      writing.run tape.rest (next (tape 0 ⟨operation.reply, coin⟩)) count := by
  unfold Writing.run
  rw [resolved_sample operation asks coin]

end Runs

/-! ## Over universal values -/

/-- An operation at the key of a send is a send, and the empty tuple reads as its reply. -/
theorem sends_reply (operation : Operation I) (sends : operation.declaration.key = Core.send.key) :
    ∃ reply, decode I.carrier operation.reply (.tuple []) = some reply := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  have same := declaration_of_key Core.send declaration naturals types admitted rfl
    (by simp only at sends; simp [sends])
  subst same
  exact ⟨_, rfl⟩

/-- **Over universal values every value said is written.** -/
theorem Writing.values_said (type : GroundTy) : (Writing.values I).Writes (.said type) := by
  intro _ value operation sends given count
  obtain ⟨reply, replied⟩ := sends_reply operation sends
  have sent : sentValue I operation = some (encode I.carrier type value) := by
    unfold sentValue
    rw [given]
  refine ⟨encode I.carrier type value, reply, ?_, decode_encode I.carrier type value⟩
  show (·, count) <$> classify I (.inl operation) = _
  rw [classify_send operation sends sent replied]
  rfl

/-- **Over universal values every entry of the wire of a round that commits to nothing is
written.** -/
theorem Writing.values_writes {root : ResolvedDescription} (plain : isPlain root = true)
    {sizes : List Nat} : ∀ entry ∈ wire root sizes, (Writing.values I).Writes entry := by
  have entries : (steps : List Local) → (∀ step ∈ steps, isPlainStep step = true) →
      ∀ entry ∈ wireOf (scaleOf root sizes) steps, (Writing.values I).Writes entry := by
    intro steps
    induction steps with
    | nil => intro _ entry member; exact nomatch member
    | cons step rest later =>
      intro each entry member
      have after := later fun other inside => each other (.tail _ inside)
      cases step with
      | hear type =>
        rcases List.mem_cons.mp member with rfl | member
        · exact Writing.values_said _
        · exact after entry member
      | given type =>
        rcases List.mem_cons.mp member with rfl | member
        · trivial
        · exact after entry member
      | shared | check => exact after entry member
      | loop count carried over round =>
        obtain ⟨body, _, _, same, _⟩ := eq_row (each _ (.head _))
        cases same
        rcases List.mem_cons.mp member with rfl | member
        · trivial
        · exact after entry member
      | _ => exact absurd (each _ (.head _)) (by simp [isPlainStep, isRow])
  exact entries _ (plain_of_isPlain plain)

/-- The run of a process over universal values is the process at the tape, read at the wire
(`Demonstrandum.classify`), and nothing is committed. -/
theorem Writing.values_run (tape : Tape I) {α : Type} (process : Process I α) (count : Nat) :
    (Writing.values I).run tape process count =
      (·, count) <$> simulateQ (classify I) (resolved I tape process) := by
  unfold Writing.run
  generalize resolved I tape process = taken
  induction taken using OracleComp.inductionOn with
  | pure value => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind node rest hypothesis =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    show ((·, count) <$> classify I node) >>= _ = _
    rw [bind_map_left]
    exact bind_congr hypothesis

end

end Demonstrandum.Source.Round
