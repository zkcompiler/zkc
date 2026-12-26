module

public import Demonstrandum.Theory.Interaction

/-!
# Oracle messages

An oracle message is heard as a handle, and the decision asks positions of it. What is heard
is then a plain value or a handle with its label: the kind of the message at its static
values. A handle is typed by its label, so a decision asks a handle at its own label only.

Code runs at one representation of handles: names. Every other representation is a
construction from the interaction at names. The hearing process hears a handle of the
representation where a name was heard, gives the program the position of the handle among
the handles heard so far as its name, and keeps the handles heard; the decision asks a name,
which is asked of the handle at that position, and a name that no handle of that label has
is a rejection. So the program reads nothing inside a handle, whatever the representation.

Three representations are used. A payload, with a salt that the queries do not read, is the
ideal one: the decision's queries are answered by reading the payload, the interaction has a
decision that reads no world, and the general theory applies to it as it stands. The salt
keeps apart two messages of one payload that a commitment tells apart. A commitment is the
representation of a compiled interaction. A name is the representation of an honest run,
where a world holds what was sent.

An interaction whose decision asks is the common form: the decision is a process over
oracles, and what answers them is a game's matter.

SKELETON: real. Owed: a claim that holds handles; the hearing process of a program with the
label of each handle.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-- What is heard where a message may be an oracle message: a plain value, or a handle with
its label. -/
inductive Heard (Plain Label : Type) (Handle : Label → Type) : Type where
  | plain (value : Plain)
  | oracle (label : Label) (handle : Handle label)

instance {Plain Label : Type} {Handle : Label → Type} [DecidableEq Plain] [DecidableEq Label]
    [∀ label, DecidableEq (Handle label)] : DecidableEq (Heard Plain Label Handle)
  | .plain first, .plain second =>
    if same : first = second then isTrue (same ▸ rfl)
    else isFalse fun equal => same (by cases equal; rfl)
  | .oracle label first, .oracle other second =>
    if labels : label = other then by
      subst labels
      exact if same : first = second then isTrue (same ▸ rfl)
        else isFalse fun equal => same (by cases equal; rfl)
    else isFalse fun equal => labels (by cases equal; rfl)
  | .plain _, .oracle _ _ => isFalse nofun
  | .oracle _ _, .plain _ => isFalse nofun

/-- Handles with their labels, in the order in which they were heard. -/
abbrev Handles (Label : Type) (Handle : Label → Type) : Type := List ((label : Label) × Handle label)

/-- The handles among heard values, in order. -/
def Heard.handles {Plain Label : Type} {Handle : Label → Type} :
    List (Heard Plain Label Handle) → Handles Label Handle
  | [] => []
  | .plain _ :: rest => Heard.handles rest
  | .oracle label handle :: rest => ⟨label, handle⟩ :: Heard.handles rest

/-- The queries of a decision: a position of a handle, asked at the handle's label. -/
abbrev Queries (Label : Type) (Handle Position Reply : Label → Type) :
    OracleSpec ((label : Label) × Handle label × Position label) := fun asked => Reply asked.1

/-- An interaction whose decision asks: the hearing process of a claim, and the decision as
a process over oracles that gives an output or rejects. -/
structure AskingInteraction (Message CoinType : Type) (Coin : CoinType → Type) {ι : Type}
    (asks : OracleSpec.{0, 0} ι) (Claim Transcript Output : Type) where
  hearing : Claim → Hearing Message CoinType Coin Transcript
  decision : Claim → Transcript → OptionT (OracleComp asks) Output

/-- An interaction whose decision asks, with what it asks answered by a function: the
decision reads no world. -/
def AskingInteraction.answered {Message CoinType : Type} {Coin : CoinType → Type} {ι : Type}
    {asks : OracleSpec.{0, 0} ι} {Claim Transcript Output : Type}
    (interaction : AskingInteraction Message CoinType Coin asks Claim Transcript Output)
    (answers : QueryImpl asks Id) : Interaction Message CoinType Coin Claim Transcript Output where
  hearing := interaction.hearing
  accepts := fun claim transcript output =>
    (simulateQ answers (interaction.decision claim transcript).run).run = some output

/-- An interaction at claims read through a map: the hearing and the decision at the claim that
each reads as. A tag of a line is a claim whose part that the interaction reads is the claim. -/
def AskingInteraction.comap {Message CoinType : Type} {Coin : CoinType → Type} {ι : Type}
    {asks : OracleSpec.{0, 0} ι} {Claim Transcript Output Other : Type} (change : Other → Claim)
    (interaction : AskingInteraction Message CoinType Coin asks Claim Transcript Output) :
    AskingInteraction Message CoinType Coin asks Other Transcript Output where
  hearing := fun other => interaction.hearing (change other)
  decision := fun other => interaction.decision (change other)

/-- A decision with what it asks answered by a handler that may reject. -/
def decideWith {ι κ : Type} {asks : OracleSpec.{0, 0} ι} {into : OracleSpec.{0, 0} κ} {α : Type}
    (handler : QueryImpl asks (OptionT (OracleComp into)))
    (decision : OptionT (OracleComp asks) α) : OptionT (OracleComp into) α :=
  OptionT.mk (Option.join <$> (simulateQ handler decision.run).run)

section Named

variable {Plain Label CoinType : Type} {Coin : CoinType → Type} {Position Reply : Label → Type}
  {Claim View Output : Type}

/-- The representation of handles in code: a name. -/
abbrev Name (Label : Type) : Label → Type := fun _ => Nat

/-- An interaction with oracle messages as code has it: a handle is a name. -/
abbrev NamedInteraction (Plain Label CoinType : Type) (Coin : CoinType → Type)
    (Position Reply : Label → Type) (Claim View Output : Type) : Type :=
  AskingInteraction (Heard Plain Label (Name Label)) CoinType Coin
    (Queries Label (Name Label) Position Reply) Claim View Output

/-- What is heard with a name in the place of its handle. -/
def Heard.named {Handle : Label → Type} (name : Nat) :
    Heard Plain Label Handle → Heard Plain Label (Name Label)
  | .plain value => .plain value
  | .oracle label _ => .oracle label name

/-- A hearing process at names heard at another representation: the name of a handle is its
position among the handles heard, and the handles heard are kept with the view. `table` are
the handles heard so far. -/
def Hearing.positioned {Handle : Label → Type} (table : Handles Label Handle) :
    Hearing (Heard Plain Label (Name Label)) CoinType Coin View →
      Hearing (Heard Plain Label Handle) CoinType Coin (View × Handles Label Handle)
  | .done view => .done (view, table)
  | .reject => .reject
  | .hear next => .hear fun message =>
    Hearing.positioned (table ++ Heard.handles [message]) (next (message.named table.length))
  | .coin type next => .coin type fun value => Hearing.positioned table (next value)

/-- A hearing process at names, positioned, hears what it hears; followed by a process that
hears at most `later` values at every transcript whose handles are at most `count` more than
the handles it was positioned with, it hears at most `count + later` values. -/
theorem Hearing.heardAtMost_positioned_bind {Handle : Label → Type} {Later : Type}
    (after : View × Handles Label Handle → Hearing (Heard Plain Label Handle) CoinType Coin Later)
    (later : Nat) :
    (hearing : Hearing (Heard Plain Label (Name Label)) CoinType Coin View) →
    (table : Handles Label Handle) → (count : Nat) → hearing.heardAtMost count →
    (∀ view (handles : Handles Label Handle), handles.length ≤ table.length + count →
      (after (view, handles)).heardAtMost later) →
    ((hearing.positioned table).bind after).heardAtMost (count + later)
  | .done view, table, count, _, bounded =>
    Hearing.heardAtMost_mono _ later _ (bounded view table (by omega)) (by omega)
  | .reject, _, _, _, _ => trivial
  | .hear _, _, 0, heard, _ => heard.elim
  | .hear next, table, count + 1, heard, bounded => by
    rw [show count + 1 + later = count + later + 1 by omega]
    intro message
    refine Hearing.heardAtMost_positioned_bind after later _ _ count
      (heard (message.named table.length)) fun view handles below => bounded view handles ?_
    have grown : (table ++ Heard.handles [message]).length ≤ table.length + 1 := by
      cases message <;> simp [Heard.handles]
    omega
  | .coin _ next, table, count, heard, bounded => fun value =>
    Hearing.heardAtMost_positioned_bind after later (next value) table count (heard value) bounded

/-- A query at a name asked of the handle at that position; a rejection where no handle of
that label is there. -/
def byPosition [DecidableEq Label] {Handle : Label → Type} (table : Handles Label Handle) :
    QueryImpl (Queries Label (Name Label) Position Reply)
      (OptionT (OracleComp (Queries Label Handle Position Reply))) :=
  ⟨fun asked =>
    match table[asked.2.1]? with
    | some ⟨label, handle⟩ =>
      if same : label = asked.1 then
        OptionT.lift (liftM ((Queries Label Handle Position Reply).query
          ⟨asked.1, same ▸ handle, asked.2.2⟩))
      else failure
    | none => failure⟩

/-- The interaction at a representation of handles, from the interaction at names. -/
def NamedInteraction.over [DecidableEq Label]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (Handle : Label → Type) :
    AskingInteraction (Heard Plain Label Handle) CoinType Coin
      (Queries Label Handle Position Reply) Claim (View × Handles Label Handle) Output where
  hearing := fun claim => (names.hearing claim).positioned []
  decision := fun claim transcript =>
    decideWith (byPosition transcript.2) (names.decision claim transcript.1)

/-- A payload with a salt, as a representation of handles. -/
abbrev Salted (Salt Payload : Label → Type) : Label → Type := fun label =>
  Salt label × Payload label

/-- A handle of a payload with no salt. -/
abbrev Provider.Unsalted {Label : Type} (Payload : Label → Type) : Label → Type :=
  Salted (fun _ => Unit) Payload

/-- What is heard with each handle through a map of handles. -/
def Heard.mapHandle {Handle Other : Label → Type} (change : ∀ label, Handle label → Other label) :
    Heard Plain Label Handle → Heard Plain Label Other
  | .plain value => .plain value
  | .oracle label handle => .oracle label (change label handle)

/-- Handles through a map of handles. -/
def Handles.mapHandle {Handle Other : Label → Type} (change : ∀ label, Handle label → Other label)
    (table : Handles Label Handle) : Handles Label Other :=
  table.map fun entry => ⟨entry.1, change entry.1 entry.2⟩

/-- What is heard at salted payloads, with no salt. -/
def Heard.unsalted {Salt Payload : Label → Type} :
    Heard Plain Label (Salted Salt Payload) → Heard Plain Label (Salted (fun _ => Unit) Payload) :=
  Heard.mapHandle fun _ handle => ((), handle.2)

/-- Handles at salted payloads, with no salt. -/
def Handles.unsalted {Salt Payload : Label → Type} (table : Handles Label (Salted Salt Payload)) :
    Handles Label (Salted (fun _ => Unit) Payload) :=
  Handles.mapHandle (fun _ handle => ((), handle.2)) table

/-- Queries of salted payloads answered by reading the payload. -/
def reads {Salt Payload : Label → Type}
    (read : (label : Label) → Payload label → Position label → Reply label) :
    QueryImpl (Queries Label (Salted Salt Payload) Position Reply) Id :=
  ⟨fun asked => read asked.1 asked.2.1.2 asked.2.2⟩

/-- The ideal interaction: a handle is a payload with a salt, and the decision reads the
payloads. -/
def NamedInteraction.ideal [DecidableEq Label]
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (Salt : Label → Type) {Payload : Label → Type}
    (read : (label : Label) → Payload label → Position label → Reply label) :
    Interaction (Heard Plain Label (Salted Salt Payload)) CoinType Coin Claim
      (View × Handles Label (Salted Salt Payload)) Output :=
  (names.over (Salted Salt Payload)).answered (reads read)

/-- An interaction at names that says only whether it accepts: the decision with its output
forgotten. Soundness reads nothing else of a decision. -/
def NamedInteraction.acceptance
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output) :
    NamedInteraction Plain Label CoinType Coin Position Reply Claim View Unit where
  hearing := names.hearing
  decision := fun claim view => (fun _ => ()) <$> names.decision claim view

/-- An interaction at names with no output is the interaction that says whether it accepts. -/
theorem NamedInteraction.acceptance_unit
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Unit) :
    names.acceptance = names := by
  obtain ⟨hearing, decision⟩ := names
  simp only [NamedInteraction.acceptance, AskingInteraction.mk.injEq, true_and]
  funext claim view
  exact id_map (decision claim view)

end Named

/-- A decision with its output changed, its queries answered by a handler, is the decision
answered with its output changed. -/
theorem decideWith_map {ι κ : Type} {asks : OracleSpec.{0, 0} ι} {into : OracleSpec.{0, 0} κ}
    {α β : Type} (handler : QueryImpl asks (OptionT (OracleComp into))) (change : α → β)
    (decision : OptionT (OracleComp asks) α) :
    decideWith handler (change <$> decision) = change <$> decideWith handler decision := by
  apply OptionT.ext
  simp only [decideWith, OptionT.run_mk, OptionT.run_map, simulateQ_map, Functor.map_map]
  congr 1
  funext found
  rcases found with _ | _ | value <;> rfl

end

end Demonstrandum
