module

public import Demonstrandum.Source.Round

/-!
# A round at what is kept

The code of a description hears the names of handles, and what it asks of a name is answered by
what is kept of what has been heard (`Keeping`). A reader of the round has something else behind a
handle: an author has its payload (`Round.Behind`). `Round.Keeps` says when the two are of one
run: what is kept stands for the messages committed so far, each step reads alike on both sides,
and what is kept answers as what stands behind the handles does.

Two keepings are of a run so. With answers given beforehand a handle is its name
(`Round.keeps_names`), and at the payloads heard its payload stands behind it
(`Round.keeps_payloads`).

Then the hearing of a round at the names, at what is kept, is in step with its hearing at what
stands behind the handles (`Round.hears_keeping`): the transcripts have the same entries, and what
is kept at the end stands for the messages committed. It is one induction over the steps of a
round, for every keeping.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {At : OracleLabel → Type}
  {Message Inner Kept : Type}

/-- **What is kept is of the run that a reader of the round has.** `stands` says that what is kept
stands for the messages committed so far. There a message says at a type of data what the program
hears of it, and nothing more is committed; a message heard as a handle of a label is heard so by
the program, by the name that the reader has for it, and is committed; and the queries have the
same answers. -/
structure Keeps (read : Reader I Inner) (keeping : Keeping I Inner Message Kept)
    (reading : Reading I Message At) (behind : Behind I At)
    (stands : Kept → Handles OracleLabel At → Prop) : Prop where
  said : ∀ {kept before type message}, stands kept before → type.isData = true →
    reading.said type message = read type (keeping.hears kept message)
  after_said : ∀ {kept before type message value}, stands kept before → type.isData = true →
    reading.said type message = some value → stands (keeping.after kept message) before
  committed : ∀ {kept before label message}, stands kept before →
    (reading.committed before label message).map (behind.name before label) =
      (Reading.names read).committed [] label (keeping.hears kept message)
  after_committed : ∀ {kept before label message value}, stands kept before →
    reading.committed before label message = some value →
      stands (keeping.after kept message) (before ++ [⟨label, value⟩])
  answers : ∀ {kept before}, stands kept before → keeping.answers kept = behind.answers before

/-- With answers given beforehand, a handle is its name. -/
theorem keeps_names (read : Reader I Message) (answers : QueryImpl (Asks I) Id) :
    Keeps read (fixedAnswers Message answers) (Reading.names read)
      (Behind.names ⟨fun asked => some (answers asked)⟩) fun _ _ => True where
  said _ _ := rfl
  after_said _ _ _ := trivial
  committed {_ _ label message} _ := by
    change Option.map id _ = _
    rw [Option.map_id]
    rfl
  after_committed _ _ := trivial
  answers _ := rfl

variable {Plain : Type} {Salt Payload : OracleLabel → Type}

/-- The payloads of a table, their salts forgotten. -/
def payloadsOf (table : Handles OracleLabel (Salted Salt Payload)) : Handles OracleLabel Payload :=
  table.map fun held => ⟨held.1, held.2.2⟩

/-- A handle of a label is no data. -/
theorem ne_handleOf_of_isData {type : GroundTy} (data : type.isData = true) (label : OracleLabel) :
    type ≠ handleOf label := by
  rintro rfl
  simp [GroundTy.isData] at data

/-- **At the payloads heard, the payload of a message stands behind its handle**, at a reader that
hears handles and plain values. -/
theorem keeps_payloads {read : Reader I (Heard Plain OracleLabel (Name OracleLabel))}
    (handles : HearsHandles read) (plain : HearsPlain read)
    (payloads : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label) :
    Keeps read (payloadsHeard Plain Salt payloads) (Reading.payloads Salt read)
      (Behind.payloads payloads) fun table before => payloadsOf table = before where
  said {table _ type message} _ data := by
    cases message with
    | plain chunk => rfl
    | oracle label held =>
      cases found : read type (.oracle label table.length) with
      | none => exact found.symm
      | some value =>
        obtain ⟨_, absent⟩ := plain type _ value (ne_handleOf_of_isData data) found
        cases absent
  after_said {table _ type message value} stands data found := by
    cases message with
    | plain chunk =>
      subst stands
      simp [payloadsHeard, Heard.handles]
    | oracle label held => cases found
  committed {table before label message} stands := by
    subst stands
    have count : (payloadsOf table).length = table.length := List.length_map _
    cases message with
    | plain chunk =>
      cases found : read (handleOf label) (.plain chunk) with
      | none =>
        change none = (read (handleOf label) (.plain chunk)).map _
        rw [found]
        rfl
      | some value => cases handles label _ value found
    | oracle other held =>
      change ((if same : other = label then _ else none : Option (Payload label)).map _) =
        (read (handleOf label) (.oracle other table.length)).map _
      by_cases same : other = label
      · subst same
        simp only [dite_true, Option.map_map]
        rw [count]
        cases found : read (handleOf other) (.oracle other table.length) with
        | none => rfl
        | some value =>
          have name := eq_of_heq (Heard.oracle.inj (handles other _ value found)).2
          exact congrArg some (count.trans name)
      · rw [dite_eq_right same]
        cases found : read (handleOf label) (.oracle other table.length) with
        | none => rfl
        | some value => exact absurd (Heard.oracle.inj (handles label _ value found)).1 same
  after_committed {table before label message value} stands found := by
    subst stands
    cases message with
    | plain chunk => cases found
    | oracle other held =>
      change (if same : other = label then _ else none) = some value at found
      split at found
      · rename_i same
        subst same
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
        simp [payloadsHeard, Heard.handles, payloadsOf]
      · cases found
  answers {table before} stands := by
    subst stands
    refine congrArg QueryImpl.mk (funext fun ⟨other, name, position⟩ => ?_)
    simp only [payloadsOf, List.getElem?_map]
    rcases table[name]? with _ | ⟨label, salt, payload⟩
    · rfl
    · dsimp only [Option.map_some]
      split
      · rename_i same
        subst same
        rfl
      · rfl

end

public section

variable {v : Vocabulary} {I : Interpretation v} {At : OracleLabel → Type}
  {Message Inner Kept : Type}

/-! ## Hearings in step at what is kept -/

section InStep

variable {CoinType : Type} {Coin : CoinType → Type} {View Later Third Fourth : Type}
  {hears : Kept → Message → Inner} {after : Kept → Message → Kept} {kept : Kept}
  {related : View × Kept → Later → Prop} {joined : Third × Kept → Fourth → Prop}
  {hearing : Hearing Inner CoinType Coin View} {other : Hearing Message CoinType Coin Later}

/-- What follows, at what is kept, a hearing in step with another. -/
theorem _root_.Demonstrandum.Hearing.InStep.kept_bind
    (inStep : Hearing.InStep related (hearing.keeping hears after kept) other)
    {next : View → Hearing Inner CoinType Coin Third}
    {nextOther : Later → Hearing Message CoinType Coin Fourth}
    (follows : ∀ ended later, related ended later →
      Hearing.InStep joined ((next ended.1).keeping hears after ended.2) (nextOther later)) :
    Hearing.InStep joined ((hearing.bind next).keeping hears after kept)
      (other.bind nextOther) :=
  Hearing.keeping_bind hears after next hearing kept ▸ inStep.bind follows

/-- A change of the transcripts, at what is kept, of a hearing in step with another. -/
theorem _root_.Demonstrandum.Hearing.InStep.kept_map
    (inStep : Hearing.InStep related (hearing.keeping hears after kept) other)
    {change : View → Third} {changeOther : Later → Fourth}
    (keeps : ∀ ended later, related ended later →
      joined (change ended.1, ended.2) (changeOther later)) :
    Hearing.InStep joined ((hearing.map change).keeping hears after kept)
      (other.map changeOther) :=
  Hearing.keeping_map hears after change hearing kept ▸ inStep.map keeps

end InStep

/-! ## Challenges keep nothing -/

/-- A challenge at what is kept is the challenge, and keeps what was kept. -/
theorem challenge_keeping (hears : Kept → Message → Inner) (after : Kept → Message → Kept)
    (kept : Kept) (type : GroundTy) :
    Hearing.InStep (fun ended value => ended = (value, kept))
      ((challenge I type).keeping hears after kept) (challenge I type) := by
  unfold challenge
  split
  · exact .coin _ fun _ => .done rfl
  · exact .reject

theorem challenges_keeping (hears : Kept → Message → Inner) (after : Kept → Message → Kept)
    (kept : Kept) : (types : List GroundTy) →
    Hearing.InStep (fun ended value => ended = (value, kept))
      ((challenges I types).keeping hears after kept) (challenges I types)
  | [] => .done rfl
  | type :: rest => (challenge_keeping hears after kept type).kept_bind fun _ _ same => by
      subst same
      exact (challenges_keeping hears after kept rest).kept_map fun _ _ same => by
        subst same
        rfl

theorem challengeRow_keeping (hears : Kept → Message → Inner) (after : Kept → Message → Kept)
    (kept : Kept) : (count : Nat) → (types : Fin count → List GroundTy) →
    Hearing.InStep (fun ended value => ended = (value, kept))
      ((challengeRow I count types).keeping hears after kept) (challengeRow I count types)
  | 0, _ => .done rfl
  | count + 1, types =>
    (challenges_keeping hears after kept (types 0)).kept_bind fun _ _ same => by
      subst same
      exact (challengeRow_keeping hears after kept count _).kept_map fun _ _ same => by
        subst same
        rfl

/-! ## The hearing at what is kept -/

/-- **The hearing of a round at the names, at what is kept, is in step with its hearing at what
stands behind the handles**, where what is kept stands for the messages committed: the two
transcripts have the same entries, and what is kept at the end stands for the messages committed
then. A value said is of a type of data (`data`), which the check of a description asks. -/
theorem hears_keeping {read : Reader I Inner} {keeping : Keeping I Inner Message Kept}
    {reading : Reading I Message At} {behind : Behind I At}
    {stands : Kept → Handles OracleLabel At → Prop}
    (keeps : Keeps read keeping reading behind stands) {bench : Bench I} {scale : Scale} :
    (steps : List Local) →
    (∀ type, .hear type ∈ steps → (scale.type [] type).isData = true) →
    {kept : Kept} → {before : Handles OracleLabel At} → stands kept before →
    (named : Handles OracleLabel (Name OracleLabel)) → (held : List (Val I.carrier)) →
    Hearing.InStep (fun ended values =>
        fields byName _ named ended.1 = fields behind.name _ before values ∧
          stands ended.2 (committed _ before values))
      (keeping.hearing kept
        (hears (Reading.names read) byName bench scale steps named held))
      (hears reading behind.name bench scale steps before held)
  | [], _, _, _, stood, _, _ => .done ⟨rfl, stood⟩
  | .hear type :: rest, data, kept, before, stood, named, held => by
    refine .hear fun message => ?_
    have same := keeps.said (message := message) stood (data type (.head _))
    simp only [Reading.names]
    rw [← same]
    cases found : reading.said (scale.type [] type) message with
    | none => exact .reject
    | some value =>
      exact (hears_keeping keeps rest (fun type member => data type (.tail _ member))
        (keeps.after_said stood (data type (.head _)) found) named _).kept_map
          fun _ _ ⟨entries, ended⟩ => ⟨congrArg _ entries, ended⟩
  | .hearHandle kind statics :: rest, data, kept, before, stood, named, held => by
    refine .hear fun message => ?_
    have there : (Reading.names read).committed named (scale.label kind statics)
        (keeping.hears kept message) = (reading.committed before (scale.label kind statics)
          message).map (behind.name before (scale.label kind statics)) :=
      (keeps.committed stood).symm
    simp only [there]
    cases found : reading.committed before (scale.label kind statics) message with
    | none => exact .reject
    | some value =>
      exact (hears_keeping keeps rest (fun type member => data type (.tail _ member))
        (keeps.after_committed stood found) _ _).kept_map
          fun _ _ ⟨entries, ended⟩ => ⟨congrArg _ entries, ended⟩
  | .given type :: rest, data, kept, before, stood, named, held =>
    (challenge_keeping _ _ kept _).kept_bind fun _ _ same => by
      subst same
      exact (hears_keeping keeps rest (fun type member => data type (.tail _ member)) stood
        named _).kept_map fun _ _ ⟨entries, ended⟩ => ⟨congrArg _ entries, ended⟩
  | .loop count _ _ (.mk body _) :: rest, data, kept, before, stood, named, held =>
    (challengeRow_keeping _ _ kept _ _).kept_bind fun _ _ same => by
      subst same
      exact (hears_keeping keeps rest (fun type member => data type (.tail _ member)) stood
        named _).kept_map fun _ _ ⟨entries, ended⟩ => ⟨congrArg _ entries, ended⟩
  | .shared action :: rest, data, kept, before, stood, named, held => by
    rw [hears_shared, hears_shared]
    cases valueOf I (nothingKnown I) (actionMeaning bench [] held action) with
    | none => exact .reject
    | some value =>
      exact hears_keeping keeps rest (fun type member => data type (.tail _ member)) stood
        named _
  | .check _ _ _ :: rest, data, kept, before, stood, named, held =>
    hears_keeping keeps rest (fun type member => data type (.tail _ member)) stood named held
  | .draw _ :: _, _, _, _, _, _, _ | .say _ _ :: _, _, _, _, _, _, _
  | .sayHandle _ _ _ :: _, _, _, _, _, _, _ | .sendTo _ _ _ _ :: _, _, _, _, _, _, _
  | .receiveFrom _ _ _ :: _, _, _, _, _, _, _ | .pass _ :: _, _, _, _, _, _, _
  | .own _ :: _, _, _, _, _, _, _ | .perform _ _ _ _ :: _, _, _, _, _, _, _
  | .branch _ _ _ _ _ :: _, _, _, _, _, _, _
  | .invoke _ _ _ _ _ _ _ _ _ :: _, _, _, _, _, _, _ => .reject

end

end Demonstrandum.Source.Round
