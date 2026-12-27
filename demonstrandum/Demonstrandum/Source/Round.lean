module

public import Demonstrandum.Source.Follows.Messages
public import Demonstrandum.Source.Follows.Root

/-!
# The round of a description

A description of one round has a prover say values and commit to messages, a verifier draw
challenges, and everyone compute and check, with no call and with no loop but one that draws. What
such a description does in public is a round, and this module reads the round off the description.
An author writes none of it.

- **The class** (`isRound`): every step that the view of no role has is a value heard, a committed
  message, a challenge given, a row of challenges, a computation of everyone or a told check, the
  decision asks nothing but queries of the kinds that the round commits to, and no loop of the
  public verifiers reads a sequence. It is a test of the datum. A round that commits to nothing and
  has no row (`isPlain`) is a case of it.
- **The wire** (`wire`): what the round puts on the transcript, in order. An entry is a value said,
  a message committed, with its label, a challenge drawn, or a row of challenges, with its count,
  each at the sizes of the run.
- **The values on a wire** (`Values`), each of its type, and what stands behind a handle in the
  place of a committed message (`Behind`). For the code that is the name of the handle, and for an
  author the payload.
- **The hearing** (`hears`): the wire heard in order. A computation of everyone stands between two
  entries where the description has it, since the code computes it there: one that gives no value
  ends the run before the next entry is heard.
- **The decision** (`settles`, `outputAt`, `gives`): what everyone holds after the steps, the
  computations done and the told checks passed, with the queries answered by what stands behind the
  handles, and the output claim among it.

The round is one fold over the view of no role, and not over the view of the verifiers. The two
have the same public steps, and what a claim, a computation and a check read are values that
everyone holds, so the view of no role holds all that a round speaks of. One thing it does not
show is what a loop of the verifiers reads. A verifier may carry a copy of its own of a public value
through a row and read the copy in a later one, and the run stops there where the value is no
sequence or has fewer items than the loop has rounds. A value of its type is such a sequence, but
the claim that a run is given may be any value, and nothing public says that the run stops. So the
class asks that no loop of the verifiers reads a sequence, whatever is copied. That refuses more
than it must. An earlier row and a sequence that the prover said are of their types in every run,
and a copy of either is refused with the others. `DemonstrandumTests.Source.Round.Rows` has a
description of each whose code is its round.

What the decision gives is computed through the description, so at a description in hand it
reduces to the meaning of its checks and of its computations, which is what an author reasons
about.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## The class -/

/-- A step that gives a challenge, in the view of no role. -/
def isChallenge : Local → Bool
  | .given _ => true
  | _ => false

/-- **A row of challenges**, in the view of no role: a loop that carries nothing and reads nothing,
and whose rounds give challenges alone, at least one. -/
def isRow : Local → Bool
  | .loop _ [] [] (.mk (first :: others) []) => (first :: others).all isChallenge
  | _ => false

/-- A step of a round that commits to nothing and has no row of challenges: a value heard, a
challenge given, a computation of everyone, or a told check. -/
def isPlainStep : Local → Bool
  | .hear _ | .given _ | .shared _ | .check _ _ _ => true
  | _ => false

/-- **A step of a round**: a plain one, a committed message, or a row of challenges. -/
def isStep : Local → Bool
  | .hearHandle _ _ => true
  | step => isPlainStep step || isRow step

/-- Whether steps commit to a message of a kind. -/
def commits (steps : List Local) (kind : Key) : Bool :=
  steps.any fun
    | .hearHandle other _ => other == kind
    | _ => false

/-- An operation that the decision of a round may perform: a query of a kind that the round
commits to. -/
def isAsked (steps : List Local) : OperationKey → Bool
  | .ofKind kind .query => commits steps kind
  | _ => false

/-- A step that reads no sequence round by round: every step but a loop that does. -/
def readsNothing : Local → Bool
  | .loop _ _ over _ => over.isEmpty
  | _ => true

/-- What the public verifiers of a description see: the view of their group, and the empty one of a
description that has none. A supported description has one. -/
def verifiersView (root : ResolvedDescription) : View :=
  match root.source.view root.source.signature.verifiers with
  | .ok view => view
  | .error _ => ⟨[], .mk [] []⟩

/-- **The class**: the public steps of the description are those of a round, its decision performs
nothing but queries of the kinds that the round commits to, and no loop of its public verifiers
reads a sequence. -/
def isRound (root : ResolvedDescription) : Bool :=
  match root.source.view [] with
  | .ok view => view.body.steps.all isStep &&
      root.source.signature.decisionInterface.keys.all (isAsked view.body.steps) &&
      root.source.signature.decisionInterface.parameters.isEmpty &&
      (verifiersView root).body.steps.all readsNothing
  | .error _ => false

/-- **A round that commits to nothing and has no row of challenges.** Its decision performs
nothing. -/
def isPlain (root : ResolvedDescription) : Bool :=
  match root.source.view [] with
  | .ok view => view.body.steps.all isPlainStep &&
      root.source.signature.decisionInterface.keys.isEmpty &&
      root.source.signature.decisionInterface.parameters.isEmpty
  | .error _ => false

/-- What everyone sees of a description: its view of no role. The empty one where it has none,
which is outside the class. -/
def publicView (root : ResolvedDescription) : View :=
  match root.source.view [] with
  | .ok view => view
  | .error _ => ⟨[], .mk [] []⟩

/-! ## The wire -/

/-- The naturals and the type parameters at which a written type of a linked description is read
where it runs. -/
structure Scale where
  naturals : List Nat
  families : List (List Nat → GroundTy)

/-- The scale of a linked description at the sizes of a run: the instance's naturals first and then
the description's own. -/
def scaleOf : ResolvedDescription → List Nat → Scale
  | .mk _ own families _ _ _ _, sizes =>
    ⟨sizes.drop own, families.map (Ty.family (sizes.take own) [] [])⟩

/-- A written type at a scale, under public naturals. -/
def Scale.type (scale : Scale) (indices : List Nat) (type : Ty) : GroundTy :=
  type.eval scale.naturals scale.families indices

/-- A written size at a scale. -/
def Scale.size (scale : Scale) (size : Size) : Nat :=
  size.eval scale.naturals []

/-- The label of a message committed at a kind, at a scale. -/
def Scale.label (scale : Scale) (kind : Key) (statics : StaticArgs) : OracleLabel :=
  ⟨kind, statics.naturals.map (·.eval scale.naturals []),
    Ty.evalAll scale.naturals scale.families [] statics.families⟩

/-- An entry of a wire, at the sizes of a run: a value said, of a type; a message committed, at a
label; a challenge drawn, of a type; or a row of challenges, of a count and the types of the
challenges of each round. -/
inductive Entry where
  | said (type : GroundTy)
  | committed (label : OracleLabel)
  | drawn (type : GroundTy)
  | row (count : Nat) (types : Fin count → List GroundTy)

/-- The type of a row of challenges: a sequence of the challenges of each round. -/
abbrev rowType (count : Nat) (types : Fin count → List GroundTy) : GroundTy :=
  .sequence count fun round => .tuple (types round)

/-- The types of the challenges among the steps of a round of a row. -/
def challengeTypes (scale : Scale) (indices : List Nat) : List Local → List GroundTy
  | [] => []
  | .given type :: rest => scale.type indices type :: challengeTypes scale indices rest
  | _ :: rest => challengeTypes scale indices rest

/-- The types of the challenges of a row, round by round. In a round the innermost public natural is
the number of rounds before it, and the next one the number of rounds after it. -/
def rowTypes (scale : Scale) (count : Size) (body : List Local) :
    Fin (scale.size count) → List GroundTy :=
  fun round => challengeTypes scale [round.val, scale.size count - round.val - 1] body

/-- The wire of the steps of a view of no role. -/
def wireOf (scale : Scale) : List Local → List Entry
  | [] => []
  | .hear type :: rest => .said (scale.type [] type) :: wireOf scale rest
  | .hearHandle kind statics :: rest => .committed (scale.label kind statics) :: wireOf scale rest
  | .given type :: rest => .drawn (scale.type [] type) :: wireOf scale rest
  | .loop count _ _ (.mk body _) :: rest =>
    .row (scale.size count) (rowTypes scale count body) :: wireOf scale rest
  | _ :: rest => wireOf scale rest

/-- **The wire of a description at sizes.** -/
def wire (root : ResolvedDescription) (sizes : List Nat) : List Entry :=
  wireOf (scaleOf root sizes) (publicView root).body.steps

/-! ## The values on a wire -/

variable {v : Vocabulary}

/-- The value of an entry. What it is where a message is committed, `At` says. -/
def Entry.Value (I : Interpretation v) (At : OracleLabel → Type) : Entry → Type
  | .said type | .drawn type => El I.carrier type
  | .committed label => At label
  | .row count types => (round : Fin count) → ElAll I.carrier (types round)

/-- **The values on a wire**, in order. -/
def Values (I : Interpretation v) (At : OracleLabel → Type) : List Entry → Type
  | [] => Unit
  | entry :: rest => entry.Value I At × Values I At rest

/-- The name of a committed message, by what stands behind it, after the messages committed before
it. -/
abbrev Naming (At : OracleLabel → Type) :=
  Handles OracleLabel At → (label : OracleLabel) → At label → Nat

/-- **What stands behind the handles of a run.** `At label` is what stands behind a handle of the
label: for the code its name (`Behind.names`), and for an author the payload (`Behind.payloads`). -/
structure Behind (I : Interpretation v) (At : OracleLabel → Type) where
  /-- The name of a committed message. -/
  name : Naming At
  /-- What answers the queries of a decision, where these messages are committed. -/
  answers : Handles OracleLabel At → Known I

/-- **How the messages of a run are read**: the value that one says at a type, and what stands
behind one heard as a handle of a label, after the messages committed before it. Nothing where the
message does not read so. -/
structure Reading (I : Interpretation v) (Message : Type) (At : OracleLabel → Type) where
  said : (type : GroundTy) → Message → Option (El I.carrier type)
  committed : Handles OracleLabel At → (label : OracleLabel) → Message → Option (At label)

variable {I : Interpretation v} {At : OracleLabel → Type}

/-- The universal form of a handle of a label, by its name. -/
abbrev handleAt (label : OracleLabel) (name : Nat) : Val I.carrier :=
  .handle label.kind label.naturals label.types name

/-- The values on a wire in the universal form: the entries of the transcript. In the place of a
committed message is its handle, by its name after the messages committed before it. -/
def fields (name : Naming At) : (wire : List Entry) → Handles OracleLabel At →
    Values I At wire → List (Val I.carrier)
  | [], _, _ => []
  | .said type :: rest, before, values | .drawn type :: rest, before, values =>
    encode I.carrier type values.1 :: fields name rest before values.2
  | .committed label :: rest, before, values =>
    handleAt label (name before label values.1) ::
      fields name rest (before ++ [⟨label, values.1⟩]) values.2
  | .row count types :: rest, before, values =>
    encode I.carrier (rowType count types) values.1 :: fields name rest before values.2

/-- The messages committed at the end of a wire: those committed before it, and then its own. -/
def committed : (wire : List Entry) → Handles OracleLabel At → Values I At wire →
    Handles OracleLabel At
  | [], before, _ => before
  | .committed label :: rest, before, values =>
    committed rest (before ++ [⟨label, values.1⟩]) values.2
  | .said _ :: rest, before, values | .drawn _ :: rest, before, values
  | .row _ _ :: rest, before, values => committed rest before values.2

/-! ## The hearing -/

variable {Message : Type}

/-- A challenge of a type. The run ends where the type is no coin type, which the check of a
description refuses (`Demonstrandum.Source.steps_stand`). -/
def challenge (I : Interpretation v) (type : GroundTy) :
    Hearing Message (CoinTypeOf v) (CoinOf I) (El I.carrier type) :=
  if coin : GroundTy.isCoin v.coinType type = true then .coin ⟨type, coin⟩ .done else .reject

/-- Challenges of types, in order. -/
def challenges (I : Interpretation v) : (types : List GroundTy) →
    Hearing Message (CoinTypeOf v) (CoinOf I) (ElAll I.carrier types)
  | [] => .done ()
  | type :: rest => (challenge I type).bind fun value =>
    (challenges I rest).map fun others => (value, others)

/-- **A row of challenges**, round by round. -/
def challengeRow (I : Interpretation v) : (count : Nat) → (types : Fin count → List GroundTy) →
    Hearing Message (CoinTypeOf v) (CoinOf I) ((round : Fin count) → ElAll I.carrier (types round))
  | 0, _ => .done fun round => round.elim0
  | count + 1, types => (challenges I (types 0)).bind fun first =>
    (challengeRow I count fun round => types round.succ).map fun others => Fin.cons first others

variable (I) in
/-- The value that a process gives where `known` answers its queries: none where it ends with no
value, or asks what has no answer. -/
def valueOf {α : Type} (known : Known I) (process : Process I α) : Option α :=
  (judgedBy I known process).run.join

/-- No query has an answer. -/
def nothingKnown (I : Interpretation v) : Known I := ⟨fun _ => none⟩

/-- **The hearing of the steps of a round**, from the messages committed before them and the values
that everyone holds, the latest first. A value said is read at its type, a committed message at its
label, a challenge is a coin of its type, and a computation of everyone, which performs nothing, is
done where it stands. The hearing ends with the values of the wire. -/
def hears (reading : Reading I Message At) (name : Naming At) (bench : Bench I)
    (scale : Scale) : (steps : List Local) → Handles OracleLabel At → List (Val I.carrier) →
      Hearing Message (CoinTypeOf v) (CoinOf I) (Values I At (wireOf scale steps))
  | [], _, _ => .done ()
  | .hear type :: rest, before, held => .hear fun message =>
    (reading.said (scale.type [] type) message).elim .reject fun value =>
      (hears reading name bench scale rest before (encode I.carrier _ value :: held)).map
        fun values => (value, values)
  | .hearHandle kind statics :: rest, before, held => .hear fun message =>
    (reading.committed before (scale.label kind statics) message).elim .reject fun value =>
      (hears reading name bench scale rest (before ++ [⟨scale.label kind statics, value⟩])
        (handleAt (scale.label kind statics) (name before _ value) :: held)).map
          fun values => (value, values)
  | .given type :: rest, before, held => (challenge I (scale.type [] type)).bind fun value =>
    (hears reading name bench scale rest before (encode I.carrier _ value :: held)).map
      fun values => (value, values)
  | .loop count _ _ (.mk body _) :: rest, before, held =>
    (challengeRow I (scale.size count) (rowTypes scale count body)).bind fun value =>
      (hears reading name bench scale rest before
        (encode I.carrier (rowType _ _) value :: held)).map fun values => (value, values)
  | .shared action :: rest, before, held =>
    (valueOf I (nothingKnown I) (actionMeaning bench [] held action)).elim .reject fun value =>
      hears reading name bench scale rest before (value :: held)
  | .check _ _ _ :: rest, before, held => hears reading name bench scale rest before held
  | _ :: _, _, _ => .reject

/-! ## The decision -/

/-- **What everyone holds after the steps of a round**, the latest first, from what everyone
holds before them and the entries of the transcript that the steps read, with the queries answered
by `known`. It is a rejection where a computation gives no value or a told check does not hold, and
nothing where one asks what has no answer. -/
def settles (known : Known I) (bench : Bench I) :
    List Local → List (Val I.carrier) → List (Val I.carrier) →
      OptionT Option (List (Val I.carrier))
  | [], held, _ => pure held
  | .hear _ :: rest, held, value :: entries | .hearHandle _ _ :: rest, held, value :: entries
  | .given _ :: rest, held, value :: entries | .loop _ _ _ _ :: rest, held, value :: entries =>
    settles known bench rest (value :: held) entries
  | .shared action :: rest, held, entries =>
    judgedBy I known (actionMeaning bench [] held action) >>= fun value =>
      settles known bench rest (value :: held) entries
  | .check slot naturals arguments :: rest, held, entries =>
    judgedBy I known (callMeaning bench.environment bench.naturals [] held slot naturals arguments
      >>= checked) >>= fun _ => settles known bench rest held entries
  | _, _, _ => failure

/-! ## The round of a description -/

variable (I) in
/-- **The output claim of a round** at a claim in the universal form and the entries of the
transcript, with the queries answered by `known`. It is a rejection where the run ends with no
value or a told check does not hold, and nothing where the decision asks what has no answer. -/
def outputAt (known : Known I) (root : ResolvedDescription) (sizes : List Nat)
    (claim : Val I.carrier) (entries : List (Val I.carrier)) : OptionT Option (Val I.carrier) :=
  settles known (benchOf I root sizes) (publicView root).body.steps [claim] entries >>= fun held =>
    match (publicView root).body.results with
    | output :: _ => OptionT.mk (some held[output]?)
    | [] => failure

/-- The type of the claim of a description at sizes. -/
def claimType (root : ResolvedDescription) (sizes : List Nat) : GroundTy :=
  (scaleOf root sizes).type [] root.source.signature.claim

/-- The type of the output claim of a description at sizes. -/
def outputType (root : ResolvedDescription) (sizes : List Nat) : GroundTy :=
  (scaleOf root sizes).type [] root.source.signature.output

/-- **What the decision of a round gives** at a claim of its type and the values of the wire, the
queries answered by what stands behind the handles: an output claim of its type, or none. -/
def gives (behind : Behind I At) (root : ResolvedDescription) (sizes : List Nat)
    (claim : El I.carrier (claimType root sizes)) (values : Values I At (wire root sizes)) :
    Option (El I.carrier (outputType root sizes)) :=
  (outputAt I (behind.answers (committed _ [] values)) root sizes (encode I.carrier _ claim)
    (fields behind.name _ [] values)).run.join.bind (decode I.carrier (outputType root sizes))

/-- **The round of a description, as an interaction**, at sizes and after messages committed
before it: it hears the wire in order, ends with its values, and accepts the output claim that its
decision gives. Its claims are in the universal form, as those of the code are. -/
def interaction (reading : Reading I Message At) (behind : Behind I At)
    (before : Handles OracleLabel At) (root : ResolvedDescription) (sizes : List Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier) (Values I At (wire root sizes))
      (Val I.carrier) where
  hearing claim := hears reading behind.name (benchOf I root sizes) (scaleOf root sizes)
    (publicView root).body.steps before [claim]
  accepts claim values output :=
    outputAt I (behind.answers (committed _ before values)) root sizes claim
      (fields behind.name _ before values) = pure output

/-! ## What stands behind a handle, for the code and for an author -/

/-- A handle is its name. -/
abbrev byName : Naming (Name OracleLabel) := fun _ _ name => name

/-- **For the code** a handle is its name, and what answers a query is given beforehand. -/
def Behind.names (known : Known I) : Behind I (Name OracleLabel) where
  name := byName
  answers _ := known

/-- The messages as the code hears them, through a reader. -/
def Reading.names (read : Reader I Message) : Reading I Message (Name OracleLabel) where
  said := read
  committed _ label message :=
    (read (handleOf label) message).map fun handle => (show Handle _ _ _ from handle).name

variable {Payload : OracleLabel → Type}

/-- **For an author** a payload stands behind a handle. The name of a message is the number of
those committed before it, and a query of it is read off its payload. -/
def Behind.payloads
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label) :
    Behind I Payload where
  name before _ _ := before.length
  answers before := ⟨fun asked =>
    match before[asked.2.1]? with
    | some ⟨label, payload⟩ =>
      if same : label = asked.1 then some (read asked.1 (same ▸ payload) asked.2.2) else none
    | none => none⟩

/-- The messages with their payloads, where the code hears them through a reader at names. The salt
of a message is not read. -/
def Reading.payloads {Plain : Type} (Salt : OracleLabel → Type)
    (read : Reader I (Heard Plain OracleLabel (Name OracleLabel))) :
    Reading I (Heard Plain OracleLabel (Salted Salt Payload)) Payload where
  said type
    | .plain chunk => read type (.plain chunk)
    | .oracle _ _ => none
  committed before label
    | .plain _ => none
    | .oracle other held =>
      if same : other = label then
        (read (handleOf label) (.oracle label before.length)).map fun _ => (same ▸ held).2
      else none

end

public section

variable {v : Vocabulary} {I : Interpretation v} {At : OracleLabel → Type} {Message : Type}

/-! ## The steps of the class -/

/-- A row of challenges is a loop whose rounds give a challenge first and then others. -/
theorem eq_row {step : Local} (row : isRow step = true) : ∃ count type others,
    step = .loop count [] [] (.mk (.given type :: others) []) ∧ others.all isChallenge = true := by
  unfold isRow at row
  split at row
  · rename_i count first others
    obtain ⟨given, others_given⟩ := Bool.and_eq_true_iff.mp row
    cases first with
    | given type => exact ⟨count, type, others, rfl, others_given⟩
    | _ => cases given
  · cases row

/-- The rounds of a row give challenges alone. -/
theorem challenges_of_row {count : Size} {body : List Local}
    (row : isRow (.loop count [] [] (.mk body [])) = true) : body.all isChallenge = true := by
  obtain ⟨_, _, _, same, others⟩ := eq_row row
  cases same
  exact others

/-- A challenge is a step of a round. -/
theorem isStep_of_isChallenge {step : Local} (challenge : isChallenge step = true) :
    isStep step = true := by
  cases step with
  | given => rfl
  | _ => cases challenge

/-- **A step of a round** is a plain one, a committed message or a row of challenges. -/
theorem step_cases {step : Local} (inClass : isStep step = true) :
    (∃ type, step = .hear type) ∨ (∃ type, step = .given type) ∨ (∃ action, step = .shared action) ∨
      (∃ slot naturals arguments, step = .check slot naturals arguments) ∨
      (∃ kind statics, step = .hearHandle kind statics) ∨ isRow step = true := by
  cases step <;> simp_all [isStep, isPlainStep, isRow]

/-! ## A row of challenges as it is written -/

/-- The types of the challenges of steps that give nothing else are as many as the steps. -/
theorem challengeTypes_length {scale : Scale} {indices : List Nat} : {steps : List Local} →
    steps.all isChallenge = true → (challengeTypes scale indices steps).length = steps.length
  | [], _ => rfl
  | step :: rest, given => by
    rw [List.all_cons, Bool.and_eq_true] at given
    cases step with
    | given type => exact congrArg (· + 1) (challengeTypes_length given.2)
    | _ => exact nomatch given.1

/-- A type of a challenge is of a step that gives one. -/
theorem mem_challengeTypes {scale : Scale} {indices : List Nat} {type : GroundTy} :
    {steps : List Local} → type ∈ challengeTypes scale indices steps →
    ∃ written, .given written ∈ steps ∧ type = scale.type indices written
  | step :: rest, member => by
    have later (inside : type ∈ challengeTypes scale indices rest) :
        ∃ written, .given written ∈ step :: rest ∧ type = scale.type indices written := by
      obtain ⟨written, among, same⟩ := mem_challengeTypes inside
      exact ⟨written, .tail _ among, same⟩
    cases step with
    | given written =>
      rcases List.mem_cons.mp member with rfl | inside
      · exact ⟨written, .head _, rfl⟩
      · exact later inside
    | _ => exact later member

/-- A row of challenges as it is written: the sequence of the tuples of its rounds. -/
theorem encode_row {count : Nat} (types : Fin count → List GroundTy)
    (row : (round : Fin count) → ElAll I.carrier (types round)) :
    encode I.carrier (rowType count types) row = .sequence (List.ofFn fun round =>
      .tuple (encodeAll I.carrier (types round) (row round))).toArray := by
  rw [← Array.toList_ofFn]
  rfl

/-! ## The value of a process -/

@[simp] theorem valueOf_pure {α : Type} (known : Known I) (value : α) :
    valueOf I known (pure value : Process I α) = some value := by
  simp [valueOf]

@[simp] theorem valueOf_exit {α : Type} (known : Known I) (which : Ending) :
    valueOf I known (exit which : Process I α) = none := by
  simp [valueOf]

/-- The value of an outcome is what it holds. -/
theorem valueOf_orEnd {α : Type} (known : Known I) (outcome : Except Ending α) :
    valueOf I known (orEnd outcome : Process I α) = outcome.toOption := by
  cases outcome with
  | ok value => exact valueOf_pure known value
  | error which => exact valueOf_exit known which

/-- The value of a process and then another is that of the second at the value of the first. -/
theorem valueOf_bind {α β : Type} (known : Known I) (process : Process I α)
    (next : α → Process I β) : valueOf I known (process >>= next) =
      (valueOf I known process).bind fun value => valueOf I known (next value) := by
  unfold valueOf
  rw [judgedBy_bind]
  rcases judgedBy I known process with _ | _ | value <;> rfl

/-- A process gives a value exactly where a reading of it as deciding does. -/
theorem valueOf_eq_some {α : Type} {known : Known I} {process : Process I α} {value : α} :
    valueOf I known process = some value ↔ judgedBy I known process = pure value := by
  unfold valueOf
  rw [Option.join_eq_some_iff]
  exact ⟨fun found => OptionT.ext found, fun found => congrArg OptionT.run found⟩

/-! ## The hearing at each step, by its definition -/

section Hears

variable {reading : Reading I Message At} {name : Naming At} {bench : Bench I} {scale : Scale}
  {rest : List Local} {before : Handles OracleLabel At} {held : List (Val I.carrier)}

theorem hears_hear {type : Ty} :
    hears reading name bench scale (.hear type :: rest) before held = .hear fun message =>
      (reading.said (scale.type [] type) message).elim .reject fun value =>
        (hears reading name bench scale rest before (encode I.carrier _ value :: held)).map
          fun values => (value, values) := rfl

theorem hears_hearHandle {kind : Key} {statics : StaticArgs} :
    hears reading name bench scale (.hearHandle kind statics :: rest) before held =
      .hear fun message =>
        (reading.committed before (scale.label kind statics) message).elim .reject fun value =>
          (hears reading name bench scale rest (before ++ [⟨scale.label kind statics, value⟩])
            (handleAt (scale.label kind statics) (name before _ value) :: held)).map
              fun values => (value, values) := rfl

theorem hears_given {type : Ty} :
    hears reading name bench scale (.given type :: rest) before held =
      (challenge I (scale.type [] type)).bind fun value =>
        (hears reading name bench scale rest before (encode I.carrier _ value :: held)).map
          fun values => (value, values) := rfl

theorem hears_row {count : Size} {carried : List (Ty × Nat)} {over : List Nat}
    {body : List Local} {results : List Nat} :
    hears reading name bench scale (.loop count carried over (.mk body results) :: rest) before
        held =
      (challengeRow I (scale.size count) (rowTypes scale count body)).bind fun value =>
        (hears reading name bench scale rest before
          (encode I.carrier (rowType _ _) value :: held)).map fun values => (value, values) := rfl

theorem hears_shared {action : Action} :
    hears reading name bench scale (.shared action :: rest) before held =
      (valueOf I (nothingKnown I) (actionMeaning bench [] held action)).elim .reject fun value =>
        hears reading name bench scale rest before (value :: held) := rfl

theorem hears_check {slot : Nat} {naturals : List Size} {arguments : List Nat} :
    hears reading name bench scale (.check slot naturals arguments :: rest) before held =
      hears reading name bench scale rest before held := rfl

end Hears

/-! ## Challenges at the start of a hearing -/

section Draws

variable {Later : Type} {holds : Hearing Message (CoinTypeOf v) (CoinOf I) Later → Prop}

/-- A challenge of a coin type is a coin. -/
theorem challenge_bind {type : GroundTy} (coin : GroundTy.isCoin v.coinType type = true)
    (next : El I.carrier type → Hearing Message (CoinTypeOf v) (CoinOf I) Later) :
    (challenge I type).bind next = .coin ⟨type, coin⟩ next := by
  unfold challenge
  rw [dite_eq_left coin]
  rfl

/-- **What holds of a hearing after a challenge holds with the challenge**, where it holds of a
rejection and of a coin that is followed by it. What follows is asked at a coin type alone. -/
theorem challenge_induction (reject : holds .reject)
    (coin : ∀ type next, (∀ value, holds (next value)) → holds (.coin type next))
    {type : GroundTy} {next : El I.carrier type → Hearing Message (CoinTypeOf v) (CoinOf I) Later}
    (each : GroundTy.isCoin v.coinType type = true → ∀ value, holds (next value)) :
    holds ((challenge I type).bind next) := by
  unfold challenge
  by_cases isCoin : GroundTy.isCoin v.coinType type = true
  · rw [dite_eq_left isCoin]
    exact coin _ _ (each isCoin)
  · rw [dite_eq_right isCoin]
    exact reject

theorem challenges_induction (reject : holds .reject)
    (coin : ∀ type next, (∀ value, holds (next value)) → holds (.coin type next)) :
    (types : List GroundTy) →
    {next : ElAll I.carrier types → Hearing Message (CoinTypeOf v) (CoinOf I) Later} →
    ((∀ type ∈ types, GroundTy.isCoin v.coinType type = true) → ∀ values, holds (next values)) →
    holds ((challenges I types).bind next)
  | [], _, each => each (fun _ member => nomatch member) ()
  | type :: rest, next, each => by
    simp only [challenges]
    rw [Hearing.bind_assoc]
    refine challenge_induction reject coin fun isCoin value => ?_
    refine (congrArg holds (Hearing.bind_map _ next _)).mpr
      (challenges_induction reject coin rest fun coins others => each (fun other member => ?_) _)
    rcases List.mem_cons.mp member with rfl | member
    · exact isCoin
    · exact coins other member

theorem challengeRow_induction (reject : holds .reject)
    (coin : ∀ type next, (∀ value, holds (next value)) → holds (.coin type next)) :
    (count : Nat) → (types : Fin count → List GroundTy) →
    {next : ((round : Fin count) → ElAll I.carrier (types round)) →
      Hearing Message (CoinTypeOf v) (CoinOf I) Later} →
    ((∀ round, ∀ type ∈ types round, GroundTy.isCoin v.coinType type = true) →
      ∀ values, holds (next values)) →
    holds ((challengeRow I count types).bind next)
  | 0, _, _, each => each (fun round => round.elim0) _
  | count + 1, types, next, each => by
    simp only [challengeRow]
    rw [Hearing.bind_assoc]
    refine challenges_induction reject coin (types 0) fun coins first => ?_
    exact (congrArg holds (Hearing.bind_map _ next _)).mpr
      (challengeRow_induction reject coin count _ fun later others =>
        each (Fin.cases coins later) _)

/-- Challenges of coin types that are some start with a coin. -/
theorem atCoin_challenges : (types : List GroundTy) →
    (∀ type ∈ types, GroundTy.isCoin v.coinType type = true) → types ≠ [] →
    (next : ElAll I.carrier types → Hearing Message (CoinTypeOf v) (CoinOf I) Later) →
    ((challenges I types).bind next).atCoin = true
  | [], _, nonempty, _ => absurd rfl nonempty
  | type :: rest, coins, _, next => by
    simp only [challenges]
    rw [Hearing.bind_assoc, challenge_bind (coins type (.head _))]
    rfl

/-- **A row that draws a challenge starts with a coin.** -/
theorem atCoin_challengeRow : (count : Nat) → (types : Fin count → List GroundTy) →
    (∀ round, ∀ type ∈ types round, GroundTy.isCoin v.coinType type = true) →
    (∃ round, types round ≠ []) →
    (next : ((round : Fin count) → ElAll I.carrier (types round)) →
      Hearing Message (CoinTypeOf v) (CoinOf I) Later) →
    ((challengeRow I count types).bind next).atCoin = true
  | 0, _, _, nonempty, _ => nonempty.elim fun round _ => round.elim0
  | count + 1, types, coins, nonempty, next => by
    simp only [challengeRow]
    rw [Hearing.bind_assoc]
    by_cases first : types 0 = []
    · have skipped {types : List GroundTy} (none : types = [])
          (next : ElAll I.carrier types → Hearing Message (CoinTypeOf v) (CoinOf I) Later)
          (each : ∀ values, (next values).atCoin = true) :
          ((challenges I types).bind next).atCoin = true := by
        subst none
        exact each ()
      refine skipped first _ fun values =>
        (congrArg Hearing.atCoin (Hearing.bind_map _ next _)).trans
          (atCoin_challengeRow count _ (fun round => coins round.succ) ?_ _)
      obtain ⟨round, nonempty⟩ := nonempty
      cases round using Fin.cases with
      | zero => exact absurd first nonempty
      | succ round => exact ⟨round, nonempty⟩
    · exact atCoin_challenges (types 0) (coins 0) first _

end Draws

end

end Demonstrandum.Source.Round
