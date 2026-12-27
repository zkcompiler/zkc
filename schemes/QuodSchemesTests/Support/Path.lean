module

public import Demonstrandum.Publication.Goal
public import Demonstrandum.Statement.Published.Scheme
public import Quod.Cli.Data
public import Quod.Datum.Equality
public import Quod.Frontend.Beside
public import QuodLibrary.Provers
public import QuodLibrary.Transport.Wrapper
public import QuodSchemes.EqualRatioLine.Published
public import QuodSchemes.OpenedEntry.Published
public import QuodSchemes.RepeatedRound.Published
public import QuodSchemesTests.Support.Units
public import Lean.Elab.Term
public meta import Lean.Elab.Term
public meta import Lean.Util.CollectAxioms

/-!
# What is proved of a scheme that a text says

`just path` takes a text, a scheme of it at static naturals, a claim and a witness, and says which
goals of the scheme are proved. This module decides everything but the verdict of the native tool.

**The instance is that of the text** (`place`). The text is read as `just data` reads it, the
deployment is closed at the library's catalogue, and the verifier and the prover are generated from
the scheme (`CheckedScheme.deployed`).

**A goal is proved where a theorem of the library publishes it** (`theoremOf`): `published` holds
each theorem that states `GoalPublished`, has no premise and speaks of no variable, with its proof.
A goal has one of these where the instance, the code of the relation and the goal with the
expression of its error are equal as data to those of the theorem, and the prover too for a goal of
completeness: soundness holds with every prover (`published_with`). So the goal is published of the
instance of the text (`published_of_theoremOf`). A scheme is proved where it has a goal and each of
its goals has a theorem (`published_of_proved`). No file is asked, and no digest is compared.

**What the list leaves out** is a theorem with a premise, as one at every count of rounds is, and
the premise is not tried, and a theorem that says a goal in other words, as one at the digest of the
instance, or through a definition. So a goal without a theorem is one for which this list has none.

**The claim and the witness** are expressions beside the text (`valueOf`), and the relation of the
scheme is run on them. It gives the value true exactly where it holds of them as a game asks it
(`holds_iff`).

**A scheme is run up to a size** (`most`), which bounds the types of its claim, its witness and its
transcript at the static naturals, written out. So a count of rounds that no run goes through is
refused before anything is made for each round.

**The verdict on a proof is one** where the native tool and the instance in Lean give the same
(`oneVerdict`).
-/

namespace QuodSchemesTests.Support.Path

open Demonstrandum Quod.Datum Quod.Frontend

/-! ## The goals that are proved -/

@[expose] public section

/-- A goal that is published of an instance at the library's catalogue, with the name of the theorem
and its proof. -/
structure Proved where
  name : String
  whole : Quod.Datum.Instance
  prover : Resolved
  relation : Resolved
  goal : Goal Resolved
  holds : GoalPublished QuodLibrary.catalogue whole prover relation goal

end

section Collect

open Lean Elab

/-- The axioms that a theorem of the list may rest on. -/
public meta def taken : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Refuse a theorem that rests on an axiom beside the given ones. -/
public meta def restsWithin (name : Lean.Name) (axioms : List Lean.Name := taken) : MetaM Unit := do
  for used in ← collectAxioms name do
    unless axioms.contains used do throwError "{name} rests on the axiom {used}"

/-- The theorems of the modules under a root that say `GoalPublished` at the library's catalogue
under no premise and for no variable, in the order of their names. One that rests on an axiom beside
the given ones is refused. -/
public meta def publishedGoals (root : Lean.Name) (axioms : List Lean.Name := taken) :
    MetaM (List (Lean.Name × Array Expr)) := do
  let environment ← getEnv
  let mut found : Array (Lean.Name × Array Expr) := #[]
  for (name, info) in environment.constants.toList do
    let some index := environment.getModuleIdxFor? name | continue
    unless root.isPrefixOf environment.header.moduleNames[index.toNat]! do continue
    let statement := info.type.consumeMData
    unless statement.isAppOfArity ``GoalPublished 5 && wasOriginallyTheorem environment name do
      continue
    let given := statement.getAppArgs
    unless given[0]!.isConstOf ``QuodLibrary.catalogue do continue
    found := found.push (name, given)
  let inOrder := (found.qsort (·.1.toString < ·.1.toString)).toList
  for (name, _) in inOrder do restsWithin name axioms
  return inOrder

/-- The list of the theorems of `publishedGoals`, each with what it is about and as its own proof
(`List Proved`). -/
elab "published_goals% " root:ident : term => do
  let entries ← (← publishedGoals root.getId).mapM fun (name, given) =>
    return mkAppN (mkConst ``Proved.mk) (#[toExpr name.toString] ++ given.extract 1 5 ++
      #[mkConst name])
  Meta.mkListLit (mkConst ``Proved) entries

end Collect

@[expose] public section

/-- **The goals that a theorem of the library publishes under no premise**, each with the
theorem. -/
def published : List Proved := published_goals% QuodSchemes

/-- The theorem that publishes a goal of an instance, with a prover and the code of a relation,
where one of these does. A goal of soundness holds whatever the prover is, so there the prover of
the theorem can be another. -/
def theoremOf (proved : List Proved) (whole : Quod.Datum.Instance) (prover relation : Resolved)
    (goal : Goal Resolved) : Option Proved :=
  proved.find? fun entry => entry.whole = whole ∧
    (goal.property = Property.soundness ∨ entry.prover = prover) ∧
    entry.relation = relation ∧ entry.goal = goal

/-- A scheme of a text at static naturals, with its instance and its prover. -/
structure Placed where
  scheme : CheckedScheme
  whole : Quod.Datum.Instance
  prover : Resolved

/-- The goals of a scheme, each with the theorem that publishes it, where one does. -/
def Placed.goals (placed : Placed) (proved : List Proved := published) :
    List (Goal Resolved × Option Proved) :=
  placed.scheme.goals.map fun goal =>
    (goal, theoremOf proved placed.whole placed.prover placed.scheme.relation goal)

/-- Whether a scheme is proved: it has a goal, and each of its goals has a theorem. -/
def Placed.proved (placed : Placed) (proved : List Proved := published) : Bool :=
  !placed.scheme.goals.isEmpty && (placed.goals proved).all (·.2.isSome)

/-- The theorems about the instance of a scheme that say the property of a goal, each with what
keeps it from publishing the goal: another prover, where this counts, another relation or another
bound. -/
def Placed.near (placed : Placed) (goal : Goal Resolved) (proved : List Proved := published) :
    List (Proved × List String) :=
  (proved.filter fun entry => entry.whole = placed.whole ∧ entry.goal.property = goal.property).map
    fun entry =>
      (entry, (if goal.property = Property.soundness ∨ entry.prover = placed.prover then []
          else ["prover"]) ++
        (if entry.relation = placed.scheme.relation then [] else ["relation"]) ++
        if entry.goal = goal then [] else ["bound"])

end

public section

/-- **A goal of soundness is published with every prover** where it is with one. -/
theorem published_with {catalogue : Catalogue} {whole : Quod.Datum.Instance}
    {prover relation : Resolved} {goal : Goal Resolved} (named : goal.property = Property.soundness)
    (holds : GoalPublished catalogue whole prover relation goal) (other : Resolved) :
    GoalPublished catalogue whole other relation goal := by
  obtain ⟨plain, v, a, types, claim, witness, related, bound, meant, takes, computes, valued,
    said⟩ := holds
  refine ⟨plain, v, a, types, claim, witness, related, bound, meant, takes, computes, valued,
    said.imp_right fun complete => absurd (named.symm.trans complete.1) (by decide)⟩

/-- **What `theoremOf` finds is so**: the goal is published of the instance. -/
theorem published_of_theoremOf {proved : List Proved} {whole : Quod.Datum.Instance}
    {prover relation : Resolved} {goal : Goal Resolved} {entry : Proved}
    (found : theoremOf proved whole prover relation goal = some entry) :
    GoalPublished QuodLibrary.catalogue whole prover relation goal := by
  have same := List.find?_some found
  simp only [decide_eq_true_eq] at same
  obtain ⟨rfl, sound | rfl, rfl, rfl⟩ := same
  · exact published_with sound entry.holds prover
  · exact entry.holds

/-- **Of a scheme that is proved each goal is published of its instance**, and there is one. -/
theorem published_of_proved {placed : Placed} {proved : List Proved}
    (whole : placed.proved proved = true) :
    placed.scheme.goals ≠ [] ∧ ∀ goal ∈ placed.scheme.goals, GoalPublished QuodLibrary.catalogue
      placed.whole placed.prover placed.scheme.relation goal := by
  simp only [Placed.proved, Placed.goals, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_map, List.all_eq_true, Function.comp_apply] at whole
  refine ⟨whole.1, fun goal inside => ?_⟩
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (whole.2 goal inside)
  exact published_of_theoremOf found

end

/-! ## The scheme of a text at static naturals -/

@[expose] public section

/-- The declarations of a text, beside the units and the records beside which `just data` reads the
text of a scheme. -/
def read (text : List Nat) : Except Refusal Environment := do
  Environment.ofFile ⟨[], [], [], []⟩ textUnits textRecords (← parse text)

/-- The numbers of a line that has numbers alone, with a comma between two. -/
def numbersOf : List Token → Option (List Nat)
  | [⟨_, .number value⟩, ⟨_, .newline⟩, ⟨_, .finish⟩] => some [value]
  | ⟨_, .number value⟩ :: ⟨_, .symbol comma⟩ :: rest =>
    if comma = key% "," then (numbersOf rest).map (value :: ·) else none
  | _ => none

/-- The static naturals of a word: `-` for none, or numbers as a text has them with a comma between
two. -/
def naturalsOf (word : List Nat) : Except String (List Nat) := do
  if word = [45] then return []
  let some naturals := numbersOf (← (tokensOf word).mapError (·.shown))
    | throw "these are no numbers with a comma between two"
  return naturals

/-- Names with a comma between two. -/
def listed (names : List Key) : String :=
  if names.isEmpty then "none" else shownAll "" "" names

/-- What is left of a budget after something is taken of it at each of the first `count` positions.
Nothing is made to be gone through, so a budget that ends early ends the work. -/
def leftBelow {length : Nat} (take : Fin length → Nat → Option Nat) :
    (count : Nat) → count ≤ length → Nat → Option Nat
  | 0, _, budget => some budget
  | count + 1, within, budget => match take ⟨count, within⟩ budget with
    | some budget => leftBelow take count (Nat.le_of_succ_le within) budget
    | none => none

mutual

/-- What is left of a budget after the parts of a type, written out: one for the type and those of
the types in it, a sequence with a type for each of its positions. None where it has more parts. -/
def leftAfter : GroundTy → Nat → Option Nat
  | .sequence length item, budget + 1 =>
    leftBelow (fun position => leftAfter (item position)) length (Nat.le_refl length) budget
  | .tuple types, budget + 1 | .variant types, budget + 1 => leftAfterAll types budget
  | _, budget => if budget = 0 then none else some (budget - 1)
termination_by structural type => type

/-- What is left of it after the parts of the types of a list. -/
def leftAfterAll : List GroundTy → Nat → Option Nat
  | [], budget => some budget
  | type :: rest, budget => match leftAfter type budget with
    | some budget => leftAfterAll rest budget
    | none => none
termination_by structural types => types

end

/-- The most parts that the types of a claim, a witness and a transcript have together, written out,
where the command runs a scheme. -/
def most : Nat := 2 ^ 16

/-- The type of the transcript of a description in hand, at its naturals. -/
def transcriptAt : ResolvedDescription → List Nat → GroundTy
  | .mk description own families _ _ _ _, naturals =>
    description.signature.transcript.eval (naturals.drop own)
      (families.map (Ty.family (naturals.take own) [] [])) []

/-- Whether the types of a scheme's claim, witness and transcript have at most `most` parts. -/
def bounded (scheme : CheckedScheme) : Bool :=
  (leftAfterAll (parametersAt scheme.relation scheme.naturals ++
    scheme.stages.map (transcriptAt · scheme.naturals)) most).isSome

mutual

/-- What a definition of a text and those that it reaches declare, each by itself. -/
def headers : Resolved → List Vocabulary
  | .mk definition _ _ _ slots _ => definition.vocabulary :: headersAll slots
termination_by structural whole => whole

def headersAll : List (Resolved × List Size) → List Vocabulary
  | [] => []
  | (filler, _) :: rest => headers filler ++ headersAll rest
termination_by structural slots => slots

end

mutual

/-- What a protocol of a text, the definitions and the protocols that it reaches declare, each by
itself. -/
def protocolHeaders : ResolvedDescription → List Vocabulary
  | .mk description _ _ _ slots _ protocols =>
    description.vocabulary :: (headersAll slots ++ protocolHeadersAll protocols)
termination_by structural whole => whole

def protocolHeadersAll : List (ResolvedDescription × List Size) → List Vocabulary
  | [] => []
  | (protocol, _) :: rest => protocolHeaders protocol ++ protocolHeadersAll rest
termination_by structural protocols => protocols

end

/-- The key of the first name that a vocabulary lacks of what a text declares: of a type, a function
or an operation, and else of a kind of messages. -/
def missing? (whole part : Vocabulary) : Option Key :=
  lacking? whole part <|>
    (part.kinds.find? fun kind => whole.kind? kind.key != some kind).map (·.key)

/-- **Why a scheme has no instance** over a deployment that the library closes, at the most coins of
a block. It is the first of these conditions of `CheckedScheme.deployed` that fails: a function
answers what each unit asks of a hash, the units have a meaning together, the deployment has what
the protocol and the relation mention and what these reach, and the line gives the coins of the
verifier. The last sentence is for every other condition. -/
def whyNone (scheme : CheckedScheme) (choices : DeploymentChoices) (widest : Nat) : String :=
  let unanswered := choices.all.filter fun use => !HashRule.answerAll
    ((QuodLibrary.catalogue.place widest use).toList.map (use, ·.declarations.owned))
  if !unanswered.isEmpty then
    s!"the library has no function under the name " ++
      listed (unanswered.flatMap (·.implementations.map fun (.named name) => name)) ++
      s!" that answers for the use {listed (unanswered.map (·.key))}"
  else match QuodLibrary.catalogue.assembly choices widest with
  | none => "the units of its deployment have no meaning together"
  | some ⟨v, a⟩ =>
    match (scheme.stages.flatMap protocolHeaders ++ headers scheme.relation).findSome?
        (missing? v) with
    | some key =>
      s!"its deployment does not have {shown key} as the text has it, and each unit that its " ++
        "protocol, its relation or what they call mentions needs a line there, as does each " ++
        "kind of messages"
    | none =>
      let scheme := scheme.over choices widest
      let readers := QuodLibrary.catalogue.registry QuodLibrary.provers choices widest
        a.library.interpretation.ranks.sizes
      if scheme.coinsPermitted readers then "it is not admitted over its deployment"
      else "its line does not give every coin that its verifier draws at these static naturals"

/-- **A scheme of a text at static naturals, with its instance and its prover**, or why there is
none. The capacity is the widest block of coins that the verifier draws at these naturals. The
instance is over the choices of the text, and what a scheme says of a deployment by itself is not
read, so this one says none.

Owed: the numbers of the scheme. No statement takes them (`Quod.Datum.Number`), so they are left out
here, and a goal that reads one is proved by no theorem. -/
def place (made : SchemeDefinition) (naturals : List Nat) : Except String Placed := do
  let name := shown made.name
  unless naturals.length = made.naturals.length do
    throw s!"{name} has the static naturals {listed made.naturals}"
  let scheme : CheckedScheme := ⟨made.stages, made.relation, .direct, naturals, made.goals⟩
  unless bounded scheme do
    throw (s!"the claim, the witness and the transcript of {name} have more than {most} parts " ++
      "at these static naturals, and this command runs none so large")
  let some (widest, _) := scheme.needs
    | throw s!"{name} has no verifier at these static naturals"
  unless made.choices.carrier.transport?.isSome do
    throw s!"{name} is not over a line, and this command runs no other deployment"
  unless (made.choices.close QuodLibrary.records widest).isSome do
    throw (s!"the library does not close the deployment of {name}, with {widest} as the most " ++
      "coins of a block")
  let some (whole, prover) := scheme.deployed QuodLibrary.catalogue QuodLibrary.provers made.choices
    | throw s!"{name} has no instance: {whyNone scheme made.choices widest}"
  return ⟨scheme, whole, prover⟩

/-- The schemes of a text at static naturals, where each has an instance. -/
def placed (text naturals : List Nat) : List (Option Placed) :=
  match read text with
  | .error _ => []
  | .ok environment => environment.schemes.map fun made => (place made naturals).toOption

/-- Of the schemes of a text at static naturals, whether each has the instance of a scheme that is
given, whether it has its prover, and whether it is proved. -/
def compared (released : Placed) (text naturals : List Nat) : List (Option (Bool × Bool × Bool)) :=
  (placed text naturals).map fun found => found.map fun made =>
    (made.whole = released.whole, made.prover = released.prover, made.proved)

/-! ## The claim and the witness -/

/-- The value that a process gives, where it gives one with no operation. -/
def given {v : Vocabulary} {I : Interpretation v} {α : Type} (process : Process I α) : Option α :=
  OracleComp.construct (C := fun _ => Option α) some (fun _ _ _ => none) process

/-- Whether a relation in code holds of a claim and a witness. -/
def holds {v : Vocabulary} (I : Interpretation v) (relation : Resolved) (naturals : List Nat)
    (claim witness : Val I.carrier) : Bool :=
  match given (meaning I relation naturals [claim, witness]) with
  | some (.bool true) => true
  | _ => false

/-- **A value that is written beside a text**, at a type, and its canonical bytes in a format. The
expression is read at the type. Where that refuses it, it is read at `bytes`, and what it gives is
the canonical bytes. So a value is written that no expression gives, as a number below a bound or an
element of a field. -/
def valueOf {v : Vocabulary} (I : Interpretation v) (format : Nat) (environment : Environment)
    (type : Ty) (text : List Nat) : Except String (Val I.carrier × List UInt8) := do
  let ground := type.eval [] [] []
  match environment.value type text with
  | .ok whole =>
    let some typed := (given (meaning I whole [] [])).bind (decode I.carrier ground)
      | throw "the expression gives no value"
    return (encode I.carrier ground typed, writeValue I.formats format ground typed)
  | .error refusal =>
    let .ok whole := environment.value .bytes text
      | throw s!"{refusal.shown}; nor is it an expression of the type `bytes`"
    let some (.bytes written) := given (meaning I whole [] [])
      | throw "the expression gives no value"
    let some (typed, []) := readValue I.formats format ground written.data.toList
      | throw "these bytes are the canonical bytes of no value of the type"
    return (encode I.carrier ground typed, written.data.toList)

/-- What is run: a scheme at its instance, and the canonical bytes of a claim and a witness. -/
structure Prepared where
  placed : Placed
  claim : List UInt8
  witness : List UInt8

/-- The scheme that a text says under a name, at static naturals, with a claim and a witness that
the relation of the scheme holds of, or why there is nothing to run. -/
def prepare (text : List Nat) (name : String) (naturals : List Nat) (claim witness : List Nat) :
    Except String Prepared := do
  let environment ← (read text).mapError fun refusal => s!"the text:{refusal.shown}"
  let some made := environment.schemes.find? (shown ·.name = name)
    | throw (s!"the text has no scheme {name}; its schemes are " ++
        listed (environment.schemes.map (·.name)))
  let placed ← place made naturals
  let choices := placed.whole.deployment.choices
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly choices placed.whole.deployment.capacity
    | throw "the deployment has no meaning in the library"
  let I := a.model.interpretation
  let types := placed.scheme.relation.signature.parameters.map
    (Ty.instantiate (naturals.map .literal) [])
  let [claimed, known] := types | throw "the relation is not of a claim and a witness"
  let given := fun (what : String) (type : Ty) (text : List Nat) =>
    (valueOf I choices.format environment type text).mapError (s!"the {what}: {·}")
  let (stated, claim) ← given "claim" claimed claim
  let (known, witness) ← given "witness" known witness
  unless holds I placed.scheme.relation naturals stated known do
    throw s!"the relation {shown made.related} does not hold of the claim and the witness"
  return ⟨placed, claim, witness⟩

/-! ## The verdict on a proof -/

/-- A verdict in a word, where there is one. -/
def shownVerdict : Option Bool → String
  | some true => "accepted"
  | some false => "rejected"
  | none => "none"

/-- **The verdict on a proof**, whether it is accepted, where the native verifier and the instance
in Lean (`Quod.Datum.Instance.verdict`) give one and the same. Where they do not, both are said. -/
def oneVerdict (native : Bool) (inLean : Option Bool) : Except String Bool :=
  if inLean = some native then .ok native
  else .error (s!"the verdicts on the proof differ: `erat verify` gives " ++
    s!"{shownVerdict (some native)}, and the instance in Lean gives {shownVerdict inLean}")

end

public section

/-- **The schemes are those that the data of a text have**: the two are read in one way. -/
theorem schemes_read (text : List Nat) :
    (elaborateWith textUnits text textRecords).map (·.schemes) =
      (read text).map (·.schemes) := by
  simp only [elaborateWith, elaborateFile, read]
  cases parse text with
  | error => rfl
  | ok file =>
    simp only [bind, Except.bind]
    cases Environment.ofFile ⟨[], [], [], []⟩ textUnits textRecords file <;> rfl

variable {v : Vocabulary} {I : Interpretation v}

/-- A process gives a value exactly where it is this value alone. -/
theorem given_iff {α : Type} {process : Process I α} {value : α} :
    given process = some value ↔ process = pure value := by
  induction process using OracleComp.inductionOn with
  | pure other => simp [given]
  | query_bind node rest _ => simp [given]

/-- **The command asks the relation as a game does.** -/
theorem holds_iff {relation : Resolved} {naturals : List Nat} {claim witness : Val I.carrier} :
    holds I relation naturals claim witness = true ↔
      relates I relation naturals [claim, witness] := by
  unfold holds relates
  rw [← given_iff]
  split
  next same => simp [same]
  next other => simp only [Bool.false_eq_true, false_iff]; exact other

end

end QuodSchemesTests.Support.Path
