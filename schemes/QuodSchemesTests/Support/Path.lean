module

public import Demonstrandum.Publication.Goal
public import Demonstrandum.Statement.Published.Scheme
public import Quod.Cli.Data
public import Quod.Datum.Equality
public import Quod.Frontend.Beside
public import QuodLibrary.Arithmetic.Primality
public import QuodLibrary.Provers
public import QuodLibrary.Transport.Wrapper
public import QuodSchemes.EqualLogarithm.Published
public import QuodSchemes.EqualRatioLine.Published
public import QuodSchemes.OpenedEntry.Published
public import QuodSchemes.RepeatedRound.Published
public import QuodSchemes.SumCheck.Published
public import QuodSchemes.SumCheck.Released
public import QuodSchemesTests.Support.Units
public import Lean.Elab.Term
public meta import Lean.Elab.Term
public meta import Lean.Util.CollectAxioms

/-!
# What is proved of a scheme that a text says

`just path` and `just instance` take a text and a scheme of it at static naturals, and say which
goals of the scheme are proved. The first runs it on a claim and a witness too. This module decides
everything but the verdict of the native tool.

**The instance is that of the text** (`place`). The text is read as `just data` reads it, the
deployment is closed at the library's catalogue, and the verifier and the prover are generated from
the scheme (`CheckedScheme.deployed`).

**A goal is proved where a theorem of the library publishes it** (`theoremOf`): `published` holds
the theorems that state `GoalPublished`, each with its proof. One is about one instance, or it is
over naturals that give those of its instance, and holds where its premises do (`Publishing`). A
goal has one of these where the instance, the code of the relation and the goal with the expression
of its error are equal as data to those of the theorem at some arguments, and the prover too for a
goal of completeness: soundness holds with every prover (`published_with`). So the goal is published
of the instance of the text (`published_of_theoremOf`). A scheme is proved where it has a goal and
each of its goals has a theorem (`published_of_proved`). No file is asked, and no digest is
compared.

**What the list leaves out** is a theorem with a premise that no program decides, or over something
else than naturals, a prover and premises, and one whose entry rests on an axiom beside the given
ones (`entryOf`), by its proof or by what decides a premise. And it leaves out a theorem that says a
goal in other words, as one at the digest of the instance, or through a definition. So a goal
without a theorem is one for which this list has none.

**The claim and the witness** are expressions beside the text, or the canonical bytes of values
(`valueOf`), and the relation of the scheme is run on them. It gives the value true exactly where it
holds of them as a game asks it (`holds_iff`).

**A scheme is run up to a size** (`most`), which bounds the types of its claim, its witness and its
transcript at the static naturals, written out. An instance is made up to that size of its
transcript alone. So a count of rounds that no run goes through is refused before anything is made
for each round. A natural in a claim or a witness has a number of digits at the most (`mostDigits`),
and a longer one is refused before it is read or written (`past`, `allShort`).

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
  /-- The naturals that the theorem is taken at, each under the name that it has there. A theorem
  about one instance is over none. -/
  arguments : List (String × Nat)
  whole : Quod.Datum.Instance
  prover : Resolved
  relation : Resolved
  goal : Goal Resolved
  holds : GoalPublished QuodLibrary.catalogue whole prover relation goal

/-- **A theorem of the library that publishes a goal**, at all naturals at which its premises hold.
Each is a static natural of its instance, or counts one from another start: a theorem about `n + 1`
rounds is over `n`. -/
structure Publishing where
  name : String
  /-- How many naturals it is over. A theorem about one instance is over none. -/
  over : Nat
  /-- The relation and the goal that it is about, at its naturals. As code of a text they are the
  same at all of them. -/
  about : List Nat → Resolved × Goal Resolved
  /-- The instance that it is about at them, where this rests on no premise. -/
  whole : List Nat → Option Quod.Datum.Instance
  /-- What it proves at them, with a prover, or the premise that does not hold there, with the
  naturals each under its name. -/
  proves : List Nat → Resolved → Except (String × List (String × Nat)) Proved

end

section Collect

open Lean Elab Meta

/-- The axioms that an entry of the list may rest on. -/
public meta def taken : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Which of some constants rests on an axiom beside the given ones, and on which: the first. -/
public meta def restsBeside? (names : Array Lean.Name) (axioms : List Lean.Name := taken) :
    MetaM (Option MessageData) := do
  for name in names do
    for used in ← collectAxioms name do
      unless axioms.contains used do return some m!"{name} rests on the axiom {used}"
  return none

/-- What a proposition is decided by, where that is a program: none where it is a choice. Whether a
number is a prime is decided as the library does it (`Primes.decided`), since the decision of
Mathlib does not end at the size of a field. -/
meta def decided? (proposition : Expr) : MetaM (Option Expr) := do
  let primes := mkConst ``QuodLibrary.Arithmetic.Primes.decided
  withLocalDecl `primes .instImplicit (← inferType primes) fun known => do
    let some decided ← synthInstance? (mkApp (mkConst ``Decidable) proposition) | return none
    let decided := decided.replaceFVar known primes
    let environment ← getEnv
    return if decided.getUsedConstants.any (isNoncomputable environment) then none
      else some decided

/-- **What a theorem says, as an entry of the list** (`Publishing`), or why it has none. The theorem
says `GoalPublished` at the library's catalogue, and what it is over is of three kinds: naturals, in
the order of the static naturals, a program, which is the prover, and premises. A premise is decided
at the naturals, and where it holds the entry is the theorem applied to its proof. The relation and
the goal are to be over the naturals alone. Every constant of the entry is to rest on the given
axioms alone: the theorem, and what decides a premise of it, which can give a premise that is
false. -/
public meta def entryOf (name : Lean.Name) (type : Expr) (axioms : List Lean.Name := taken) :
    MetaM (Except MessageData Expr) :=
  forallTelescope type fun given statement => do
    let about := statement.consumeMData.getAppArgs
    let isOf (kind : Lean.Name) (one : Expr) := return (← whnfR (← inferType one)).isConstOf kind
    let (naturals, others) := (← given.filterM (isOf ``Nat), ← given.filterM (notM <| isOf ``Nat ·))
    let provers ← others.filterM (isOf ``Resolved)
    let relationAndGoal ← mkAppM ``Prod.mk #[about[3]!, about[4]!]
    if let some one := others.find? (relationAndGoal.containsFVar ·.fvarId!) then
      return .error (← addMessageContext
        m!"its relation or its goal is over {one} : {← inferType one}")
    let shown := toExpr (privateToUserName name).toString
    let named ← naturals.mapM fun one => do
      mkAppM ``Prod.mk #[toExpr (← one.fvarId!.getUserName).toString, one]
    let named ← mkListLit (← mkAppM ``Prod #[mkConst ``String, mkConst ``Nat]) named.toList
    let entry := mkAppN (mkConst ``Proved.mk)
      (#[shown, named] ++ about.extract 1 5 ++ #[mkAppN (mkConst name) given])
    let unmet ← mkAppM ``Prod #[mkConst ``String, ← inferType named]
    let mut proves ← mkAppOptM ``Except.ok #[unmet, none, entry]
    let result ← inferType proves
    for one in others.reverse do
      if provers.contains one then continue
      let kind ← inferType one
      unless ← isProp kind do
        return .error (← addMessageContext m!"it is over {one} : {kind}")
      let some decided ← decided? kind
        | return .error (← addMessageContext m!"no program decides its premise {kind}")
      let fails ← mkAppOptM ``Except.error
        #[none, mkConst ``Proved, ← mkAppM ``Prod.mk #[toExpr (← ppExpr kind).pretty, named]]
      proves := mkAppN (mkConst ``dite [.succ .zero]) #[result, kind, decided,
        ← mkLambdaFVars #[one] proves,
        ← withLocalDeclD `fails (mkNot kind) fun no => mkLambdaFVars #[no] fails]
    let whole ← if others.any (about[1]!.containsFVar ·.fvarId!)
      then mkAppOptM ``Option.none #[mkConst ``Quod.Datum.Instance]
      else mkAppM ``Option.some #[about[1]!]
    withLocalDeclD `taken (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) fun taken =>
    withLocalDeclD `prover (mkConst ``Resolved) fun prover => do
      let natural := fun (place : Nat) (_ : Expr) =>
        mkApp4 (mkConst ``List.getD [.zero]) (mkConst ``Nat) taken (mkNatLit place) (mkNatLit 0)
      let atThese := fun (one : Expr) =>
        (one.replaceFVars naturals (naturals.mapIdx natural)).replaceFVars provers
          (provers.map fun _ => prover)
      let entry := mkAppN (mkConst ``Publishing.mk) #[shown, toExpr naturals.size,
        ← mkLambdaFVars #[taken] (atThese relationAndGoal),
        ← mkLambdaFVars #[taken] (atThese whole),
        ← mkLambdaFVars #[taken, prover] (atThese proves)]
      if let some why ← restsBeside? (#[name] ++ entry.getUsedConstants) axioms then
        return .error why
      return .ok entry

/-- The theorems of the modules under a root that say `GoalPublished` at the library's catalogue,
each as an entry of the list or with why it has none: first those that are over nothing, each part
in the order of the names. -/
public meta def publishedGoals (root : Lean.Name) (axioms : List Lean.Name := taken) :
    MetaM (List (Lean.Name × Except MessageData Expr)) := do
  let environment ← getEnv
  let mut found : Array (Lean.Name × Expr) := #[]
  for (name, info) in environment.constants.toList do
    let some index := environment.getModuleIdxFor? name | continue
    unless root.isPrefixOf environment.header.moduleNames[index.toNat]! do continue
    let statement := info.type.getForallBody.consumeMData
    unless statement.isAppOfArity ``GoalPublished 5 && wasOriginallyTheorem environment name do
      continue
    unless statement.getAppArgs[0]!.isConstOf ``QuodLibrary.catalogue do continue
    found := found.push (name, info.type)
  let (over, alone) := (found.qsort (·.1.toString < ·.1.toString)).toList.partition (·.2.isForall)
  (alone ++ over).mapM fun (name, type) => return (name, ← entryOf name type axioms)

/-- The list of the theorems of `publishedGoals` that have an entry (`List Publishing`). -/
elab "published_goals% " root:ident : term => do
  let entries ← publishedGoals root.getId
  mkListLit (mkConst ``Publishing) (entries.filterMap (·.2.toOption))

/-- The entry of one theorem (`Publishing`). It is an error to have none. -/
elab "published_goal% " name:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo name
  match ← entryOf name (← getConstInfo name).type with
  | .ok entry => return entry
  | .error why => throwError why

end Collect

@[expose] public section

/-- **The theorems of the library that publish a goal**, each at the naturals at which its premises
hold. -/
def published : List Publishing := published_goals% QuodSchemes

/-- Whether a theorem is over as many naturals as an instance is at, or is about one instance. -/
def Publishing.fits (stated : Publishing) (naturals : List Nat) : Bool :=
  stated.over = 0 || stated.over = naturals.length

/-- The naturals at which a theorem is taken, for an instance at static naturals. They are these
themselves, but where the theorem counts one from another start. So its instance is made at the
static naturals, and as far as a natural of that instance is above the one asked for, so far below
it is the one that the theorem is taken at. -/
def Publishing.argumentsAt (stated : Publishing) (naturals : List Nat) : List Nat :=
  match stated.whole naturals with
  | some whole => naturals.zipWith (fun natural there => 2 * natural - there) whole.naturals
  | none => naturals

/-- What a theorem proves, where it publishes a goal of an instance at static naturals, with a
prover and the code of a relation. Its relation and its goal are compared first, at these naturals,
so nothing is made of a theorem about another scheme. A goal of soundness holds whatever the prover
is, so there the prover of the theorem can be another. -/
def Publishing.of? (stated : Publishing) (naturals : List Nat) (whole : Quod.Datum.Instance)
    (prover relation : Resolved) (goal : Goal Resolved) : Option Proved :=
  if stated.fits naturals && decide (stated.about naturals = (relation, goal)) then
    match stated.proves (stated.argumentsAt naturals) prover with
    | .error _ => none
    | .ok entry =>
      if entry.whole = whole ∧ (goal.property = Property.soundness ∨ entry.prover = prover) ∧
        entry.relation = relation ∧ entry.goal = goal then some entry else none
  else none

/-- The theorem that publishes a goal of an instance at static naturals, with a prover and the code
of a relation: the first that does. -/
def theoremOf (theorems : List Publishing) (naturals : List Nat) (whole : Quod.Datum.Instance)
    (prover relation : Resolved) (goal : Goal Resolved) : Option Proved :=
  theorems.findSome? (·.of? naturals whole prover relation goal)

/-- A scheme of a text at static naturals, with its instance and its prover. -/
structure Placed where
  scheme : CheckedScheme
  whole : Quod.Datum.Instance
  prover : Resolved

/-- The goals of a scheme, each with the theorem that publishes it, where one does. -/
def Placed.goals (placed : Placed) (theorems : List Publishing := published) :
    List (Goal Resolved × Option Proved) :=
  let scheme := placed.scheme
  scheme.goals.map fun goal =>
    (goal, theoremOf theorems scheme.naturals placed.whole placed.prover scheme.relation goal)

/-- Whether goals are proved: there is one, and each has a theorem. -/
def allProved (goals : List (Goal Resolved × Option Proved)) : Bool :=
  !goals.isEmpty && goals.all (·.2.isSome)

/-- Whether a scheme is proved: its goals are. -/
def Placed.proved (placed : Placed) (theorems : List Publishing := published) : Bool :=
  allProved (placed.goals theorems)

/-- What keeps a theorem from publishing a goal. -/
inductive Kept where
  /-- A premise of it that does not hold, with the naturals that the theorem is taken at. -/
  | premise (said : String) (arguments : List (String × Nat))
  /-- What is another in what it says of the instance: the prover, where this counts, the relation
  or the bound. -/
  | others (what : List String)

/-- The theorems that are near to a goal of a scheme, which none publishes, each with what keeps it
from that. Each is about the instance of the scheme: those that say this goal of it under a premise
that does not hold, and those that say the property of the goal. Of the theorems at every size the
second are looked for where the relation or the goal is the same.

The instance is compared before a premise is decided. A theorem whose instance rests on a premise
has none where the premise does not hold, and is not near. At every size such a theorem is looked at
only if the relation is the same: another scheme can have the same goal, and at its naturals the
premise may take too long to decide. -/
def Placed.near (placed : Placed) (goal : Goal Resolved) (theorems : List Publishing := published) :
    List (String × Kept) :=
  let naturals := placed.scheme.naturals
  (theorems.filter (·.fits naturals)).filterMap fun stated =>
    let (relation, other) := stated.about naturals
    let same := (decide (relation = placed.scheme.relation), decide (other = goal))
    let arguments := stated.argumentsAt naturals
    let alike := match stated.whole arguments with
      | some whole => (stated.over = 0 || same.1 || same.2) && decide (whole = placed.whole)
      | none => stated.over = 0 || same.1
    if other.property = goal.property ∧ alike = true then
      match stated.proves arguments placed.prover with
      | .error (said, named) =>
        if same = (true, true) ∧ stated.whole arguments = some placed.whole then
          some (stated.name, .premise said named)
        else none
      | .ok entry =>
        if entry.whole = placed.whole then
          some (stated.name, .others
            ((if goal.property = Property.soundness ∨ entry.prover = placed.prover then []
              else ["prover"]) ++
            (if entry.relation = placed.scheme.relation then [] else ["relation"]) ++
              if entry.goal = goal then [] else ["bound"]))
        else none
    else none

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
theorem published_of_theoremOf {theorems : List Publishing} {naturals : List Nat}
    {whole : Quod.Datum.Instance} {prover relation : Resolved} {goal : Goal Resolved}
    {entry : Proved} (found : theoremOf theorems naturals whole prover relation goal = some entry) :
    GoalPublished QuodLibrary.catalogue whole prover relation goal := by
  obtain ⟨stated, -, gives⟩ := List.exists_of_findSome?_eq_some found
  unfold Publishing.of? at gives
  split at gives <;> try contradiction
  split at gives <;> try contradiction
  split at gives <;> try contradiction
  next same =>
    obtain ⟨rfl, sound | rfl, rfl, rfl⟩ := same
    all_goals cases Option.some.inj gives
    · exact published_with sound entry.holds prover
    · exact entry.holds

/-- **Of a scheme that is proved each goal is published of its instance**, and there is one. -/
theorem published_of_proved {placed : Placed} {theorems : List Publishing}
    (whole : placed.proved theorems = true) :
    placed.scheme.goals ≠ [] ∧ ∀ goal ∈ placed.scheme.goals, GoalPublished QuodLibrary.catalogue
      placed.whole placed.prover placed.scheme.relation goal := by
  simp only [Placed.proved, allProved, Placed.goals, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, ne_eq, List.map_eq_nil_iff, List.all_map, List.all_eq_true,
    Function.comp_apply] at whole
  refine ⟨whole.1, fun goal inside => ?_⟩
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (whole.2 goal inside)
  exact published_of_theoremOf found

end

/-! ## The scheme of a text at static naturals -/

@[expose] public section

/-- The declarations of a text, beside the units and the records beside which `just data` reads the
text of a scheme. -/
def read (text : List Nat) : Except Refusal Environment := do
  Environment.ofFile textUnits textRecords (← parse text)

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

/-- The most parts that the types of a scheme have together, written out, where a command takes it
(`bounded`). -/
def most : Nat := 2 ^ 16

/-- The type of the transcript of a description in hand, at its naturals. -/
def transcriptAt : ResolvedDescription → List Nat → GroundTy
  | .mk description own families _ _ _ _, naturals =>
    description.signature.transcript.eval (naturals.drop own)
      (families.map (Ty.family (naturals.take own) [] [])) []

/-- Whether the types of the transcripts of a scheme have at most `most` parts together, and with
them those of a claim and a witness, where the scheme is run on these. -/
def bounded (scheme : CheckedScheme) (run : Bool) : Bool :=
  (leftAfterAll ((if run then parametersAt scheme.relation scheme.naturals else []) ++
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
      let deployment := QuodLibrary.catalogue.deployment QuodLibrary.provers choices widest
      if scheme.coinsDrawn deployment a.library.interpretation.ranks.sizes then
        "it is not admitted over its deployment"
      else "its line does not give every coin that its verifier draws at these static naturals"

/-- **A scheme of a text at static naturals, with its instance and its prover**, or why there is
none. The capacity is the widest block of coins that the verifier draws at these naturals. Where the
scheme is to run on a claim and a witness, their types are bounded with that of the transcript,
before the instance is made.

Owed: the numbers of the scheme. No statement takes them (`Quod.Datum.Number`), so they are left out
here, and a goal that reads one is proved by no theorem. -/
def place (made : SchemeDefinition) (naturals : List Nat) (run : Bool := false) :
    Except String Placed := do
  let name := shown made.name
  unless naturals.length = made.naturals.length do
    throw s!"{name} has the static naturals {listed made.naturals}"
  let scheme : CheckedScheme := ⟨made.stages, made.relation, naturals, made.goals⟩
  unless bounded scheme run do
    throw (if run then
        s!"the claim, the witness and the transcript of {name} have more than {most} parts at " ++
          "these static naturals, and this command runs none so large"
      else s!"the transcript of {name} has more than {most} parts at these static naturals, and " ++
        "this command makes no instance so large")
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

/-- The most digits to the base 128 of a natural in a claim or a witness. The length of a string and
the position of a case are such naturals. Lean reads and writes a natural by a step on the whole of
it for each digit (`Quod.Bytes.Natural`), so the time grows as the square of the digits, and so does
the memory of a write. One of so many digits is written in a quarter of a second, and one of 32
times as many takes more memory than most computers have. -/
def mostDigits : Nat := 2 ^ 14

/-- Whether bytes begin with a natural of more than so many digits: with as many that have their
high bit set. -/
def longer : (digits : Nat) → List UInt8 → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | digits + 1, byte :: rest => decide (128 ≤ byte) && longer digits rest

/-- A natural at the front of bytes and the bytes after it, none where it has more than so many
digits. Of what is no natural nothing is left. -/
def short (digits : Nat) (bytes : List UInt8) : Option (Nat × List UInt8) :=
  if longer digits bytes then none else some ((Bytes.readNatural bytes).getD (0, []))

variable {carrier : Carriers}

mutual

/-- **Go past a value of a type at the front of bytes** as `readValue` reads one, which gives the
bytes after it. None where a natural that it would read has more than so many digits. Where the
bytes are no value, nothing is left of them, which has no such natural: `readValue` is to refuse
them. -/
def past (digits : Nat) (formats : Formats carrier) (format : Nat) :
    GroundTy → List UInt8 → Option (List UInt8)
  | .nat, bytes | .bounded _, bytes => (short digits bytes).map (·.2)
  | .bytes, bytes => (short digits bytes).map fun (length, rest) => rest.drop length
  | .sequence length item, bytes =>
    Fin.foldlM length (fun bytes position => past digits formats format (item position) bytes) bytes
  | .tuple types, bytes => pastAll digits formats format types bytes
  | .variant cases, bytes => match short digits bytes with
    | some (position, rest) => pastCase digits formats format cases position rest
    | none => none
  | type, bytes => some (((readValue formats format type bytes).map (·.2)).getD [])
termination_by structural type => type

/-- Go past the values of a tuple. -/
def pastAll (digits : Nat) (formats : Formats carrier) (format : Nat) :
    List GroundTy → List UInt8 → Option (List UInt8)
  | [], bytes => some bytes
  | type :: rest, bytes => match past digits formats format type bytes with
    | some bytes => pastAll digits formats format rest bytes
    | none => none
termination_by structural types => types

/-- Go past a value of the case at a position. -/
def pastCase (digits : Nat) (formats : Formats carrier) (format : Nat) :
    List GroundTy → Nat → List UInt8 → Option (List UInt8)
  | [], _, _ => some []
  | type :: _, 0, bytes => past digits formats format type bytes
  | _ :: rest, position + 1, bytes => pastCase digits formats format rest position bytes
termination_by structural types => types

end

/-- Whether each natural of a value has at most so many digits. -/
def allShort (digits : Nat) : Val carrier → Bool
  | .nat value => value < 128 ^ digits
  | .sequence items => items.all (allShort digits)
  | .tuple items => items.all (allShort digits)
  | .inject _ value => allShort digits value
  | _ => true

/-- A value as a word of the command gives it: an expression, or the bytes of a file. -/
inductive Handed where
  | written (text : List Nat)
  | held (bytes : ByteArray)

/-- **A value that stands beside a text**, at a type, and its canonical bytes in a format. An
expression is read at the type. Where that refuses it, it is read at `bytes`, and what it gives is
the canonical bytes, as the bytes of a file are. So a value is written that no expression gives, as
a number below a bound or an element of a group. A value with a natural of more than `mostDigits`
digits is refused. -/
def valueOf {v : Vocabulary} (I : Interpretation v) (format : Nat) (environment : Environment)
    (type : Ty) (handed : Handed) : Except String (Val I.carrier × ByteArray) := do
  let ground := type.eval [] [] []
  let long := s!"a natural in it has more than {mostDigits} digits to the base 128, and this " ++
    "command takes none so long"
  let canonical := fun (bytes : ByteArray) => do
    unless (past mostDigits I.formats format ground bytes.data.toList).isSome do throw long
    let some (typed, []) := readValue I.formats format ground bytes.data.toList
      | throw "these bytes are the canonical bytes of no value of the type"
    return (encode I.carrier ground typed, bytes)
  match handed with
  | .held bytes => canonical bytes
  | .written text => match environment.value type text with
    | .ok whole =>
      let some typed := (given (meaning I whole [] [])).bind (decode I.carrier ground)
        | throw "the expression gives no value"
      unless allShort mostDigits (encode I.carrier ground typed) do throw long
      return (encode I.carrier ground typed, ⟨(writeValue I.formats format ground typed).toArray⟩)
    | .error refusal =>
      let .ok whole := environment.value .bytes text
        | throw s!"{refusal.shown}; nor is it an expression of the type `bytes`"
      let some (.bytes written) := given (meaning I whole [] [])
        | throw "the expression gives no value"
      canonical written

/-- What is run: a scheme at its instance, and the canonical bytes of a claim and a witness. -/
structure Prepared where
  placed : Placed
  claim : ByteArray
  witness : ByteArray

/-- The declarations of a text, and the scheme that it says under a name at static naturals, with
its instance and its prover, or why there is none (`place`). -/
def placeIn (text : List Nat) (name : String) (naturals : List Nat) (run : Bool := false) :
    Except String (Environment × SchemeDefinition × Placed) := do
  let environment ← (read text).mapError fun refusal => s!"the text:{refusal.shown}"
  let some made := environment.schemes.find? (·.name = Key.ofName name)
    | throw (s!"the text has no scheme {name}; its schemes are " ++
        listed (environment.schemes.map (·.name)))
  return (environment, made, ← place made naturals run)

/-- The scheme that a text says under a name, at static naturals, with a claim and a witness that
the relation of the scheme holds of, or why there is nothing to run. -/
def prepare (text : List Nat) (name : String) (naturals : List Nat) (claim witness : Handed) :
    Except String Prepared := do
  let (environment, made, placed) ← placeIn text name naturals (run := true)
  let choices := placed.whole.deployment.choices
  let some ⟨_, a⟩ := QuodLibrary.catalogue.assembly choices placed.whole.deployment.capacity
    | throw "the deployment has no meaning in the library"
  let I := a.model.interpretation
  let types := placed.scheme.relation.signature.parameters.map
    (Ty.instantiate (naturals.map .literal) [])
  let [claimed, known] := types | throw "the relation is not of a claim and a witness"
  let given := fun (what : String) (type : Ty) (handed : Handed) =>
    (valueOf I choices.format environment type handed).mapError (s!"the {what}: {·}")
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
    cases Environment.ofFile textUnits textRecords file <;> rfl

/-- So **what the command takes from a text is the scheme of its data** that has the name, with its
instance and its prover. -/
theorem placeIn_eq {text : List Nat} {schemes : List SchemeDefinition}
    (gives : (elaborateWith textUnits text textRecords).map (·.schemes) = .ok schemes)
    (name : String) (naturals : List Nat) (run : Bool := false) :
    ((placeIn text name naturals run).toOption.map (·.2.2)) =
      (schemes.find? (·.name = Key.ofName name)).bind fun made =>
        (place made naturals run).toOption := by
  rw [schemes_read] at gives
  unfold placeIn
  cases found : read text with
  | error why => rw [found] at gives; cases gives
  | ok environment =>
    rw [found] at gives
    cases Except.ok.inj gives
    simp only [Except.mapError, bind, Except.bind]
    cases environment.schemes.find? (·.name = Key.ofName name) with
    | none => rfl
    | some made => simp only [Option.bind_some]; cases place made naturals run <;> rfl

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
