module

import DemonstrandumTests.Support.KernelRfl
import QuodSchemesTests.Support.Path
import QuodTests.Support.SourceText
meta import DemonstrandumTests.Support.Published
meta import QuodSchemes.EqualRatioLine.Published
meta import QuodSchemes.OpenedEntry.Published
meta import QuodSchemes.RepeatedRound.Published
meta import QuodSchemesTests.Support.Bound
meta import QuodSchemesTests.Support.Path
meta import QuodSchemesTests.Support.RunPath

/-!
# The repeated round from its text to its theorems

What `just path` decides without the native tool, at the text of the repeated round and at texts in
which one passage is changed. At two rounds and challenges of a whole byte the text gives the
instance and the prover of the published theorems, and each of its goals has a theorem about this
instance. At another count of rounds the theorems at every size publish the goals, and where a
premise of one does not hold it is the premise that is said. The scheme is not proved with a smaller
bound, with another relation and with no goal, where its instance is the released one all the same.

Each thing that the command refuses is refused here, with the sentence that it says. The list that a
goal is looked up in is compared with the published theorems of the schemes. Those that state a goal
and have no entry in the list are named, with why. A theorem has none where it rests on an axiom
beside the given ones, or where what decides a premise of it does. How large a bound is said to be
is evaluated at its edges.

The lines on the goals and what stands after them are compared as they are printed, where both goals
have a theorem and where one has.
-/

namespace QuodSchemesTests.RepeatedRound.Path

open Demonstrandum Quod.Datum Quod.Frontend QuodSchemesTests.Support.Path
open QuodSchemesTests.Support.Bound (Magnitude magnitude magnitudeAt)
open QuodSchemes.RepeatedRound (scheme deployed proverCode)
open DemonstrandumTests.Support (Published)

/-- The text of the scheme. -/
local macro "text%" : term =>
  `(file_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod")

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/RepeatedRound/repeated_round.quod" $old $new)

/-! ## The scheme of the text -/

/-- The scheme at static naturals, with its instance and its prover. -/
def made (count top : Nat) : Placed := ⟨scheme count top, deployed count top, proverCode⟩

/-- The scheme, the instance and the prover that the published theorems are about. -/
def released : Placed := made 2 255

/-- **The text gives the released scheme, instance and prover**, at two rounds and challenges of a
whole byte. -/
theorem placed_text : placed text% [2, 255] = [some released] := by kernel_rfl

theorem released_proved : released.proved = true := by kernel_rfl

/-- So **each goal that the text states is published of the instance that the text gives**. -/
example (goal : Goal Resolved) (stated : goal ∈ released.scheme.goals) :
    GoalPublished QuodLibrary.catalogue released.whole released.prover released.scheme.relation
      goal :=
  (published_of_proved released_proved).2 goal stated

/-! ## The scheme at other static naturals -/

/-- At other naturals the text gives another instance, and the prover is the same code. -/
theorem placed_others : ([[3, 255], [8, 7]].map (placed text%)) =
    [[some (made 3 255)], [some (made 8 7)]] := by kernel_rfl

/-- **At another count of rounds the scheme is proved too.** -/
theorem other_proved : (made 3 255).proved = true := by kernel_rfl

/-- The theorems that publish the goals of a scheme, each with the naturals that it is taken at. -/
def theoremsOf (made : Placed) (theorems : List Publishing := published) :
    List (String × List (String × Nat)) :=
  (made.goals theorems).filterMap fun (_, found) => found.map fun entry =>
    (entry.name, entry.arguments)

/-- The theorems at every size are taken there, and at the released naturals those that are about
the one instance. -/
example : [released, made 3 255].map theoremsOf =
    [[("QuodSchemes.RepeatedRound.Published.sound_bytes_goal", []),
        ("QuodSchemes.RepeatedRound.Published.complete_bytes_goal", [])],
      [("QuodSchemes.RepeatedRound.Published.sound_goal", [("count", 3), ("top", 255)]),
        ("QuodSchemes.RepeatedRound.Published.complete_goal", [("count", 3), ("top", 255)])]] := by
  kernel_rfl

/-- For each goal of a scheme that no theorem publishes, the theorems that are near to it, with what
keeps each from that. -/
def nearTo (made : Placed) (theorems : List Publishing := published) :
    List (List (String × Kept)) :=
  ((made.goals theorems).filter (·.2.isNone)).map fun (goal, _) => made.near goal theorems

/-- Eight rounds with challenges of three bits have no soundness: a premise of the theorem does not
hold there, and it is said as the theorem has it, with the naturals that it is taken at. The
completeness has no such premise. -/
example : ((made 8 7).proved, theoremsOf (made 8 7), nearTo (made 8 7)) =
    (false, [("QuodSchemes.RepeatedRound.Published.complete_goal", [("count", 8), ("top", 7)])],
      [[("QuodSchemes.RepeatedRound.Published.sound_goal",
        .premise "17 * count < 16 * (top + 1)" [("count", 8), ("top", 7)])]]) := by kernel_rfl

/-- **A premise is said of a theorem about this instance alone.** With another purpose the instance
is another one at the same naturals, so no theorem is near to either goal. -/
example : (placed (changed% "purpose = \"\\x02\"" "purpose = \"\\x03\"") [8, 7]).reduceOption.map
    (fun made => (made.proved, theoremsOf made, nearTo made)) = [(false, [], [[], []])] := by
  kernel_rfl

/-- With no rounds the verifier draws no coin. The instance that the text gives has the capacity
for none, and no theorem is about it. -/
theorem placed_none : (placed text% [0, 255]).reduceOption.map (fun made =>
      (made.whole.deployment.capacity, made.proved, theoremsOf made, nearTo made)) =
    [(0, false, [], [[], []])] := by kernel_rfl

/-- A theorem about one round and as many more as there are. -/
theorem counted (more : Nat) {top : Nat} (fits : reduces 1 (top + 1) = true)
    (few : 17 * (more + 1) < 16 * (top + 1)) (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue (deployed (more + 1) top) prover
      (scheme (more + 1) top).relation QuodSchemes.RepeatedRound.goal :=
  QuodSchemes.RepeatedRound.Published.sound_goal (more + 1) fits few prover

/-- **A theorem that counts the rounds from another start is taken at the natural that gives the
rounds of the scheme**, and its premises are decided there: seven rounds with challenges of three
bits are as many as the premise lets be, and of eight the premise is said at seven more than one. Of
no rounds it says nothing. -/
example : ([made 3 255, made 7 7, made 8 7] ++ (placed text% [0, 255]).reduceOption).map
      (fun made => (theoremsOf made [published_goal% counted],
        made.near QuodSchemes.RepeatedRound.goal [published_goal% counted])) =
    [([("QuodSchemesTests.RepeatedRound.Path.counted", [("more", 2), ("top", 255)])],
        [("QuodSchemesTests.RepeatedRound.Path.counted", .others [])]),
      ([("QuodSchemesTests.RepeatedRound.Path.counted", [("more", 6), ("top", 7)])],
        [("QuodSchemesTests.RepeatedRound.Path.counted", .others [])]),
      ([], [("QuodSchemesTests.RepeatedRound.Path.counted",
        .premise "17 * (more + 1) < 16 * (top + 1)" [("more", 7), ("top", 7)])]),
      ([], [])] := by kernel_rfl

/-- The theorem on the soundness over the two naturals in another order. -/
theorem exchanged {top : Nat} (count : Nat) (fits : reduces 1 (top + 1) = true)
    (few : 17 * count < 16 * (top + 1)) (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue (deployed count top) prover (scheme count top).relation
      QuodSchemes.RepeatedRound.goal :=
  QuodSchemes.RepeatedRound.Published.sound_goal count fits few prover

/-- The theorem on the soundness with challenges of a whole byte, over the rounds alone. -/
theorem inBytes (count : Nat) (few : 17 * count < 16 * 256) (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue (deployed count 255) prover (scheme count 255).relation
      QuodSchemes.RepeatedRound.goal :=
  QuodSchemes.RepeatedRound.Published.sound_goal count (by decide) few prover

/-- **A theorem is taken at the static naturals in their order, and at as many.** One that has them
in another order is found where they are equal, and is then about this instance. One over another
number of them is not found. -/
example : [made 3 255, made 7 7].map
      (theoremsOf · [published_goal% exchanged, published_goal% inBytes]) =
    [[], [("QuodSchemesTests.RepeatedRound.Path.exchanged", [("top", 7), ("count", 7)])]] := by
  kernel_rfl

/-- The relation and the goal of a theorem are the same code at all naturals, so they are compared
at the static ones, also where the theorem is taken at others. -/
example : published.map (·.about [3, 255]) = published.map (·.about [8, 7]) := by kernel_rfl

/-- The theorem on the completeness, with a premise over the prover. -/
theorem ofProver (count top : Nat) (prover : Resolved) (same : prover = proverCode)
    (fits : reduces 1 (top + 1) = true) :
    GoalPublished QuodLibrary.catalogue (deployed count top) prover (scheme count top).relation
      QuodSchemes.RepeatedRound.complete :=
  same ▸ QuodSchemes.RepeatedRound.Published.complete_goal count fits

/-- **A premise over the prover is decided of the prover of the scheme**: with another program there
it does not hold. -/
example : [made 3 255, { made 3 255 with prover := (scheme 3 255).relation }].map (fun made =>
      (theoremsOf made [published_goal% ofProver],
        made.near QuodSchemes.RepeatedRound.complete [published_goal% ofProver])) =
    [([("QuodSchemesTests.RepeatedRound.Path.ofProver", [("count", 3), ("top", 255)])],
        [("QuodSchemesTests.RepeatedRound.Path.ofProver", .others [])]),
      ([], [("QuodSchemesTests.RepeatedRound.Path.ofProver",
        .premise "prover = proverCode" [("count", 3), ("top", 255)])])] := by kernel_rfl

/-- The theorem on the soundness of the released instance, under the premise that a number is a
prime, in the form in which a field takes it. -/
theorem ofPrime (size : Nat) [Fact (Nat.Prime size)] :
    GoalPublished QuodLibrary.catalogue released.whole released.prover released.scheme.relation
      QuodSchemes.RepeatedRound.goal := QuodSchemes.RepeatedRound.Published.sound_bytes_goal

/-- **That a number is a prime is decided at the size of a field too**: of the prime of 255 bits
that the library has, and of the number two above it, which is none. -/
example : [7, 9, QuodLibrary.Arithmetic.Primes.p25519, QuodLibrary.Arithmetic.Primes.p25519 + 2].map
      (fun size => match (published_goal% ofPrime).proves [size] proverCode with
        | .ok _ => none
        | .error (premise, _) => some premise) =
    [none, some "Fact (Nat.Prime size)", none, some "Fact (Nat.Prime size)"] := by kernel_rfl

/-! ## Schemes that are not proved -/

example : compared released text% [2, 255] = [some (true, true, true)] := by kernel_rfl

/-- A smaller bound. -/
example : compared released (changed% "(17 / 16 * (1 / (top + 1)))" "(1 / (top + 1))") [2, 255] =
    [some (true, true, false)] := by kernel_rfl

/-- A unit that the text uses and nothing in it mentions: the scheme, the instance and the prover
are the released ones. -/
example : compared released (changed% "module repeated_round\n"
    "module repeated_round\nuse arithmetic 1\n") [2, 255] = [some (true, true, true)] := by
  kernel_rfl

/-- Another relation: of every claim there is a witness. -/
example : compared released (changed% "of Repeated: claim" "of Repeated: true") [2, 255] =
    [some (true, true, false)] := by kernel_rfl

/-- A text that states one of the two goals is proved by this one, and one that states none is
not. -/
example : compared released (changed% "    goal completeness <= 0\n" "") [2, 255] =
    [some (true, true, true)] := by kernel_rfl

example : compared released (changed%
      "    goal soundness <= (line::queries + count) * (17 / 16 * (1 / (top + 1)))\n" "") [2, 255] =
    [some (true, true, true)] := by kernel_rfl

example : compared released (changed%
      "    goal soundness <= (line::queries + count) * (17 / 16 * (1 / (top + 1)))
    goal completeness <= 0\n" "") [2, 255] = [some (true, true, false)] := by kernel_rfl

/-- Of the schemes of a text at the released naturals, the theorems that are near to what is not
proved. -/
def nearly (text : List Nat) (theorems : List Publishing := published) :
    List (List (String × Kept)) :=
  (placed text [2, 255]).reduceOption.flatMap (nearTo · theorems)

/-- What is another in the theorem that is near to a goal is said: the bound, or the relation. The
theorems at every size are as near as those about the one instance. -/
example : nearly (changed% "(17 / 16 * (1 / (top + 1)))" "(1 / (top + 1))") =
    [[("QuodSchemes.RepeatedRound.Published.sound_bytes_goal", .others ["bound"]),
      ("QuodSchemes.RepeatedRound.Published.sound_goal", .others ["bound"])]] := by kernel_rfl

example : nearly (changed% "of Repeated: claim" "of Repeated: true") =
    [[("QuodSchemes.RepeatedRound.Published.sound_bytes_goal", .others ["relation"]),
        ("QuodSchemes.RepeatedRound.Published.sound_goal", .others ["relation"])],
      [("QuodSchemes.RepeatedRound.Published.complete_bytes_goal", .others ["relation"]),
        ("QuodSchemes.RepeatedRound.Published.complete_goal", .others ["relation"])]] := by
  kernel_rfl

/-- The theorems at every size, as they would stand where their instance rested on a premise. -/
def onPremise : List Publishing :=
  [published_goal% QuodSchemes.RepeatedRound.Published.sound_goal,
    published_goal% QuodSchemes.RepeatedRound.Published.complete_goal].map
      fun stated => { stated with whole := fun _ => none }

/-- Such a theorem is near where the relation is the same, as with another bound. With another
relation it is not, and no premise of it is decided. -/
example : (nearly (changed% "(17 / 16 * (1 / (top + 1)))" "(1 / (top + 1))") onPremise,
      nearly (changed% "of Repeated: claim" "of Repeated: true") onPremise) =
    ([[("QuodSchemes.RepeatedRound.Published.sound_goal", .others ["bound"])]], [[], []]) := by
  kernel_rfl

/-! ## The goals that are looked up are those of the published theorems -/

/-- What the theorems of a list prove that are over as many naturals as these, at these, each with
the digests that a published theorem names: that of the instance, and for completeness that of the
prover. -/
meta def provedAt (goals : List Publishing) (naturals : List Nat) : List Published :=
  (goals.filter (·.over = naturals.length)).filterMap fun stated =>
    (stated.proves naturals proverCode).toOption.map fun proved =>
      let prover := proved.prover.digestNumber.val
      ⟨proved.name, proved.whole.digest.val,
        if proved.goal.property = Property.soundness then none else some prover⟩

/-- The static naturals that the name of a published theorem ends with, as `sound_2_3` does. The
goal of such a theorem stands at every size. That of one with none is about its instance. -/
meta def naturalsAtEnd (name : String) : List Nat := (name.splitOn "_").filterMap (·.toNat?)

/-- The published theorems whose goal a list does not have at the naturals of their names, and the
goals about one instance that no theorem says. These are looked up whatever the names are. -/
meta def unmatched (goals : List Publishing) (theorems : List Published) : List String :=
  let same := fun one other : Published => one.whole == other.whole && one.prover == other.prover
  let sizes := ([] :: theorems.map (naturalsAtEnd ·.name)).eraseDups
  let proved := sizes.map fun naturals => (naturals, provedAt goals naturals)
  let missing := theorems.filter fun stated =>
    !((proved.lookup (naturalsAtEnd stated.name)).getD []).any (same stated)
  let unsaid := ((proved.lookup []).getD []).filter fun goal => !theorems.any (same goal)
  (missing ++ unsaid).map (·.name)

-- With a goal less the theorem is named that has none, where the goal is about one instance and
-- where it is at every size. With a theorem less the goal is named. Where every theorem that is
-- left has naturals in its name, each goal about one instance is.
/--
info: []
[QuodSchemes.RepeatedRound.Published.sound_bytes]
[QuodSchemes.SumCheck.Released.Table.sound_2_3]
[QuodSchemes.RepeatedRound.Published.sound_bytes_goal]
true
-/
#guard_msgs in
#eval show IO Unit from do
  let theorems := published_theorems% QuodSchemes at QuodLibrary.catalogue
  IO.println (unmatched published theorems)
  for goal in ["QuodSchemes.RepeatedRound.Published.sound_bytes_goal",
      "QuodSchemes.SumCheck.Published.Table.sound_goal"] do
    IO.println (unmatched (published.filter (·.name != goal)) theorems)
  IO.println (unmatched published
    (theorems.filter (·.name != "QuodSchemes.RepeatedRound.Published.sound_bytes")))
  IO.println (unmatched published (theorems.filter fun stated => naturalsAtEnd stated.name != []) ==
    (published.filter (·.over = 0)).map (·.name))

-- The theorems that state a goal and have no entry in the list, each with why.
/--
info: QuodSchemes.EqualRatioLine.Published.complete_goal: no program decides its premise
QuodSchemes.EqualRatioLine.Decided width
QuodSchemes.EqualRatioLine.Published.sound_goal: no program decides its premise
QuodSchemes.EqualRatioLine.Decided width
-/
#guard_msgs (whitespace := lax) in
run_meta do
  let mut said := []
  for (name, entry) in ← publishedGoals `QuodSchemes do
    if let .error why := entry then said := said ++ [m!"{name}: {why}"]
  Lean.logInfo (Lean.MessageData.joinSep said "\n")

/-- A proposition that a choice decides, and no program. -/
def Chosen : Prop := ∀ value : Nat → Nat, value 0 = 0

noncomputable instance : Decidable Chosen := Classical.propDecidable Chosen

-- What a theorem is over is a natural, the prover or a premise that a program decides, and neither
-- its relation nor its goal is over the prover.
/--
info: no program decides its premise QuodSchemesTests.RepeatedRound.Path.Chosen
it is over given : Bool
its relation or its goal is over given : Quod.Datum.Resolved
taken
-/
#guard_msgs in
open Lean Meta in
run_meta do
  let said := (← getConstInfo ``QuodSchemes.RepeatedRound.Published.sound_bytes_goal).type
  let over (kind : Lean.Name) (place : Option Nat := none) : MetaM String :=
    withLocalDeclD `given (mkConst kind) fun given => do
      let about := said.getAppArgs
      let statement := mkAppN said.getAppFn (place.elim about (about.set! · given))
      match ← entryOf `stated (← mkForallFVars #[given] statement) with
      | .ok _ => return "taken"
      | .error why => why.toString
  logInfo ("\n".intercalate
    [← over ``Chosen, ← over ``Bool, ← over ``Resolved (some 3), ← over ``Resolved (some 2)])

-- The list takes the three axioms and no other. With one of them fewer it is empty.
#guard taken = [``propext, ``Classical.choice, ``Quot.sound]

/--
info: 0 theorems are left, and QuodSchemes.EqualLogarithm.Published.complete_goal rests on the axiom
Classical.choice
-/
#guard_msgs (whitespace := lax) in
run_meta do
  let found ← publishedGoals `QuodSchemes (axioms := [``propext, ``Quot.sound])
  let some (_, .error why) := found.head? | throwError "the first has an entry"
  Lean.logInfo m!"{(found.filter (·.2.toOption.isSome)).length} theorems are left, and {why}"

/-- A proposition that is false. -/
def Never : Prop := ∀ value : Nat, value = 0

/-- A theorem about the released instance, under a premise that is false. -/
theorem under (never : Never) (prover : Resolved) :
    GoalPublished QuodLibrary.catalogue released.whole prover released.scheme.relation
      QuodSchemes.RepeatedRound.goal := absurd (never 1) (by decide)

-- **What an axiom beside the three gives is no entry.** A theorem that says the goal by such an
-- axiom has none. Nor has one that rests on the three, where the axiom is in what decides its
-- premise: the premise is false, and is decided to hold. With no such decision no program decides
-- it.
/--
info: follows rests on the axiom assumed
no program decides its premise Never
decided rests on the axiom held
-/
#guard_msgs in
open Lean Meta in
run_meta withoutModifyingEnv do
  let why (name : Lean.Name) : MetaM MessageData := do
    let .error why ← entryOf name (← getConstInfo name).type | return m!"{name} has an entry"
    addMessageContext why
  let said := (← getConstInfo ``QuodSchemes.RepeatedRound.Published.complete_bytes_goal).type
  addDecl (.axiomDecl ⟨⟨`assumed, [], said⟩, false⟩)
  addDecl (.thmDecl ⟨⟨`follows, [], said⟩, .const `assumed [], [`follows]⟩)
  let never := mkConst ``Never
  let mut found := [← why `follows, ← why ``under]
  addDecl (.axiomDecl ⟨⟨`held, [], never⟩, false⟩)
  addDecl (.defnDecl ⟨⟨`decided, [], mkApp (mkConst ``Decidable) never⟩,
    mkApp2 (mkConst ``Decidable.isTrue) never (mkConst `held), .abbrev, .safe, [`decided]⟩)
  setReducibilityStatus `decided .instanceReducible
  addInstance `decided .global 1000
  found := found ++ [← why ``under]
  logInfo (MessageData.joinSep found "\n")

/-! ## The size up to which a scheme is taken

The transcript of the repeated round has four parts for each round and two of its own, and the claim
and the witness have one each. So at 16,383 rounds they have as many together as are taken. -/

#guard [16383, 16384, 10 ^ 29].map (fun count => bounded (scheme count 255) true) =
  [true, false, false]

-- The claim and the witness count where the scheme is run on them. Those of the opened entry have
-- six parts.
#guard [true, false].map (bounded { scheme 16383 255 with
  relation := QuodSchemes.OpenedEntry.scheme.relation }) = [false, true]

/-! ## How large a bound is

It lies between two powers of two whose exponents are a tenth apart, or it is zero or above one. -/

#guard [(0, 7), (8, 7), (7, 7), (1, 2), (2 ^ 64, 2 ^ 255), (2 ^ 64 + 1, 2 ^ 255)].map magnitude =
  [.zero, .aboveOne, .power 0, .power 10, .power 1910, .power 1909]

/-- How large the bounds of the scheme's goals are at the released naturals and a number of
queries. -/
meta def magnitudesAt (queries : Nat) : List (Option Magnitude) :=
  (scheme 2 255).goals.map fun goal => magnitudeAt [2, 255] (fun _ => queries) goal.error

-- One coin is a byte, so 239 queries are enough for a bound of soundness that is above one.
#guard [0, 238, 239].map magnitudesAt =
  [[some (.power 69), some .zero], [some (.power 0), some .zero], [some .aboveOne, some .zero]]

/-- The error `1 / 2 ^ exponent`. -/
meta def halves (exponent : NatExpr) : Quod.Datum.Error :=
  .ratio (.literal 1) (.pow (.literal 2) exponent)

-- No power and no product is computed that can have more than 2^20 bits. At an exponent of 2^32
-- Lean would end with an error of its own.
#guard [2 ^ 19, 2 ^ 19 + 1, 2 ^ 32].map (magnitudeAt [·] (fun _ => 0) (halves (.parameter 0))) =
  [some (.power (10 * 2 ^ 19)), none, none]
#guard [2 ^ 19 - 1, 2 ^ 19].map (magnitudeAt [·] (fun _ => 0)
    (.mul (halves (.parameter 0)) (halves (.literal (2 ^ 19 - 1))))) =
  [some (.power (10 * (2 ^ 20 - 2))), none]

-- What has no value has no magnitude, and neither has a square root or an advantage.
#guard [.ratio (.literal 1) (.parameter 1), .ratio (.literal 1) (.parameter 2),
    .squareRoot (.ratio (.literal 1) (.literal 4)),
    .add (.count (key% "line.queries")) (.advantage 0)].all
  fun error => magnitudeAt [2, 0] (fun _ => 1) error = none

/-! ## The static naturals of a word -/

/-- What the command reads as static naturals, or why it reads none. -/
meta def naturalsIn (word : String) : String :=
  match naturalsOf (word.toList.map (·.toNat)) with
  | .error why => why
  | .ok naturals => toString naturals

#guard ["-", "3", "2,255", "2, 255"].map naturalsIn = ["[]", "[3]", "[2, 255]", "[2, 255]"]
-- A number is one of a text. Elsewhere `02` and `2_5` are numbers of Lean.
#guard naturalsIn "2,02" = "1:3: text: a number is written without a zero in front"
#guard ["2_5", "2,,3", "2,", "", "x", "2 3"].all fun word =>
  naturalsIn word = "these are no numbers with a comma between two"

/-! ## A value beside the text -/

/-- The canonical bytes of a value beside the text at a type, or why it has none. -/
meta def handed (type : Ty) (value : Handed) : Except String (List UInt8) := do
  let environment ← (read text%).mapError (·.shown)
  let I := QuodSchemes.RepeatedRound.assembly.library.interpretation
  (valueOf I 0 environment type value).map (·.2.data.toList)

/-- The canonical bytes of an expression, or why it has none. -/
meta def written (type : Ty) (text : String) : Except String (List UInt8) :=
  handed type (.written (text.toList.map (·.toNat)))

-- What an expression has at its type, it has from its canonical bytes as well.
#guard (written .nat "3").toOption = some [3]
#guard (written .bytes "\"\\x02ab\"").toOption = some [3, 2, 97, 98]
#guard (written (.tuple [.nat, .bool]) "(3, true)").toOption = some [3, 1]
#guard (written (.tuple [.nat, .bool]) "\"\\x03\\x01\"").toOption = some [3, 1]
#guard (written (.sequence .nat (.literal 2)) "[1, 2]").toOption = some [1, 2]

-- A number below a bound has its canonical bytes alone, and so has a pair that holds one.
#guard (written (.bounded (.literal 256)) "7").toOption = none
#guard (written (.bounded (.literal 256)) "\"\\x07\"").toOption = some [7]
#guard (written (.bounded (.literal 256)) "\"\\xc8\\x01\"").toOption = some [200, 1]
#guard (written (.tuple [.bounded (.literal 256), .bool]) "\"\\xc8\\x01\\x01\"").toOption =
  some [200, 1, 1]

/-! ## A long natural

A natural in a claim or a witness has 16,384 digits to the base 128 at the most. A longer one is
refused before it is read or written. -/

/-- The digits of a natural of so many: each but the last with its high bit set. -/
meta def digits (count : Nat) : List UInt8 := List.replicate (count - 1) 255 ++ [1]

/-- Whether a value has canonical bytes. That a natural in it is too long is said, and any other
reason is an error. -/
meta def isTaken : Except String (List UInt8) → Except String Bool
  | .ok _ => .ok true
  | .error why => if why = "a natural in it has more than 16384 digits to the base 128, and " ++
      "this command takes none so long" then .ok false else .error why

-- What an expression gives, at the most digits and at one more.
#guard [2 ^ 114687, 2 ^ 114688].map (fun value =>
    (isTaken (written .nat (toString (value : Nat)))).toOption) = [some true, some false]
-- The bytes of a file, also 512 KiB, which Lean cannot write in the memory of most computers.
#guard [16384, 16385, 2 ^ 19].map (fun count =>
    (isTaken (handed .nat (.held ⟨(digits count).toArray⟩))).toOption) =
  [some true, some false, some false]

/-- One value for each byte is what a primitive type has here. -/
meta def formats : Formats (fun _ => UInt8) where
  write _ _ value := [value]
  read _ _ | [] => none | byte :: rest => some (byte, rest)

/-- The strings of at most so many of a few bytes. -/
meta def strings : Nat → List (List UInt8)
  | 0 => [[]]
  | length + 1 => [] :: [0, 1, 2, 127, 128, 255].flatMap fun byte =>
    (strings length).map (byte :: ·)

-- **What goes past a value goes as `readValue` does**, which no theorem says. Wherever one of these
-- strings begins with a value of a type, it stops exactly where a natural of the value has more
-- digits, and else gives the bytes after the value.
#guard [GroundTy.nat, .bounded 300, .bytes, .bool, .primitive key% "one",
    .sequence 2 fun position => if position.val = 0 then .bytes else .nat,
    .tuple [.bool, .nat, .nat], .variant [.bool, .nat]].all fun type =>
  (strings 5).all fun bytes => [1, 2, 4].all fun digits =>
    match readValue formats 0 type bytes with
    | some (value, rest) => past digits formats 0 type bytes ==
        if allShort digits (encode _ type value) then some rest else none
    | none => true

-- The length of a string and the position of a case are such naturals, also those of no value.
#guard [GroundTy.bounded 2, .bytes, .variant [.bool], .tuple [.bool, .nat]].map (fun type =>
    [2, 3].map fun digits => (past digits formats 0 type [1, 200, 200, 1]).isSome) =
  [[true, true], [true, true], [true, true], [false, true]]
#guard [GroundTy.bounded 2, .bytes, .variant [.bool]].map (fun type =>
    [2, 3].map fun digits => (past digits formats 0 type [200, 200, 1]).isSome) =
  [[false, true], [false, true], [false, true]]

/-! ## The two verdicts on a proof -/

#guard (oneVerdict true (some true)).toOption = some true
#guard (oneVerdict false (some false)).toOption = some false

/--
info: the verdicts on the proof differ: `erat verify` gives accepted, and the instance in Lean gives
rejected
the verdicts on the proof differ: `erat verify` gives accepted, and the instance in Lean gives none
the verdicts on the proof differ: `erat verify` gives rejected, and the instance in Lean gives
accepted
the verdicts on the proof differ: `erat verify` gives rejected, and the instance in Lean gives none
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  for (native, inLean) in [(true, some false), (true, none), (false, some true), (false, none)] do
    match oneVerdict native inLean with
    | .error why => IO.println why
    | .ok _ => throw (.userError "one verdict")

/-! ## What is refused -/

meta instance : Coe String Handed := ⟨fun text => .written (text.toList.map (·.toNat))⟩

/-- What the command says of a text, where it is to run `Rounds` at two naturals. -/
meta def answer (claim witness : Handed) (naturals : List Nat := [2, 255])
    (name : String := "Rounds") (text : List Nat := text%) : String :=
  match prepare text name naturals claim witness with
  | .error why => why
  | .ok made => s!"runs at {made.claim.data} and {made.witness.data}"

/-- The bytes of a file. -/
meta def file (bytes : Array UInt8) : Handed := .held ⟨bytes⟩

/-- The witness 200, below 256, by its canonical bytes. -/
meta def known : String := "\"\\xc8\\x01\""

/--
info: runs at #[1] and #[200, 1]
runs at #[1] and #[200, 1]
runs at #[1] and #[200, 1]
the text has no scheme Round; its schemes are Rounds
Rounds has the static naturals count, top
Rounds has no instance: its line does not give every coin that its verifier draws at these static
naturals
the claim, the witness and the transcript of Rounds have more than 65536 parts at these static
naturals, and this command runs none so large
the claim: 1:1: type: this has another type than what is to be given here; nor is it an expression
of the type `bytes`
the witness: 1:1: type: this has another type than what is to be given here; nor is it an expression
of the type `bytes`
the witness: these bytes are the canonical bytes of no value of the type
the witness: these bytes are the canonical bytes of no value of the type
the witness: these bytes are the canonical bytes of no value of the type
the relation Valid does not hold of the claim and the witness
the relation Valid does not hold of the claim and the witness
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  IO.println (answer "true" known)
  -- An expression that calls a definition of the text, and the bytes of files.
  IO.println (answer "holds(not false)" known)
  IO.println (answer (file #[1]) (file #[200, 1]))
  -- A scheme that is not there, a natural too few, a challenge that a byte does not give, and more
  -- rounds than the command runs.
  IO.println (answer "true" known (name := "Round"))
  IO.println (answer "true" known [2])
  IO.println (answer "true" known [2, 300])
  IO.println (answer "true" known [20000, 255])
  -- A claim and a witness of another type, bytes with one too many, and the bytes of 256.
  IO.println (answer "3" known)
  IO.println (answer "true" "200")
  IO.println (answer "true" "\"\\xc8\\x01\\x00\"")
  IO.println (answer "true" (file #[200, 1, 0]))
  IO.println (answer "true" "\"\\x80\\x02\"")
  -- A claim that the relation does not hold of.
  IO.println (answer "false" known)
  IO.println (answer (file #[0]) known)

/--
info: Rounds is not over a line, and this command runs no other deployment
the library does not close the deployment of Rounds, with 1 as the most coins of a block
the text:36:16: name: no relation has this name here
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  -- A text over a channel, one that names no function for the hash, and one that is refused.
  IO.println (answer "true" known (text := changed% "line(purpose = \"\\x02\", format = 0):
        line = transport 1 (slot = 1, hash = \"sha2-256.mgf1\")
    goal soundness <= (line::queries + count) * (17 / 16 * (1 / (top + 1)))" "channel(format = 0)"))
  IO.println (answer "true" known (text := changed% ", hash = \"sha2-256.mgf1\"" ""))
  IO.println (answer "true" known (text := changed% "relation = Valid" "relation = Value"))

/--
info: Rounds has no instance: the library has no function under the name sha2-257.mgf1 that answers
for the use line
Rounds has no instance: its deployment does not have field as the text has it, and each unit that
its protocol, its relation or what they call mentions needs a line there, as does each kind of
messages
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  -- A function that the library does not have, and a unit without a line in the deployment, which a
  -- definition mentions that the round calls.
  IO.println (answer "true" known (text := changed% "sha2-256" "sha2-257"))
  IO.println (answer "true" known (text := changed%
    "// Values are compared by their bytes.
def passes<top: nat>(claim: bool, said: index<top + 1>, drawn: index<top + 1>) -> bool:\n"
    "use arithmetic 1
def passes<top: nat>(claim: bool, said: index<top + 1>, drawn: index<top + 1>) -> bool:
    unread = format::read<0, field>(\"\")\n"))

/-- The released scheme has an instance, so no reason with a sentence of its own holds of it, and
the sentence for every other condition is left: its coins are asked of the deployment that the
catalogue makes of its choices. -/
example : whyNone released.scheme QuodSchemes.RepeatedRound.Rounds.choices 1 =
    "it is not admitted over its deployment" := by kernel_rfl

/-! ## What is said of the goals -/

/-- What the command says of the goals at some static naturals, and what the scheme is by that. -/
meta def goalsSaid (naturals : List Nat) : IO Unit := do
  let .ok (_, _, placed) := placeIn text% "Rounds" naturals
    | throw (.userError "the text has no instance at these naturals")
  let (lines, result) := Support.RunPath.goalLines placed
  for line in lines do IO.println line
  match result with
  | .proved said => IO.println s!"proved: {said}"
  | .incomplete why => IO.println s!"incomplete: {why}"
  | .refused _ | .failed _ => throw (.userError "the goals say no such result")

/--
info: soundness: QuodSchemes.RepeatedRound.Published.sound_goal at count = 3, top = 255
  bound: above 1 at `line::queries` = 2^64, above 1 at 2^80
completeness: QuodSchemes.RepeatedRound.Published.complete_goal at count = 3, top = 255
  bound: 0
proved: The theorems are about the instance, and none is about one claim.
The bound of soundness is of the chance that a player has a proof accepted of a claim that no
witness is related to.
The bound of completeness is of the chance that the proof which the prover gives of a claim and its
witness is not accepted.
In the theorems the hash of the line and that of each commitment are random functions, each for
itself: that the function which runs serves as all of them is an assumption. A player is bounded by
its queries, and nothing is said of time. The digest stands for the instance as far as SHA-256 has
no collision.
-/
#guard_msgs in
#eval goalsSaid [3, 255]

-- Of a goal that has no theorem no bound is said, and not what a bound of its property is of.
/--
info: soundness: no theorem of the library publishes this goal;
QuodSchemes.RepeatedRound.Published.sound_goal asks that 17 * count < 16 * (top + 1), which does not
hold at count = 8, top = 7
completeness: QuodSchemes.RepeatedRound.Published.complete_goal at count = 8, top = 7
  bound: 0
incomplete: no theorem of the library publishes soundness of this instance as the text states it

The theorems are about the instance, and none is about one claim.
The bound of completeness is of the chance that the proof which the prover gives of a claim and its
witness is not accepted.
In the theorems the hash of the line and that of each commitment are random functions, each for
itself: that the function which runs serves as all of them is an assumption. A player is bounded by
its queries, and nothing is said of time. The digest stands for the instance as far as SHA-256 has
no collision.
-/
#guard_msgs (whitespace := lax) in
#eval goalsSaid [8, 7]

-- The theorems are waited for. No run of a command reaches this end, since Lean is done with them
-- in less than a second.
/--
info: Lean does not find the theorems of the goals, and compute their bounds, within 0 seconds
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok (_, _, placed) := placeIn text% "Rounds" [2, 255] | throw (.userError "no instance")
  match ← (Support.RunPath.sayGoals placed 0).run with
  | .error (.failed why) => IO.println why
  | _ => throw (.userError "the theorems are not waited for")

end QuodSchemesTests.RepeatedRound.Path
