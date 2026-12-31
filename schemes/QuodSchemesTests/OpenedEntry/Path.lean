module

import DemonstrandumTests.Support.KernelRfl
import QuodSchemesTests.Support.Bound
import QuodSchemesTests.Support.Path
import QuodTests.Support.SourceText
meta import DemonstrandumTests.Support.Published
meta import QuodSchemes.EqualLogarithm.Published
meta import QuodSchemes.OpenedEntry.Published
meta import QuodSchemesTests.Support.Bound
meta import QuodSchemesTests.Support.Path
meta import QuodSchemesTests.Support.RunPath

/-!
# The opened entry from its text to its theorems

What `just path` decides without the native tool, at the text of the opened entry, whose deployment
has a tree of hashes as the commitment to its message. The text gives the instance and the prover of
the published theorems, and each of its goals has a theorem. With a smaller bound or another
relation its instance is the same, and it is not proved. With another commitment to the message, a
flat hash or a tree with shorter digests, it has another instance, of which nothing is published.

A text has no instance where its deployment has no commitment to the message, or names no function
for the hash of the tree. A commitment to a message that the protocol does not send is no text of a
scheme.

What the command refuses of a text, a claim and a witness is refused here, with the sentence that it
says. The words of static naturals and the sizes that it refuses are at a scheme that has some
(`SumCheck.Path`). The list that a goal is looked up in is compared with the published theorems of
all schemes, and a theorem has no entry where it rests on an axiom beside the given ones, or where
what decides a premise of it does. How large a bound is said to be is evaluated at its edges.

The lines of the command on the goals and what stands after them are compared as they are printed,
where both goals have a theorem, where one has, and where none has and two things are another in
the theorem that is near. The bound of each of the two goals is another one, and that of soundness
reads two classes of queries.
-/

namespace QuodSchemesTests.OpenedEntry.Path

open Demonstrandum Quod.Datum QuodSchemesTests.Support.Bound QuodSchemesTests.Support.Path
open QuodSchemes.OpenedEntry (scheme deployed proverCode)
open DemonstrandumTests.Support (Published)

/-- The text of the scheme. -/
local macro "text%" : term =>
  `(file_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod")

/-- The text with one passage changed. -/
local macro "changed% " old:str new:str : term =>
  `(changed_characters% "../../QuodSchemes/OpenedEntry/opened_entry.quod" $old $new)

/-- The text with other goals than its two, whose bounds read the names in front of them. -/
local macro "withGoals% " new:str : term => `(changed%
"    lines = line::queries + 4
    // One in the size of the natural, times the bias of a block of three slots.
    guess = (2 ^ 128 + 1) ^ 3 / 2 ^ 384 * (1 / 2 ^ 128)
    // The hashes of the tree that the player asks, and twice the three of an opening.
    hashes = entries::queries + 6
    // The roots that the lines asked can hold, one at each of two messages, and two more.
    roots = line::queries * 2 + 2
    collision = 1 / 2 ^ 256
    goal soundness <= lines * guess + hashes * (3 * hashes + roots) * collision
    goal completeness <= 0
"
  $new)

/-- The scheme, the instance and the prover that the published theorems are about. -/
def released : Placed := ⟨scheme, deployed, proverCode⟩

/-- **The text gives the released scheme, instance and prover.** -/
theorem placed_text : placed text% [] = [some released] := by kernel_rfl

theorem released_proved : released.proved = true := by kernel_rfl

/-- So **each goal that the text states is published of the instance that the text gives**. -/
example (goal : Goal Resolved) (stated : goal ∈ released.scheme.goals) :
    GoalPublished QuodLibrary.catalogue released.whole released.prover released.scheme.relation
      goal :=
  (published_of_proved released_proved).2 goal stated

/-! ## The bound of its soundness

It reads the queries of the line and those of the tree's hash. -/

example : released.scheme.goals.map (classes ·.error) =
    [[key% "line.queries", key% "entries.queries"], []] := by kernel_rfl

/-- How large it is, and the bound of completeness, where a player asks at most 2^64, and where it
asks at most 2^80, queries of both. -/
example : [64, 80].map (fun bits => released.scheme.goals.map (boundOf released.whole · bits)) =
    [[some (.power 639), some .zero], [some (.power 479), some .zero]] := by kernel_rfl

/-- How large it is at 2^80 queries of both, at as many of the line and none of the tree's hash, and
at as many of this one and none of the line. -/
example : [(2 ^ 80, 2 ^ 80), (2 ^ 80, 0), (0, 2 ^ 80)].map (fun (line, entries) =>
      released.scheme.goals.head?.bind fun goal => magnitudeAt []
        (fun key => if key = key% "line.queries" then line else entries) goal.error) =
    [some (.power 479), some (.power 479), some (.power 944)] := by kernel_rfl

/-! ## Schemes that are not proved -/

example : compared released text% [] = [some (true, true, true)] := by kernel_rfl

/-- A bound with one guess fewer, and one that forgets the queries of the tree's hash in its
loss. -/
example : compared released (changed% "line::queries + 4" "line::queries + 3") [] =
    [some (true, true, false)] := by kernel_rfl

example : compared released (changed% "(3 * hashes + roots)" "roots") [] =
    [some (true, true, false)] := by kernel_rfl

/-- A relation that asks nothing of the entries. -/
example : compared released (changed% "if claim then zeros else false" "claim") [] =
    [some (true, true, false)] := by kernel_rfl

/-- Another commitment to the message: a tree with digests of 16 bytes, and the flat hash. -/
example : compared released (changed% "digest = 32" "digest = 16") [] =
    [some (false, false, false)] := by kernel_rfl

example : compared released (changed% "entries = tree 1" "entries = flat 1") [] =
    [some (false, false, false)] := by kernel_rfl

/-- Another purpose. -/
example : compared released (changed% "x03" "x04") [] = [some (false, false, false)] := by
  kernel_rfl

/-- A slot of one byte more. -/
example : compared released (changed% "slot = 32" "slot = 33") [] =
    [some (false, false, false)] := by kernel_rfl

/-- The two sides of an equality exchanged in the check of the opening. They say the same, and the
instance is another one. -/
example : compared released (changed% "answer == 0" "0 == answer") [] =
    [some (false, false, false)] := by kernel_rfl

/-- A unit that the text uses and nothing in it mentions, and that the deployment does not have: the
scheme, the instance and the prover are the released ones. -/
example : compared released (changed% "module opened_entry\n"
    "module opened_entry\nuse arithmetic 1\n") [] = [some (true, true, true)] := by kernel_rfl

/-- A text that states one of the two goals is proved by this one, and one that states none is
not. -/
example : compared released (changed% "    goal completeness <= 0\n" "") [] =
    [some (true, true, true)] := by kernel_rfl

example : compared released (withGoals% "    goal completeness <= 0\n") [] =
    [some (true, true, true)] := by kernel_rfl

example : compared released (withGoals% "") [] = [some (true, true, false)] := by kernel_rfl

/-- The entries of the vector sent one by one: another prover, of the same instance and the same two
goals. -/
example : compared released (changed% "send values to V"
    "send [values[0], values[1], values[2], values[3]] to V") [] =
    [some (true, false, false)] := by kernel_rfl

/-! ## The theorems that are near to a goal -/

/-- For each goal of the schemes of a text the theorem that publishes it, or else the theorems that
are near to it, each with what is another in it. -/
def nearly (text : List Nat) : List (Except (List (String × List String)) String) :=
  (placed text []).reduceOption.flatMap fun made => made.goals.map fun (goal, found) =>
    match found with
    | some entry => .ok entry.name
    | none => .error (made.near goal)

/-- What is another in the theorem that is near to a goal is said: the bound, or the relation. -/
example : nearly (changed% "line::queries + 4" "line::queries + 3") =
    [.error [("QuodSchemes.OpenedEntry.Published.sound_opening_goal", ["bound"])],
      .ok "QuodSchemes.OpenedEntry.Published.complete_opening_goal"] := by kernel_rfl

example : nearly (changed% "if claim then zeros else false" "claim") =
    [.error [("QuodSchemes.OpenedEntry.Published.sound_opening_goal", ["relation"])],
      .error [("QuodSchemes.OpenedEntry.Published.complete_opening_goal", ["relation"])]] := by
  kernel_rfl

/-- **Soundness holds whatever the prover is**, so the theorem publishes it with another prover too.
Completeness is a theorem about the prover of the text, and this is what is said of it. -/
example : nearly (changed% "send values to V"
      "send [values[0], values[1], values[2], values[3]] to V") =
    [.ok "QuodSchemes.OpenedEntry.Published.sound_opening_goal",
      .error [("QuodSchemes.OpenedEntry.Published.complete_opening_goal", ["prover"])]] := by
  kernel_rfl

/-- With another purpose the instance is another one, and no theorem is near to either goal. -/
example : nearly (changed% "x03" "x04") = [.error [], .error []] := by kernel_rfl

/-! ## The goals that are looked up are those of the published theorems -/

/-- What the theorems of a list prove that are over as many naturals as these, at these, each with
the digests that a published theorem names: that of the instance, and for completeness that of the
prover. -/
meta def provedAt (goals : List Publishing) (naturals : List Nat) : List Published :=
  (goals.filter (·.over = naturals.length)).filterMap fun stated =>
    (stated.proves naturals proverCode).map fun proved =>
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
[QuodSchemes.OpenedEntry.Published.sound_opening]
[QuodSchemes.SumCheck.Released.Table.sound_2_3]
[QuodSchemes.OpenedEntry.Published.sound_opening_goal]
true
-/
#guard_msgs in
#eval show IO Unit from do
  let theorems := published_theorems% QuodSchemes at QuodLibrary.catalogue
  IO.println (unmatched published theorems)
  for goal in ["QuodSchemes.OpenedEntry.Published.sound_opening_goal",
      "QuodSchemes.SumCheck.Published.Table.sound_goal"] do
    IO.println (unmatched (published.filter (·.name != goal)) theorems)
  IO.println (unmatched published
    (theorems.filter (·.name != "QuodSchemes.OpenedEntry.Published.sound_opening")))
  IO.println (unmatched published (theorems.filter fun stated => naturalsAtEnd stated.name != []) ==
    (published.filter (·.over = 0)).map (·.name))

-- Each theorem that states a goal has an entry in the list.
#guard_msgs in
run_meta do
  for (name, entry) in ← publishedGoals `QuodSchemes do
    if let .error why := entry then Lean.logInfo m!"{name}: {why}"

/-- A proposition that a choice decides, and no program. -/
def Chosen : Prop := ∀ value : Nat → Nat, value 0 = 0

noncomputable instance : Decidable Chosen := Classical.propDecidable Chosen

/-- The goal of soundness with a natural for its bound. -/
def within (bound : Nat) : Goal Resolved :=
  { released.scheme.goals[0] with error := .ratio (.literal bound) (.literal 1) }

-- What a theorem is over is a natural, the prover or a premise that a program decides, and neither
-- its relation nor its goal is over any of these.
/--
info: no program decides its premise QuodSchemesTests.OpenedEntry.Path.Chosen
it is over given : Bool
its relation or its goal is over given : Quod.Datum.Resolved
its relation or its goal is over given : ℕ
taken
-/
#guard_msgs in
open Lean Meta in
run_meta do
  let said := (← getConstInfo ``QuodSchemes.OpenedEntry.Published.sound_opening_goal).type
  let over (kind : Lean.Name) (place : Option Nat := none) (made : Expr → Expr := id) :
      MetaM String :=
    withLocalDeclD `given (mkConst kind) fun given => do
      let about := said.getAppArgs
      let statement := mkAppN said.getAppFn (place.elim about (about.set! · (made given)))
      match ← entryOf `stated (← mkForallFVars #[given] statement) with
      | .ok _ => return "taken"
      | .error why => why.toString
  logInfo ("\n".intercalate
    [← over ``Chosen, ← over ``Bool, ← over ``Resolved (some 3),
      ← over ``Nat (some 4) (.app (mkConst ``within)), ← over ``Resolved (some 2)])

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
      released.scheme.goals[0] := absurd (never 1) (by decide)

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
  let said := (← getConstInfo ``QuodSchemes.OpenedEntry.Published.complete_opening_goal).type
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

/-! ## How large a bound is

It lies between two powers of two whose exponents are a tenth apart, or it is zero or above one. -/

#guard [(0, 7), (8, 7), (7, 7), (1, 2), (2 ^ 64, 2 ^ 255), (2 ^ 64 + 1, 2 ^ 255)].map magnitude =
  [.zero, .aboveOne, .power 0, .power 10, .power 1910, .power 1909]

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

/-! ## A value beside the text -/

/-- The canonical bytes of a value beside the text at a type, or why it has none. -/
meta def handed (type : Ty) (value : Handed) : Except String (List UInt8) := do
  let environment ← (read text%).mapError (·.shown)
  let I := QuodSchemes.OpenedEntry.assembly.library.interpretation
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

-- A number below a bound has its canonical bytes alone, and so has a pair that holds one. The bytes
-- of the bound itself are those of no value.
#guard (written (.bounded (.literal 256)) "7").toOption = none
#guard (written (.bounded (.literal 256)) "\"\\x07\"").toOption = some [7]
#guard (written (.bounded (.literal 256)) "\"\\xc8\\x01\"").toOption = some [200, 1]
#guard (written (.bounded (.literal 256)) "\"\\x80\\x02\"").toOption = none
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

/-! ## What gives no instance, and what is refused -/

meta instance : Coe String Handed := ⟨fun text => .written (text.toList.map (·.toNat))⟩

/-- What the command says of a text, at the true claim and four zeros where no others are given. -/
meta def answer (text : List Nat) (claim : Handed := "true") (witness : Handed := "[0, 0, 0, 0]")
    (name : String := "Entry") (naturals : List Nat := []) : String :=
  match prepare text name naturals claim witness with
  | .error why => why
  | .ok made => s!"runs at {made.claim.data} and {made.witness.data}"

/-- The bytes of a file. -/
meta def file (bytes : Array UInt8) : Handed := .held ⟨bytes⟩

/-- The text itself. -/
meta def whole : List Nat := text%

/-- A tree with no name for its hash. -/
meta def nameless : List Nat :=
  changed% "digest = 32, hash = \"sha2-256.mgf1\"" "digest = 32"

/-- No commitment to the message, in a text whose bound does not read the queries of its hash. -/
meta def without : List Nat := changed%
  "        entries = tree 1 (digest = 32, hash = \"sha2-256.mgf1\")
    lines = line::queries + 4
    // One in the size of the natural, times the bias of a block of three slots.
    guess = (2 ^ 128 + 1) ^ 3 / 2 ^ 384 * (1 / 2 ^ 128)
    // The hashes of the tree that the player asks, and twice the three of an opening.
    hashes = entries::queries + 6"
  "    lines = line::queries + 4
    guess = (2 ^ 128 + 1) ^ 3 / 2 ^ 384 * (1 / 2 ^ 128)
    hashes = 6"

/-- A slot from which no natural below 2 ^ 128 is drawn. -/
meta def narrow : List Nat := changed% "slot = 32" "slot = 8"

/-- A function for the hash of the line that the library does not have. -/
meta def unknown : List Nat :=
  changed% "(slot = 32, hash = \"sha2-256" "(slot = 32, hash = \"sha2-257"

/-- A unit without a line in the deployment, which the check of the opening mentions. -/
meta def unplaced : List Nat := changed%
"module opened_entry

kind entries = sequence::item<4, nat>

type Position = index<4>

// The check of the opening: one question to the vector, at the sum of the two positions.
def accepts(vector: Oracle<entries>, first: Position, second: Position, target: index<2 ^ 128>,
        claim: bool) -> bool:
"
"module opened_entry
use arithmetic 1

kind entries = sequence::item<4, nat>

type Position = index<4>

// The check of the opening: one question to the vector, at the sum of the two positions.
def accepts(vector: Oracle<entries>, first: Position, second: Position, target: index<2 ^ 128>,
        claim: bool) -> bool:
    unread = format::read<0, field>(\"\")
"

/-- A relation that the text does not have. -/
meta def unrelated : List Nat := changed% "relation = Zero" "relation = Zeros"

/-- A commitment to a message that the protocol does not send. -/
meta def elsewhere : List Nat := changed% "        entries = tree 1" "        others = tree 1"

/-- A channel, in a text whose bound reads no queries of a line. -/
meta def channelled : List Nat := changed%
  "line(purpose = \"\\x03\", format = 0):
        line = transport 1 (slot = 32, hash = \"sha2-256.mgf1\")
        entries = tree 1 (digest = 32, hash = \"sha2-256.mgf1\")
    lines = line::queries + 4
    // One in the size of the natural, times the bias of a block of three slots.
    guess = (2 ^ 128 + 1) ^ 3 / 2 ^ 384 * (1 / 2 ^ 128)
    // The hashes of the tree that the player asks, and twice the three of an opening.
    hashes = entries::queries + 6
    // The roots that the lines asked can hold, one at each of two messages, and two more.
    roots = line::queries * 2 + 2"
  "channel(format = 0):
        entries = tree 1 (digest = 32, hash = \"sha2-256.mgf1\")
    lines = 4
    guess = (2 ^ 128 + 1) ^ 3 / 2 ^ 384 * (1 / 2 ^ 128)
    hashes = entries::queries + 6
    roots = 2"

/--
info: runs at #[1] and #[0, 0, 0, 0]
the library does not close the deployment of Entry, with 3 as the most coins of a block
Entry has no instance: its deployment does not have entries as the text has it, and each unit that
its protocol, its relation or what they call mentions needs a line there, as does each kind of
messages
the text:42:9: scheme: the protocol of the scheme has no oracle message of a kind of this name
Entry is not over a line, and this command runs no other deployment
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  for text in [whole, nameless, without, elsewhere, channelled] do IO.println (answer text)

/--
info: runs at #[1] and #[0, 0, 0, 0]
the text has no scheme Entries; its schemes are Entry
Entry has the static naturals none
the claim: 1:1: type: this has another type than what is to be given here; nor is it an expression
of the type `bytes`
the witness: 1:1: type: this has another type than what is to be given here; nor is it an expression
of the type `bytes`
the witness: these bytes are the canonical bytes of no value of the type
the witness: these bytes are the canonical bytes of no value of the type
the relation Zero does not hold of the claim and the witness
the relation Zero does not hold of the claim and the witness
the relation Zero does not hold of the claim and the witness
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  -- The bytes of files, a scheme that is not there, and a natural too many.
  IO.println (answer whole (file #[1]) (file #[0, 0, 0, 0]))
  IO.println (answer whole (name := "Entries"))
  IO.println (answer whole (naturals := [2]))
  -- A claim and a witness of another type, and bytes with one too many.
  IO.println (answer whole "3")
  IO.println (answer whole "true" "200")
  IO.println (answer whole "true" "\"\\x00\\x00\\x00\\x00\\x00\"")
  IO.println (answer whole "true" (file #[0, 0, 0, 0, 0]))
  -- A claim that the relation does not hold of, and a witness that it does not hold of.
  IO.println (answer whole "false")
  IO.println (answer whole (file #[0]))
  IO.println (answer whole "true" "[0, 0, 1, 0]")

/--
info: Entry has no instance: its line does not give every coin that its verifier draws at these
static naturals
Entry has no instance: the library has no function under the name sha2-257.mgf1 that answers for the
use line
Entry has no instance: its deployment does not have field as the text has it, and each unit that its
protocol, its relation or what they call mentions needs a line there, as does each kind of messages
the text:39:16: name: no relation has this name here
-/
#guard_msgs (whitespace := lax) in
#eval show IO Unit from do
  for text in [narrow, unknown, unplaced, unrelated] do IO.println (answer text)

/-- The released scheme has an instance, so no reason with a sentence of its own holds of it, and
the sentence for every other condition is left: its coins are asked of the deployment that the
catalogue makes of its choices. -/
example : whyNone released.scheme QuodSchemes.OpenedEntry.Entry.choices 3 =
    "it is not admitted over its deployment" := by kernel_rfl

/-! ## What the command says of the goals

Under each theorem stands the bound of its own goal, at every class of queries that this bound
reads. -/

/-- A bound with one guess fewer. -/
meta def smaller : List Nat := changed% "line::queries + 4" "line::queries + 3"

/-- What the command says of the goals of a text, and what the scheme is by that. -/
meta def goalsSaid (text : List Nat) : IO Unit := do
  let .ok (_, _, placed) := placeIn text "Entry" [] | throw (.userError "the text has no instance")
  let (lines, result) := Support.RunPath.goalLines placed
  for line in lines do IO.println line
  match result with
  | .proved said => IO.println s!"proved: {said}"
  | .incomplete why => IO.println s!"incomplete: {why}"
  | .refused _ | .failed _ => throw (.userError "the goals say no such result")

/--
info: soundness: QuodSchemes.OpenedEntry.Published.sound_opening_goal
  bound: at most 2^-63.9 at `line::queries` = `entries::queries` = 2^64, at most 2^-47.9 at 2^80
completeness: QuodSchemes.OpenedEntry.Published.complete_opening_goal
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
#eval goalsSaid whole

-- Of a goal that has no theorem no bound is said, and not what a bound of its property is of.
/--
info: soundness: no theorem of the library publishes this goal;
QuodSchemes.OpenedEntry.Published.sound_opening_goal is about this instance with another bound
completeness: QuodSchemes.OpenedEntry.Published.complete_opening_goal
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
#eval goalsSaid smaller

/-- A bound with one guess fewer, and a relation that asks nothing of the entries. -/
meta def looser : List Nat :=
  ((String.ofList (smaller.map Char.ofNat)).replace "if claim then zeros else false" "claim"
    ).toList.map (·.toNat)

-- Each thing that is another in the theorem that is near is said.
/--
info: soundness: no theorem of the library publishes this goal;
QuodSchemes.OpenedEntry.Published.sound_opening_goal is about this instance with another relation
and another bound
completeness: no theorem of the library publishes this goal;
QuodSchemes.OpenedEntry.Published.complete_opening_goal is about this instance with another relation
incomplete: no theorem of the library publishes soundness, completeness of this instance as the text
states it
-/
#guard_msgs (whitespace := lax) in
#eval goalsSaid looser

-- The theorems are waited for. No run of a command reaches this end, since Lean is done with them
-- in less than a second.
/--
info: Lean does not find the theorems of the goals, and compute their bounds, within 0 seconds
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok (_, _, placed) := placeIn whole "Entry" [] | throw (.userError "no instance")
  match ← (Support.RunPath.sayGoals placed 0).run with
  | .error (.failed why) => IO.println why
  | _ => throw (.userError "the theorems are not waited for")

end QuodSchemesTests.OpenedEntry.Path
