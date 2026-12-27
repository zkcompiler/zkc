module

public import QuodTests.Frontend.Schemes
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of the bounds in a text

A bound reads numbers that no program takes as a static natural, and names for its parts. What a
scheme gives is compared with numbers and errors that are written by hand, and a text with names for
parts with the one in which each name is written out. Then each rule on numbers and on names has a
text that breaks it. At the end stands what holds of the numbers and the errors of an accepted text,
beside numbers and errors of which it does not hold.
-/

namespace QuodTests.Frontend.Bounds

open Quod.Datum Quod.Frontend Schemes

@[expose] public section

def field : Ty := .primitive key% "field"
def group : Ty := .primitive key% "group"

/-- The kinds of the tests of schemes, a type whose values a verifier can draw, and one whose values
it cannot. -/
def vocabulary : Vocabulary :=
  { Schemes.vocabulary with types := [⟨key% "field", true⟩, ⟨key% "group", false⟩] }

/-- The records of the tests of schemes, a unit whose setting has the name of a class, and one with
two settings of one name. -/
def records : List UnitRecord := Schemes.records ++ [
  record ⟨key% "double", 1⟩ .protocol [] [key% "queries"] [key% "queries"],
  record ⟨key% "again", 1⟩ .protocol [] [key% "width", key% "width"] []]

/-- The lines up to the deployment of a scheme with two static naturals. The transport has one
setting, and the tree two. -/
abbrev deployed : List Nat := characters% "
type Pair = (field, field)

protocol Ask<n: nat, m: nat> roles(P, public V)(claim: bool @all, x: index<n + 1> @P):
    a <- send x to V
    o <- send [1, 2, 3, 4] from P to V as oracle openings
    c <- draw index<m + 1> from V to P
    guard @V claim

relation Known of Ask: claim

scheme S of Ask:
    relation = Known
    deployment = line(purpose = \"\", format = 0):
        line = transport 1 (slot = 16)
        openings = tree 2 (digest = 32, slot = 8, hash = \"b\")
"

/-- The reading of a text with these lines after the deployment. -/
def reading (lines : List Nat) : Except Refusal Module :=
  elaborate vocabulary ((characters% "module m\n") ++ deployed ++ lines) records

end

def queries : Error := .count key% "line.queries"

/-- What a scheme with these lines after its deployment gives: its numbers and its errors. -/
def read (lines : List Nat) : Option (List (List Number × List Error)) :=
  valueOf (·.schemes.map fun made => (made.numbers, made.goals.map (·.error))) (reading lines)

/-- The numbers and the errors of the text whose bounds have parts under names. -/
def parted : List (List Number × List Error) :=
  let lines := .add queries (.ratio (.literal 4) (.literal 1))
  let guess := .ratio (.literal 1) (.pow (.parameter 2) (.literal 3))
  [([.values field, .setting key% "openings" 0],
    [.add (.mul lines guess) (.mul lines (.ratio (.literal 1)
      (.pow (.literal 2) (.mul (.literal 8) (.parameter 3))))), guess])]

/-- Whether these lines after the deployment are refused where the mark stands. -/
def refused (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refusedIn (elaborate vocabulary · records) stage rule (deployed ++ marked)

/-- The same for the bound of a goal. -/
def refusedBound (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refused stage rule ((characters% "    goal soundness <= ") ++ marked)

/-! ## Numbers that a bound alone reads -/

/-- How many values a type has is a parameter after the two static naturals. -/
example : read (characters% "    goal soundness <= n / size<field>") =
    some [([.values field], [.ratio (.parameter 0) (.parameter 2)])] := by kernel_rfl

/-- An argument of a use has the name of its setting, and is said by its place. -/
example : read (characters% "    goal soundness <= openings::slot / 2 ^ (8 * line::slot)
    goal completeness <= openings::digest") =
    some [([.setting key% "openings" 1, .setting key% "line" 0, .setting key% "openings" 0],
      [.ratio (.parameter 2) (.pow (.literal 2) (.mul (.literal 8) (.parameter 3))),
        .ratio (.parameter 4) (.literal 1)])] := by kernel_rfl

/-- A number is listed once, however often the goals read it, and under one type however it is
written. -/
example : read (characters% "    goal soundness <= 1 / size<Pair> + 1 / size<field>
    goal completeness <= 1 / size<field> + 1 / size<(field, field)>") =
    some [([.values (.tuple [field, field]), .values field],
      [.add (.ratio (.literal 1) (.parameter 2)) (.ratio (.literal 1) (.parameter 3)),
        .add (.ratio (.literal 1) (.parameter 3)) (.ratio (.literal 1) (.parameter 2))])] := by
  kernel_rfl

/-- The types whose values a verifier can draw. The static naturals of the protocol are in scope. -/
example : read (characters% "    goal soundness <= size<bool> + size<index<n + 1>> + \
      size<[field; m]> + size<(bool, index<4>)>") =
    some [([.values .bool, .values (.bounded (.add (.parameter 0) (.literal 1))),
        .values (.sequence field (.parameter 1)), .values (.tuple [.bool, .bounded (.literal 4)])],
      [.ratio (.add (.add (.add (.parameter 2) (.parameter 3)) (.parameter 4)) (.parameter 5))
        (.literal 1)])] := by kernel_rfl

/-- The index of a type is a new name in it, and an item can be written over it. -/
example : read (characters% "    goal soundness <= size<[index<i + 1> for i in 0..n]>") =
    some [([.values (.sequence (.bounded (.add (.index 0) (.literal 1))) (.parameter 0))],
      [.ratio (.parameter 2) (.literal 1)])] := by kernel_rfl

/-! ### Refused -/

-- No coin of the type can be drawn: an index below `n` is none where `n` is zero.
example : refusedBound .type (.ofClass .coin) (characters% "size<¶nat>") := by kernel_rfl
example : refusedBound .type (.ofClass .coin) (characters% "size<¶bytes>") := by kernel_rfl
example : refusedBound .type (.ofClass .coin) (characters% "size<¶group>") := by kernel_rfl
example : refusedBound .type (.ofClass .coin) (characters% "size<¶index<n>>") := by kernel_rfl
example : refusedBound .type (.ofClass .coin) (characters% "1 / size<¶(field, group)>") := by
  kernel_rfl

-- `size` takes one type, and nothing else takes one.
example : refusedBound .name (.unknown .type) (characters% "size<¶n>") := by kernel_rfl
example : refusedBound .type .type (characters% "size<¶n + 1>") := by kernel_rfl
example : refusedBound .type (.statics 1) (characters% "¶size<field, field>") := by kernel_rfl
example : refusedBound .scheme .bound (characters% "¶size<field>(n)") := by kernel_rfl
example : refusedBound .scheme .bound (characters% "¶count<field>") := by kernel_rfl
example : refusedBound .scheme .bound (characters% "¶line::size<field>") := by kernel_rfl
example : refusedBound .name (.unknown .part) (characters% "¶size") := by kernel_rfl

-- What implements a function is no number, and a use has the settings of its own unit.
example : refusedBound .name (.unknown .ofUse) (characters% "¶openings::hash") := by kernel_rfl
example : refusedBound .name (.unknown .ofUse) (characters% "¶line::digest") := by kernel_rfl
example : refusedBound .name (.unknown .ofUse) (characters% "¶transport::slot") := by kernel_rfl

/-- The same for a line of the deployment. -/
def refusedUse (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refused stage rule ((characters% "        ") ++ marked)

-- A unit is not used where a bound could not say which of two things is meant.
example : refusedUse .name .twoSettings (characters% "one = ¶double 1 (queries = 1)") := by
  kernel_rfl

example : refusedUse .name .twoSettings (characters% "one = ¶again 1 (width = 1, width = 2)") := by
  kernel_rfl

/-! ## Parts of a bound under names -/

/-- Four parts and two goals: a natural, a ratio, a sum with a class of queries, and a product of
two parts before it. -/
example : read (characters% "    lines = line::queries + 4
    guess = 1 / size<field> ^ 3
    width = 8 * openings::digest
    both = lines * guess
    goal soundness <= both + lines / 2 ^ width
    goal completeness <= guess") = some parted := by kernel_rfl

/-- A name stands for what its expression is: the text in which each name is written out gives the
same numbers and the same errors. -/
example : read (characters% "    goal soundness <= \
    (line::queries + 4) * (1 / size<field> ^ 3) + \
    (line::queries + 4) / 2 ^ (8 * openings::digest)
    goal completeness <= 1 / size<field> ^ 3") = some parted := by kernel_rfl

/-- The numbers stand as the goals read them, whichever parts have names and in whatever order the
lines of these stand. -/
example : [characters% "    goal soundness <= line::slot * (1 / size<field>)",
    characters% "    guess = 1 / size<field>
    goal soundness <= line::slot * guess",
    characters% "    guess = 1 / size<field>
    wide = line::slot
    goal soundness <= wide * guess",
    characters% "    wide = line::slot
    guess = 1 / size<field>
    goal soundness <= wide * guess"].map read =
    List.replicate 4 (some [([.setting key% "line" 0, .values field],
      [.mul (.ratio (.parameter 2) (.literal 1)) (.ratio (.literal 1) (.parameter 3))])]) := by
  kernel_rfl

/-- And not for its characters: with these in its place the sum would not be a factor. -/
example : read (characters% "    lines = line::queries + 4
    goal soundness <= lines * n
    goal completeness <= line::queries + 4 * n") = some [([],
      [.mul (.add queries (.ratio (.literal 4) (.literal 1)))
          (.ratio (.parameter 0) (.literal 1)),
        .add queries (.ratio (.mul (.literal 4) (.parameter 0)) (.literal 1))])] := by kernel_rfl

/-- `size` is a word before `<` alone, and a name elsewhere. -/
example : read (characters% "    size = n + 1
    goal soundness <= size / size<field>") =
    some [([.values field], [.ratio (.add (.parameter 0) (.literal 1)) (.parameter 2)])] := by
  kernel_rfl

/-- A declaration after the scheme can have the name of a part. -/
example : read (characters% "    later = 1
    goal soundness <= later

def later(x: bool) -> bool: x") = some [([], [.ratio (.literal 1) (.literal 1)])] := by kernel_rfl

/-! ### Refused -/

-- The name is of nothing else: a static natural, a declaration, a use or a part before it.
example : refused .name .used (characters% "    ¶n = 1
    goal soundness <= n") := by kernel_rfl
example : refused .name .used (characters% "    ¶Pair = 1
    goal soundness <= Pair") := by kernel_rfl
example : refused .name .used (characters% "    ¶line = 1
    goal soundness <= line") := by kernel_rfl
example : refused .name .used (characters% "    one = 1
    ¶one = 2
    goal soundness <= one") := by kernel_rfl

-- An index in a type has another name than a static natural, a use and a part, whatever line the
-- type stands in.
example : refusedBound .name .used (characters% "size<[bool for ¶n in 0..2]>") := by kernel_rfl
example : refusedBound .name .used (characters% "size<[bool for ¶line in 0..2]>") := by kernel_rfl
example : refused .name .used (characters% "    i = 2
    goal soundness <= i * size<[index<i + 1> for ¶i in 0..n]>") := by kernel_rfl
example : refused .name .used (characters% "    most = size<[index<i + 1> for ¶i in 0..n]>
    i = 2
    goal soundness <= i * most") := by kernel_rfl

-- A type is over static naturals, and a part is none.
example : refused .name (.unknown .natural) (characters% "    k = 3
    goal soundness <= 1 / size<index<¶k>>") := by kernel_rfl
example : refused .name (.unknown .natural) (characters% "    k = 3
    guess = 1 / size<index<¶k>>
    goal soundness <= k * guess") := by kernel_rfl

-- A part after it or a goal reads each.
example : refused .name .idle (characters% "    one = 1
    ¶two = 2
    goal soundness <= one") := by kernel_rfl
example : refused .name .idle (characters% "    ¶one = 1
") := by kernel_rfl
example : refused .name .idle (characters% "    one = 1
    ¶two = one
    goal soundness <= one") := by kernel_rfl
-- A path is another name.
example : refused .name .idle (characters% "    ¶slot = 1
    goal soundness <= line::slot") := by kernel_rfl

-- A part is over those before it, and not over itself.
example : refused .name (.unknown .part) (characters% "    one = ¶two
    two = 2
    goal soundness <= one + two") := by kernel_rfl
example : refused .name (.unknown .part) (characters% "    one = ¶one + 1
    goal soundness <= one") := by kernel_rfl

-- A bound that is refused in a goal is refused in a part.
example : refused .scheme .bound (characters% "    one = 2 ¶- 1
    goal soundness <= one") := by kernel_rfl
example : refused .scheme .divisor (characters% "    one = line::queries
    goal soundness <= 1 / ¶one") := by kernel_rfl

-- The parts stand before the goals, and `goal` is the name of none.
example : refused .tree (.expected (.name key% "goal")) (characters% "    goal soundness <= 1
    ¶one = 1") := by kernel_rfl
example : refused .tree .name (characters% "    goal ¶= 1") := by kernel_rfl
-- Nor are the words of the lines before.
example : refused .tree (.expected (.name key% "goal")) (characters% "    ¶relation = 1
    goal soundness <= relation") := by kernel_rfl
example : refused .tree (.expected (.name key% "goal")) (characters% "    ¶deployment = 1
    goal soundness <= deployment") := by kernel_rfl
example : refused .tree .newName (characters% "    ¶a::b = 1") := by kernel_rfl

/-! ## What holds of the numbers and the errors of every accepted text -/

theorem coin_of_given {vocabulary : Vocabulary} {naturals : Nat} {choices : DeploymentChoices}
    {type : Ty} : Given vocabulary naturals choices (.values type) →
      type.isCoin vocabulary.coinType (fun _ => false) = true
  | .values _ coin => coin

/-- `checked_of_elaborate` read at one number: a verifier can draw a coin of the type whose values a
goal counts. -/
theorem coin_of_number {lines : List Nat} {made : Module} (accepted : reading lines = .ok made)
    {scheme : SchemeDefinition} (found : scheme ∈ made.schemes) {type : Ty}
    (read : .values type ∈ scheme.numbers) :
    type.isCoin vocabulary.coinType (fun _ => false) = true := by
  have coin := coin_of_given (((checked_of_elaborate accepted).schemes scheme found).numbers _ read)
  obtain ⟨kinds, -, same⟩ := vocabulary_of_elaborate accepted
  rwa [same] at coin

/-- The same at a setting: a use of the deployment has the argument. -/
theorem argument_of_number {lines : List Nat} {made : Module} (accepted : reading lines = .ok made)
    {scheme : SchemeDefinition} (found : scheme ∈ made.schemes) {key : Key} {position : Nat}
    (read : .setting key position ∈ scheme.numbers) :
    ∃ use ∈ scheme.choices.all, use.key = key ∧ (use.arguments[position]?).isSome := by
  cases ((checked_of_elaborate accepted).schemes scheme found).numbers _ read with
  | setting member below => exact ⟨_, member, rfl, by simp [below]⟩

/-- The same at any number: a scheme lists it once. -/
theorem count_of_number {lines : List Nat} {made : Module} (accepted : reading lines = .ok made)
    {scheme : SchemeDefinition} (found : scheme ∈ made.schemes) {number : Number}
    (read : number ∈ scheme.numbers) : scheme.numbers.count number = 1 :=
  ((checked_of_elaborate accepted).schemes scheme found).once.count_of_mem read

/-- The same at one error: it is over the static naturals and after them the numbers. -/
theorem over_of_error {lines : List Nat} {made : Module} (accepted : reading lines = .ok made)
    {scheme : SchemeDefinition} (found : scheme ∈ made.schemes) {goal : Goal Resolved}
    (states : goal ∈ scheme.goals) :
    Bound (scheme.naturals.length + scheme.numbers.length) (scheme.choices.counts records ·)
      goal.error :=
  (((checked_of_elaborate accepted).schemes scheme found).goals goal states).2.2

/-! ### Numbers that are none of a scheme -/

/-- A list that has a number twice. -/
example : ¬ [Number.values field, .setting key% "line" 0, .values field].Nodup := by decide

/-- A type of which no coin can be drawn. -/
example (naturals : Nat) (choices : DeploymentChoices) :
    ¬ Given vocabulary naturals choices (.values group) :=
  fun held => absurd (coin_of_given held) (by decide +kernel)

theorem forms_of_given {vocabulary : Vocabulary} {naturals : Nat} {choices : DeploymentChoices}
    {type : Ty} : Given vocabulary naturals choices (.values type) →
      vocabulary.forms naturals [] 0 type = true
  | .values forms _ => forms

/-- A type of which a coin can be drawn, over a natural that a scheme with two does not have. -/
def outside : Ty := .sequence field (.parameter 9)

example : outside.isCoin vocabulary.coinType (fun _ => false) = true := by decide +kernel

example (choices : DeploymentChoices) : ¬ Given vocabulary 2 choices (.values outside) :=
  fun held => absurd (forms_of_given held) (by decide +kernel)

/-- An argument that the use does not have, and one of a use that the deployment does not have. -/
def choices : DeploymentChoices :=
  ⟨0, .line [] ⟨key% "line", ⟨key% "transport", 1⟩, [16], []⟩, [], []⟩

theorem line_of_setting {naturals position : Nat} {key : Key} :
    Given vocabulary naturals choices (.setting key position) → key = key% "line" ∧ position < 1
  | .setting member below => by
    cases List.mem_singleton.mp member
    exact ⟨rfl, below⟩

example : ¬ Given vocabulary 2 choices (.setting key% "line" 1) :=
  fun held => absurd (line_of_setting held).2 (by decide)

example : ¬ Given vocabulary 2 choices (.setting key% "openings" 0) :=
  fun held => absurd (line_of_setting held).1 (by decide)

/-! ### An error that reads a number -/

theorem values_of_bound {naturals : Nat} {counted : Key → Prop} {top bottom : NatExpr} :
    Bound naturals counted (.ratio top bottom) → Valued naturals top ∧ Valued naturals bottom
  | .ratio top bottom => ⟨top, bottom⟩

/-- The error of `n / size<field>`, a bound over two static naturals and one number, is over three
naturals, and not over the static naturals alone. -/
example (counted : Key → Prop) : Bound (2 + 1) counted (.ratio (.parameter 0) (.parameter 2)) ∧
    ¬ Bound 2 counted (.ratio (.parameter 0) (.parameter 2)) := by
  refine ⟨.ratio (.parameter (by decide)) (.parameter (by decide)), fun held => ?_⟩
  obtain ⟨_, value⟩ := (values_of_bound held).2 [0, 0] (by decide)
  nomatch value

end QuodTests.Frontend.Bounds
