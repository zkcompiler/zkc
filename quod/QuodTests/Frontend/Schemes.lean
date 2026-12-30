module

public import Quod.Frontend.File.Laws
import QuodTests.Support.GivenVocabulary
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of schemes in a text

What a scheme gives is compared with data that is written by hand: the choices of its deployment,
and its goals with their bounds. Then each rule on schemes has a text that breaks it, with the place
at which it is refused. The records of units are written here, and so is the vocabulary, which has
two kinds of oracle messages. What a text reads of a record is its name, its part, what it leaves
open, its settings, its operators and its classes. No record here has an operator.
-/

namespace QuodTests.Frontend.Schemes

open Quod.Datum Quod.Frontend

@[expose] public section

/-- A record, of a unit that declares nothing. -/
def record (name : UnitName) (part : UnitPart) (opens : List Opened) (settings classes : List Key) :
    UnitRecord where
  name := name
  part := part
  opens := opens
  settings := settings
  classes := classes
  declares := fun _ _ _ => none
  meaning := 0

def records : List UnitRecord := [
  record ⟨key% "transport", 1⟩ .transport [.bytes] [key% "slot"] [key% "queries"],
  record ⟨key% "tree", 2⟩ .commitment [.bytes] [key% "digest", key% "slot"]
    [key% "queries", key% "leaves"],
  record ⟨key% "entries", 1⟩ .protocol [] [] [],
  record ⟨key% "entries", 2⟩ .protocol [] [key% "length"] [],
  -- A unit that leaves two functions open.
  record ⟨key% "pair", 1⟩ .protocol [.bytes, .bytes] [] []]

/-- A kind of oracle messages, each a vector of four naturals. -/
def kind (key : Key) : KindDecl :=
  ⟨key, ⟨0, []⟩, .sequence .nat (.literal 4), .bounded (.literal 4), .nat, Core.sequenceItem.key,
    ⟨[.literal 4], [.nat]⟩⟩

def vocabulary : Vocabulary := ⟨[], [], [], [kind key% "roots", kind key% "openings"]⟩

end

/-- A protocol with two static naturals and an oracle message of each kind, and a relation of it. -/
public abbrev head : List Nat := characters% "
protocol Ask<n: nat, m: nat> roles(P, public V)(claim: bool @all, x: index<n + 1> @P):
    a <- send x to V
    r <- send [1, 2, 3, 4] from P to V as oracle roots
    o <- send [5, 6, 7, 8] from P to V as oracle openings
    c <- draw index<m + 1> from V to P
    guard @V claim

relation Known of Ask: claim
"

/-- The two kinds of the vocabulary, as a text declares them. -/
public abbrev declaredKinds : List Nat := characters% "
kind roots = sequence::item<4, nat>
kind openings = sequence::item<4, nat>
"

/-- What the schemes of a module with these lines after the head are, seen through a function. -/
def schemes {α : Type} (read : SchemeDefinition → α) (text : List Nat) : Option (List α) :=
  valueOf (·.schemes.map read)
    (readBeside vocabulary ((characters% "module m\n") ++ head ++ text) records)

/-! ## What a scheme gives -/

public abbrev full : List Nat := characters% "
pub scheme Full of Ask:
    relation = Known
    deployment = line(purpose = \"\\x02 a\", format = 1):
        openings = tree 2 (digest = 32, slot = 8, hash = \"sha2-256.mgf1\")
        line = transport 1 (slot = 16, hash = \"other\")
        entries = entries 1
    goal soundness <= (line::queries + n) * (17 / 16 * (1 / (m + 1)))
    goal completeness <= 0
"

example : schemes (fun made => (made.name, made.exported, made.protocol, made.related,
      made.naturals)) full =
    some [(key% "Full", true, key% "Ask", key% "Known", [key% "n", key% "m"])] := by
  kernel_rfl

/-- The transport is in the carrier, the tree is a commitment to the kind of its key, which it
holds, and the unit of the protocol stands by itself. -/
def fullDeployment : DeploymentChoices where
  format := 1
  carrier := .line [2, 32, 97]
    ⟨key% "line", ⟨key% "transport", 1⟩, [16], [.named key% "other"]⟩
  commitments := [
    ⟨kind key% "openings", ⟨key% "tree", 2⟩, [32, 8], [.named key% "sha2-256.mgf1"]⟩]
  uses := [⟨key% "entries", ⟨key% "entries", 1⟩, [], []⟩]

example : schemes (·.choices) full = some [fullDeployment] := by kernel_rfl

/-- The error of the goal of soundness. -/
def fullError : Error :=
  .mul (.add (.count key% "line.queries") (.ratio (.parameter 0) (.literal 1)))
    (.mul (.ratio (.literal 17) (.literal 16))
      (.ratio (.literal 1) (.add (.parameter 1) (.literal 1))))

example : schemes (·.goals) full = some [[
    { property := Property.soundness, construction := none, error := fullError },
    { property := Property.completeness
      construction := none
      error := .ratio (.literal 0) (.literal 1) }]] := by
  kernel_rfl

/-- A scheme holds the protocol and the relation that it names, in hand. -/
example : schemes (fun made => (made.stages.map some, some made.relation)) full =
    valueOf (fun made => List.zip (made.protocols.map ([·.linked]))
      (made.relations.map (·.definition.linked)))
      (readBeside vocabulary ((characters% "module m\n") ++ head)) := by
  kernel_rfl

/-- Two protocols, each with an oracle message of a kind of its own, one that calls the first of
them and sends nothing itself, and a scheme of each with a commitment to that kind. -/
abbrev sending : List Nat := characters% "module m

protocol Rooted roles(P, public V)(claim: bool @all, x: [nat; 4] @P):
    sent <- send x to V as oracle roots
    at <- draw index<4> from V to P
    guard @V:
        read <- ask roots::query(sent, at)
        return claim or read == 0

protocol Opened roles(P, public V)(claim: bool @all, x: [nat; 4] @P):
    sent <- send x to V as oracle openings
    at <- draw index<4> from V to P
    guard @V:
        read <- ask openings::query(sent, at)
        return claim or read == 0

protocol Through roles(P, public V)(claim: bool @all, x: [nat; 4] @P):
    () <- Rooted(claim, x)

relation Root of Rooted: claim
relation Open of Opened: claim
relation Called of Through: claim

scheme R of Rooted:
    relation = Root
    deployment = transcript(format = 0):
        roots = tree 2 (digest = 32, slot = 8)

scheme O of Opened:
    relation = Open
    deployment = transcript(format = 0):
        openings = tree 2 (digest = 32, slot = 8)

scheme T of Through:
    relation = Called
    deployment = transcript(format = 0):
        roots = tree 2 (digest = 32, slot = 8)
"

/-- The keys of the kinds that the protocol of each scheme declares, and whether they are the kinds
that the commitments of its deployment hold. -/
def served (kinds : ResolvedDescription → List KindDecl) : Option (List (List Key × Bool)) :=
  valueOf (·.schemes.map fun made =>
    let declared := made.stages.flatMap kinds
    (declared.map (·.key), decide (made.choices.kinds = declared)))
      (readBeside vocabulary sending records)

-- **A scheme declares the kinds of its own protocol**, and among them those of a protocol that it
-- calls, which the transcript of the call mentions. So a kind of another protocol of the text asks
-- no commitment of its deployment.
example : served (·.source.vocabulary.kinds) =
    some [([key% "roots"], true), ([key% "openings"], true), ([key% "roots"], true)] := by
  kernel_rfl

-- With every kind of the text in its header no scheme would have its commitments.
example : served (fun _ => vocabulary.kinds) =
    some (List.replicate 3 ([key% "roots", key% "openings"], false)) := by
  kernel_rfl

/-- The lines of a scheme before what follows `deployment =`. -/
abbrev plain : List Nat := characters% "
scheme S of Ask:
    relation = Known
    deployment = "

-- The other carriers, a scheme without a goal, and a unit without its implementation.
example : schemes (fun made => (made.choices, made.goals.length))
      (plain ++ characters% "transcript(format = 0)") =
    some [(⟨0, .transcript, [], []⟩, 0)] := by kernel_rfl

example : schemes (·.choices) (plain ++ characters% "channel(format = 2):
        a = entries 2 (length = 7)") =
    some [⟨2, .channel, [], [⟨key% "a", ⟨key% "entries", 2⟩, [7], []⟩]⟩] := by kernel_rfl

example : schemes (·.choices.all.map fun use => (use.arguments, use.implementations))
      (plain ++ characters% "line(purpose = \"\", format = 0):
        a = transport 1 (slot = 1)
        roots = tree 2 (digest = 2, slot = 3)") =
    some [[([1], []), ([2, 3], [])]] := by kernel_rfl

-- One unit under two keys, and a unit that leaves two functions open.
example : schemes (·.choices.uses) (plain ++ characters% "transcript(format = 0):
        b = entries 1
        c = pair 1 (hash = \"one\", hash = \"two\")
        a = entries 1") =
    some [[⟨key% "a", ⟨key% "entries", 1⟩, [], []⟩, ⟨key% "b", ⟨key% "entries", 1⟩, [], []⟩,
      ⟨key% "c", ⟨key% "pair", 1⟩, [], [.named key% "one", .named key% "two"]⟩]] := by
  kernel_rfl

-- The key of a use is a name of the deployment alone: here it is that of a static natural, and in
-- `Full` that of a kind. In a bound a class is a path and a natural a name.
example : schemes (·.goals.map (·.error)) (plain ++ characters% "line(purpose = \"\", format = 0):
        n = transport 1 (slot = 1)
    goal soundness <= n::queries + n") =
    some [[.add (.count key% "n.queries") (.ratio (.parameter 0) (.literal 1))]] := by kernel_rfl

-- The reader asks no range of a number.
example : schemes (·.choices.all.map (·.arguments))
      (plain ++ characters% "line(purpose = \"\", format = 0):
        line = transport 1 (slot = 0)") =
    some [[[0]]] := by kernel_rfl

-- The commitments and the units of the protocol stand in the order of their keys, a shorter one
-- first, whatever the order of the lines.
example : schemes (fun made => (made.choices.kinds.map (·.key),
      made.choices.uses.map (·.key))) (plain ++ characters% "transcript(format = 0):
        openings = tree 2 (digest = 1, slot = 1)
        ab = entries 1
        c = entries 1
        roots = tree 2 (digest = 1, slot = 1)") =
    some [([key% "roots", key% "openings"], [key% "c", key% "ab"])] := by kernel_rfl

/-! ## Bounds -/

/-- A deployment with a line, and a goal up to its bound. -/
abbrev goal : List Nat := plain ++ characters% "line(purpose = \"\", format = 0):
        line = transport 1 (slot = 1)
        openings = tree 2 (digest = 1, slot = 1)
    goal soundness <= "

/-- The error that a bound stands for. -/
def error (bound : List Nat) : Option (List (List Error)) :=
  schemes (·.goals.map (·.error)) (goal ++ bound)

def queries : Error := .count key% "line.queries"

-- An expression of naturals is a natural, over one.
example : error (characters% "7") = some [[.ratio (.literal 7) (.literal 1)]] := by kernel_rfl

example : error (characters% "n * 2 ^ m + (1 + m) * 3") = some [[.ratio
    (.add (.mul (.parameter 0) (.pow (.literal 2) (.parameter 1)))
      (.mul (.add (.literal 1) (.parameter 1)) (.literal 3))) (.literal 1)]] := by kernel_rfl

-- `/` makes a ratio of two naturals, and not the natural that rounds it.
example : error (characters% "17 / 16") = some [[.ratio (.literal 17) (.literal 16)]] := by
  kernel_rfl

example : error (characters% "n / (m + 1) * 2") = some [[.mul
    (.ratio (.parameter 0) (.add (.parameter 1) (.literal 1)))
    (.ratio (.literal 2) (.literal 1))]] := by kernel_rfl

example : error (characters% "1 / 2 / 3 + 1") = some [[.add
    (.mul (.ratio (.literal 1) (.literal 2)) (.ratio (.literal 1) (.literal 3)))
    (.ratio (.literal 1) (.literal 1))]] := by kernel_rfl

-- Whether a divisor is zero is not asked, and such a bound has no value.
example : error (characters% "1 / 0 + 1 / (0 * n)") = some [[.add
    (.ratio (.literal 1) (.literal 0))
    (.ratio (.literal 1) (.mul (.literal 0) (.parameter 0)))]] := by kernel_rfl

-- Classes of queries, of the transport and of another use.
example : error (characters% "2 * line::queries / n + openings::leaves") = some [[.add
    (.mul (.mul (.ratio (.literal 2) (.literal 1)) queries) (.ratio (.literal 1) (.parameter 0)))
    (.count key% "openings.leaves")]] := by kernel_rfl

/-! ## Schemes that are refused -/

/-- Whether a module with these lines after the head is refused where the mark stands. -/
def refused (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refusedBeside vocabulary stage rule (head ++ marked) records

/-! ### The protocol and the relation -/

example : refused .name .used (characters% "scheme ¶Known of Ask:
    relation = Known
    deployment = transcript(format = 0)") := by kernel_rfl

-- The name of a scheme is taken after it.
example : refused .name .used (plain ++ characters% "transcript(format = 0)
type ¶S = bool") := by kernel_rfl

example : refused .name .used (plain ++ characters% "transcript(format = 0)

scheme ¶S of Ask:
    relation = Known
    deployment = transcript(format = 0)") := by kernel_rfl

-- A name stands for one thing: neither the scheme nor a declaration before it has the name of a
-- static natural of the protocol, wherever that declaration stands.
example : refused .name (.inScope key% "n") (characters% "scheme n of ¶Ask:
    relation = Known
    deployment = transcript(format = 0)") := by kernel_rfl

example : refused .name (.inScope key% "m") (characters% "def m() -> bool: true
scheme S of ¶Ask:
    relation = Known
    deployment = transcript(format = 0)") := by kernel_rfl

example : refused .name (.unknown .protocol) (characters% "scheme S of ¶Known:
    relation = Known
    deployment = transcript(format = 0)") := by kernel_rfl

example : refused .name (.unknown .relation) (characters% "scheme S of Ask:
    relation = ¶Ask
    deployment = transcript(format = 0)") := by kernel_rfl

-- A relation after the scheme.
example : refused .name (.unknown .relation) (characters% "scheme S of Ask:
    relation = ¶Later
    deployment = transcript(format = 0)
relation Later of Ask: claim") := by kernel_rfl

example : refused .scheme (.relationOf key% "Other")
    (characters% "protocol Other roles(P, public V)(claim: bool @all, x: bool @P):
    a <- send x to V
relation Else of Other: claim
scheme S of Ask:
    relation = ¶Else
    deployment = transcript(format = 0)") := by kernel_rfl

example : refused .scheme .verdict
    (characters% "protocol Gives roles(P, public V)(x: bool @P) -> y: bool @all:
    a <- send x to V
    return a
relation Any of Gives: true
scheme S of ¶Gives:
    relation = Any
    deployment = transcript(format = 0)") := by kernel_rfl

-- A scheme holds all its code: that of its protocol, and that of its relation.
example : refused .scheme .elsewhere
    (characters% "def ok(x: bool) -> bool = given
protocol Told roles(P, public V)(x: bool @P):
    a <- send x to V
    guard @V ok(a)
relation Any of Told: true
scheme S of ¶Told:
    relation = Any
    deployment = transcript(format = 0)") := by kernel_rfl

example : refused .scheme .elsewhere (characters% "def ok(x: bool) -> bool = given
relation Any of Ask: ok(claim)
scheme S of Ask:
    relation = ¶Any
    deployment = transcript(format = 0)") := by kernel_rfl

/-! ### The carrier -/

/-- The same for what stands after `deployment =`. -/
def refusedDeployment (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refused stage rule (plain ++ marked)

example : refusedDeployment .name (.unknown .carrier) (characters% "¶relay(format = 0)") := by
  kernel_rfl

-- The settings have one order, and each is a string or a number.
example : refusedDeployment .scheme (.setting key% "purpose" true)
    (characters% "line(¶format = 0, purpose = \"\")") := by kernel_rfl

example : refusedDeployment .scheme (.setting key% "purpose" true)
    (characters% "line(¶purpose = 0, format = 0)") := by kernel_rfl

example : refusedDeployment .scheme (.setting key% "format" false)
    (characters% "line(purpose = \"\", ¶format = \"0\")") := by kernel_rfl

example : refusedDeployment .scheme (.setting key% "format" false)
    (characters% "¶line(purpose = \"\")") := by kernel_rfl

example : refusedDeployment .scheme (.setting key% "format" false)
    (characters% "transcript(¶purpose = \"\")") := by kernel_rfl

example : refusedDeployment .scheme .settings
    (characters% "line(purpose = \"\", format = 0, ¶capacity = 1)") := by kernel_rfl

example : refusedDeployment .scheme .settings
    (characters% "channel(format = 0, ¶format = 0)") := by kernel_rfl

/-! ### The uses of units -/

/-- The same for what stands in the deployment of a line, after its transport. -/
def refusedUse (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refusedDeployment stage rule ((characters% "line(purpose = \"\", format = 0):
        line = transport 1 (slot = 1)
        ") ++ marked)

example : refusedUse .name (.unknown .unit) (characters% "a = ¶vector 1") := by kernel_rfl

example : refusedUse .name (.otherVersion [2]) (characters% "a = ¶tree 1") := by kernel_rfl

-- Two records under one name and version.
example : refusedIn (elaborateWith [] · (records ++ records)) .name .twoUnits
    (declaredKinds ++ head ++ plain ++ characters% "transcript(format = 0):
        a = ¶entries 1") := by kernel_rfl

-- A text without records has no unit to deploy.
example : refusedIn (elaborateWith []) .name (.unknown .unit)
    (declaredKinds ++ head ++ plain ++ characters% "transcript(format = 0):
        a = ¶entries 1") := by kernel_rfl

-- A setting that is left out, one out of order, one of another sort, and one too many.
example : refusedUse .scheme (.setting key% "digest" false) (characters% "a = ¶tree 2") := by
  kernel_rfl

example : refusedUse .scheme (.setting key% "slot" false)
    (characters% "a = ¶tree 2 (digest = 1)") := by kernel_rfl

example : refusedUse .scheme (.setting key% "digest" false)
    (characters% "a = tree 2 (¶slot = 1, digest = 1)") := by kernel_rfl

example : refusedUse .scheme (.setting key% "slot" false)
    (characters% "a = tree 2 (digest = 1, ¶slot = \"1\")") := by kernel_rfl

example : refusedUse .scheme (.setting key% "slot" false)
    (characters% "a = tree 2 (digest = 1, ¶hash = \"b\")") := by kernel_rfl

example : refusedUse .scheme .settings (characters% "a = entries 1 (¶length = 1)") := by
  kernel_rfl

-- What a unit leaves open is answered by strings, each of them or none.
example : refusedUse .scheme (.setting key% "hash" true)
    (characters% "a = tree 2 (digest = 1, slot = 1, ¶hash = 1)") := by kernel_rfl

example : refusedUse .scheme (.setting key% "hash" true)
    (characters% "a = tree 2 (digest = 1, slot = 1, ¶capacity = 1)") := by kernel_rfl

example : refusedUse .scheme .settings
    (characters% "a = tree 2 (digest = 1, slot = 1, hash = \"b\", ¶hash = \"b\")") := by kernel_rfl

example : refusedUse .scheme (.setting key% "hash" true)
    (characters% "a = ¶pair 1 (hash = \"b\")") := by kernel_rfl

example : refusedUse .scheme .settings (characters% "a = entries 1 (¶hash = \"b\")") := by
  kernel_rfl

-- A line has one transport, and the other carriers have none.
example : refusedDeployment .scheme .transport
    (characters% "¶line(purpose = \"\", format = 0)") := by kernel_rfl

example : refusedDeployment .scheme .transport (characters% "¶line(purpose = \"\", format = 0):
        line = entries 1") := by kernel_rfl

example : refusedUse .scheme .transport (characters% "a = ¶transport 1 (slot = 1)") := by
  kernel_rfl

example : refusedDeployment .scheme .transport (characters% "transcript(format = 0):
        line = ¶transport 1 (slot = 1)") := by kernel_rfl

-- Two uses have two keys, also where one of them is the transport.
example : refusedUse .tree .twice (characters% "roots = entries 1
        ¶roots = tree 2 (digest = 1, slot = 1)") := by kernel_rfl

example : refusedUse .tree .twice (characters% "¶line = entries 1") := by kernel_rfl

-- A commitment is used under the key of a kind of oracle message that the protocol of the scheme
-- has, and a unit of the protocol under any key.
example : refusedUse .scheme .commitment
    (characters% "¶root = tree 2 (digest = 1, slot = 1)") := by kernel_rfl

/-- `sending` up to the deployment of a scheme of a protocol. -/
abbrev sendingWith (scheme : List Nat) : List Nat := (characters% "
protocol Rooted roles(P, public V)(claim: bool @all, x: [nat; 4] @P):
    sent <- send x to V as oracle roots
    guard @V claim

protocol Through roles(P, public V)(claim: bool @all, x: [nat; 4] @P):
    () <- Rooted(claim, x)

protocol Plain roles(P, public V)(claim: bool @all, x: [nat; 4] @P):
    sent <- send x to V
    guard @V claim

relation Root of Rooted: claim
relation Called of Through: claim
relation Bare of Plain: claim

scheme S of ") ++ scheme

-- That is so where the text has the kind, and another protocol of it a message of the kind.
example : refused .scheme .commitment (sendingWith (characters% "Plain:
    relation = Bare
    deployment = transcript(format = 0):
        ¶roots = tree 2 (digest = 1, slot = 1)")) := by kernel_rfl

example : refused .scheme .commitment (sendingWith (characters% "Rooted:
    relation = Root
    deployment = transcript(format = 0):
        ¶openings = tree 2 (digest = 1, slot = 1)")) := by kernel_rfl

-- A protocol mentions what the protocols that it calls mention. That each kind has a commitment is
-- not asked of a text, and neither is that a message of the kind is sent: a protocol whose claim
-- holds one mentions the kind too.
example : schemes (·.choices.kinds.map (·.key)) (sendingWith (characters% "Through:
    relation = Called
    deployment = transcript(format = 0):
        roots = tree 2 (digest = 1, slot = 1)")) = some [[key% "roots"]] := by kernel_rfl

example : schemes (·.choices.kinds.map (·.key)) (sendingWith (characters% "Rooted:
    relation = Root
    deployment = transcript(format = 0)")) = some [[]] := by kernel_rfl

example : schemes (·.choices.kinds.map (·.key)) (characters% "
protocol Taking roles(P, public V)(claim: bool @all, root: Oracle<roots> @(P, V)):
    guard @V claim

relation Taken of Taking: claim

scheme S of Taking:
    relation = Taken
    deployment = transcript(format = 0):
        roots = tree 2 (digest = 1, slot = 1)") = some [[key% "roots"]] := by kernel_rfl

/-! ### The version of a unit

A unit that the text uses stands in its deployment at the version of the line with `use`. The unit
is given here at two versions, and so are its records. -/

/-- The unit `entries` at a version. It names the two kinds, and owns nothing. -/
def entriesAt (version : Nat) : UnitData :=
  ⟨⟨key% "entries", version⟩, vocabulary, .none⟩

/-- The reading of a text that can use the unit at both versions. -/
def beside (text : List Nat) : Except Refusal Module :=
  elaborateWith [entriesAt 1, entriesAt 2] text records

example : refusedIn beside .scheme (.twoVersions key% "entries" 1 2)
    ((characters% "use entries 1") ++ head ++ plain ++ characters% "channel(format = 0):
        a = ¶entries 2 (length = 7)") := by kernel_rfl

example : refusedIn beside .scheme (.twoVersions key% "entries" 2 1)
    ((characters% "use entries 2") ++ head ++ plain ++ characters% "channel(format = 0):
        roots = tree 2 (digest = 1, slot = 1)
        a = ¶entries 1") := by kernel_rfl

-- At the version of the text it is accepted, and so is a unit that the text does not use.
example : valueOf (fun made => (made.uses, made.schemes.map (·.choices.all.map (·.unit))))
      (beside ((characters% "module m\nuse entries 2") ++ head ++ plain ++
        characters% "channel(format = 0):
        a = entries 2 (length = 7)
        roots = tree 2 (digest = 1, slot = 1)")) =
    some ([⟨key% "entries", 2⟩], [[⟨key% "tree", 2⟩, ⟨key% "entries", 2⟩]]) := by kernel_rfl

/-! ### The goals -/

example : refusedDeployment .scheme .property (characters% "transcript(format = 0)
    goal ¶knowledge <= 0") := by kernel_rfl

-- A scheme has one goal of a property, whatever the two bounds are.
example : refusedDeployment .tree .twice (characters% "transcript(format = 0)
    goal soundness <= 0
    goal completeness <= 0
    goal ¶soundness <= 1") := by kernel_rfl

example : refusedDeployment .tree .twice (characters% "transcript(format = 0)
    goal completeness <= 0
    goal ¶completeness <= 0") := by kernel_rfl

/-- The same for the bound of a goal, where the deployment has a line and a tree. -/
def refusedBound (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refused stage rule (goal ++ marked)

-- A class is one that a unit of the deployment counts, under the key of its use.
example : refusedBound .name (.unknown .ofUse) (characters% "1 / 2 + ¶line::leaves") := by
  kernel_rfl

example : refusedBound .name (.unknown .ofUse) (characters% "¶tree::queries") := by kernel_rfl

example : refusedBound .name (.unknown .ofUse) (characters% "¶transport::queries") := by
  kernel_rfl

example : refusedBound .name (.unknown .part) (characters% "n + ¶k") := by kernel_rfl

-- The names of the ports are of no natural.
example : refusedBound .name (.unknown .part) (characters% "¶claim") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "n ¶- 1") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "line::queries ¶^ 2") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "2 ¶^ line::queries") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "n ¶== m") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "1 + ¶(n, m)") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "1 + ¶\"2\"") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "¶n(m)") := by kernel_rfl

example : refusedBound .scheme .divisor (characters% "1 / ¶line::queries") := by kernel_rfl

example : refusedBound .scheme .divisor (characters% "1 / ¶(1 / 2)") := by kernel_rfl

/-! ## `/` elsewhere -/

example : refused .size .size (characters% "type T = index<4 ¶/ 2>") := by kernel_rfl

example : refused .type .operator (characters% "def f(x: nat, y: nat) -> nat: x ¶/ y") := by
  kernel_rfl

/-! ## What holds of every scheme of an accepted text -/

/-- `checked_of_elaborateWith` read at one use: the transport of a line has a record of that part,
and a number for each of its settings. -/
theorem transport_fits {units : List UnitData} {text : List Nat} {made : Module}
    (accepted : elaborateWith units text records = .ok made) {scheme : SchemeDefinition}
    (found : scheme ∈ made.schemes) {purpose : List UInt8} {use : UnitUse}
    (line : scheme.choices.carrier = .line purpose use) :
    ∃ record, UnitRecord.find? records use.unit = some record ∧ record.part = .transport ∧
      use.arguments.length = record.settings.length := by
  obtain ⟨record, fits⟩ := ((checked_of_elaborateWith accepted).schemes scheme found).uses
    .transport use (by simp [DeploymentChoices.parts, line, Carrier.transport?])
  exact ⟨record, fits.found, fits.part, fits.arguments⟩

/-- `checked_of_elaborateWith` and `uses_of_elaborateWith` read at one version: a commitment of the
deployment under the tree is at the version of each line of the text that uses the tree. -/
theorem tree_version {units : List UnitData} {text : List Nat} {made : Module}
    (accepted : elaborateWith units text records = .ok made) {scheme : SchemeDefinition}
    (found : scheme ∈ made.schemes) {use : CommitmentUse}
    (used : use ∈ scheme.choices.commitments) (named : use.unit.key = key% "tree") :
    ∃ file, parse text = .ok file ∧
      ∀ line ∈ file.uses, line.name.key = key% "tree" → use.unit.version = line.version := by
  obtain ⟨record, fits⟩ := ((checked_of_elaborateWith accepted).schemes scheme found).uses
    .commitment use.use (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨use, used, rfl⟩)))
  obtain ⟨file, tree, uses⟩ := uses_of_elaborateWith accepted
  refine ⟨file, tree, fun line inside tree => ?_⟩
  have used : ⟨line.name.key, line.version⟩ ∈ made.uses := by
    rw [uses]
    exact List.mem_map.mpr ⟨line, inside, rfl⟩
  exact congrArg UnitName.version (fits.version _ used (tree.trans named.symm)).symm

/-- `checked_of_elaborateWith` read at one kind: a commitment holds a kind that the protocol of the
scheme declares. -/
theorem kind_declared {units : List UnitData} {text : List Nat} {made : Module}
    (accepted : elaborateWith units text records = .ok made) {scheme : SchemeDefinition}
    (found : scheme ∈ made.schemes) {use : CommitmentUse}
    (used : use ∈ scheme.choices.commitments) : use.kind ∈ scheme.kinds :=
  ((checked_of_elaborateWith accepted).schemes scheme found).kinds _
    (List.mem_map_of_mem used)

/-- Where a scheme that a text says deploys the tree with two numbers and one name, a line of the
text says the first number as `digest`, the second as `slot` and the name as `hash`. -/
theorem line_of_tree {item : SchemeItem} {scheme : SchemeDefinition}
    (says : item.Says records scheme) {key hash : Key} {digest slot : Nat}
    (used : ⟨key, ⟨key% "tree", 2⟩, [digest, slot], [.named hash]⟩ ∈ scheme.choices.all) :
    ∃ line ∈ item.deployment.uses, line.key.key = key ∧ line.settings.map Setting.held =
      [(key% "digest", .inl digest), (key% "slot", .inl slot), (key% "hash", .inr hash)] := by
  obtain ⟨line, inside, says⟩ := says.uses _ used
  obtain ⟨record, known, -, -, settings⟩ := says.settings
  cases (show UnitRecord.find? records ⟨key% "tree", 2⟩ = some records[1] from rfl).symm.trans known
  exact ⟨line, inside, says.key, settings⟩

/-- `said_of_elaborateWith` read at one use, that of a tree. -/
theorem tree_said {units : List UnitData} {text : List Nat} {made : Module}
    (accepted : elaborateWith units text records = .ok made) {scheme : SchemeDefinition}
    (found : scheme ∈ made.schemes) {key hash : Key} {digest slot : Nat}
    (used : ⟨key, ⟨key% "tree", 2⟩, [digest, slot], [.named hash]⟩ ∈ scheme.choices.all) :
    ∃ file item, parse text = .ok file ∧ .scheme item ∈ file.items ∧
      ∃ line ∈ item.deployment.uses, line.key.key = key ∧ line.settings.map Setting.held =
        [(key% "digest", .inl digest), (key% "slot", .inl slot), (key% "hash", .inr hash)] := by
  obtain ⟨file, tree, said, -⟩ := said_of_elaborateWith accepted
  obtain ⟨item, there, says⟩ := said scheme found
  exact ⟨file, item, tree, there, line_of_tree says used⟩

/-! ### At one text -/

/-- The scheme `Full` is checked: the theorem on every text, at the values that the kernel reads
from this one. -/
theorem full_checked : ∃ scheme : SchemeDefinition,
    scheme.Checked vocabulary [⟨key% "vocabulary", 1⟩] records ∧
    scheme.naturals.length = 2 ∧ scheme.choices = fullDeployment ∧ scheme.numbers = [] ∧
      scheme.goals.map (·.error) = [fullError, .ratio (.literal 0) (.literal 1)] := by
  obtain ⟨made, accepted, values⟩ := exists_of_valueOf
    (result := readBeside vocabulary ((characters% "module m\n") ++ head ++ full) records)
    (read := fun made => (made.uses, made.vocabulary, made.schemes.map fun scheme =>
      (scheme.naturals.length, scheme.choices, scheme.numbers, scheme.goals.map (·.error))))
    (value := ([⟨key% "vocabulary", 1⟩], vocabulary,
      [(2, fullDeployment, [], [fullError, .ratio (.literal 0) (.literal 1)])]))
    (by kernel_rfl)
  obtain ⟨uses, values⟩ := Prod.mk.inj values
  obtain ⟨same, schemes⟩ := Prod.mk.inj values
  obtain ⟨scheme, only, value⟩ := List.map_eq_singleton_iff.mp schemes
  obtain ⟨naturals, rest⟩ := Prod.mk.inj value
  obtain ⟨deployment, rest⟩ := Prod.mk.inj rest
  obtain ⟨numbers, goals⟩ := Prod.mk.inj rest
  have checked := (checked_of_elaborateWith accepted).schemes scheme
    (only ▸ List.mem_singleton_self _)
  rw [same, uses] at checked
  exact ⟨scheme, checked, naturals, deployment, numbers, goals⟩

/-- So the error of its goal has a value wherever `m + 1` is not zero: it counts the class `queries`
of the line, and no class that the deployment does not have. -/
example : Bound 2 (fullDeployment.counts records ·) fullError := by
  obtain ⟨scheme, checked, naturals, deployment, numbers, goals⟩ := full_checked
  obtain ⟨goal, there, error⟩ := List.mem_map.mp (goals ▸ List.mem_cons_self :
    fullError ∈ scheme.goals.map (·.error))
  have bound := (checked.goals goal there).2.2
  rwa [naturals, deployment, numbers, error] at bound

/-- `said_of_elaborateWith` read at this text: the numbers 32 and 8 of its tree stand in one line of
it, as `digest` and as `slot`. -/
example : ∃ file item, parse ((characters% "module m\n") ++ useLine ++ head ++ full) = .ok file ∧
    .scheme item ∈ file.items ∧ ∃ line ∈ item.deployment.uses,
      line.key.key = key% "openings" ∧ line.settings.map Setting.held =
        [(key% "digest", .inl 32), (key% "slot", .inl 8),
          (key% "hash", .inr key% "sha2-256.mgf1")] := by
  obtain ⟨made, accepted, values⟩ := exists_of_valueOf
    (result := readBeside vocabulary ((characters% "module m\n") ++ head ++ full) records)
    (read := (·.schemes.map (·.choices))) (value := [fullDeployment]) (by kernel_rfl)
  obtain ⟨scheme, only, deployment⟩ := List.map_eq_singleton_iff.mp values
  obtain ⟨file, tree, said, -⟩ := said_of_elaborateWith accepted
  obtain ⟨item, there, says⟩ := said scheme (only ▸ List.mem_singleton_self _)
  exact ⟨file, item, tree, there, line_of_tree says (by simp [deployment, fullDeployment, kind,
    CommitmentUse.use, DeploymentChoices.all, DeploymentChoices.parts, Carrier.transport?])⟩

/-! ### Schemes that are not so

A scheme of a text with one thing changed fails the statement. -/

example : fullDeployment.counts records key% "line.queries" = true ∧
    fullDeployment.counts records key% "openings.leaves" = true ∧
    fullDeployment.counts records key% "line.leaves" = false ∧
    fullDeployment.counts records key% "tree.queries" = false := by
  decide +kernel

theorem counted_of_bound {naturals : Nat} {counted : Key → Prop} {queries : Key} :
    Bound naturals counted (.count queries) → counted queries
  | .count known => known

/-- A goal over a class that the deployment does not count. -/
example : ¬ Bound 2 (fullDeployment.counts records ·) (.count key% "tree.queries") :=
  fun bound => absurd (counted_of_bound bound) (by decide +kernel)

/-- A goal over a third natural, where the scheme has two static naturals and no number, and one
over a difference. -/
example : ¬ Bound 2 (fullDeployment.counts records ·) (.ratio (.parameter 2) (.literal 1))
  | .ratio valued _ => by obtain ⟨_, none⟩ := valued [0, 0] (Nat.le_refl 2); nomatch none

example : ¬ Bound 2 (fullDeployment.counts records ·)
    (.ratio (.sub (.parameter 0) (.literal 1)) (.literal 1))
  | .ratio valued _ => by obtain ⟨_, none⟩ := valued [0, 0] (Nat.le_refl 2); nomatch none

/-- Two goals of one property, and a scheme without a stage. -/
example (scheme : SchemeDefinition) (goal : Goal Resolved) :
    ¬ { scheme with goals := [goal, goal] }.Checked vocabulary [] records :=
  fun checked => by simpa using checked.properties

/-- A commitment to a kind under a key of the protocol's that takes no index. -/
example (scheme : SchemeDefinition) (declared : scheme.kinds = vocabulary.kinds) :
    ¬ { scheme with choices := { fullDeployment with
      commitments :=
        [⟨{ kind key% "openings" with index := .nat }, ⟨key% "tree", 2⟩, [32, 8], []⟩] }
          }.Checked vocabulary [] records :=
  fun checked => absurd (declared ▸ checked.kinds _ (List.mem_singleton_self _))
    (by decide +kernel)

-- These are the kinds of the scheme `Full`.
example : schemes (·.kinds) full = some [vocabulary.kinds] := by kernel_rfl

example (scheme : SchemeDefinition) (protocols : List ProtocolDefinition)
    (relations : List Relation) : ¬ { scheme with stages := [] }.Of protocols relations :=
  fun of => by
    obtain ⟨_, -, -, -, _, -, none⟩ := of.protocol
    nomatch none

/-- The line `openings = tree 2 (digest = 32, slot = 8)`. -/
def line : DeploymentUse where
  key := ⟨⟨1, 1⟩, key% "openings", false⟩
  unit := ⟨⟨⟨1, 1⟩, key% "tree", false⟩, 2⟩
  settings := [⟨⟨⟨1, 1⟩, key% "digest", false⟩, .number 32⟩,
    ⟨⟨⟨1, 1⟩, key% "slot", false⟩, .number 8⟩]

theorem line_says : line.Says records ⟨key% "openings", ⟨key% "tree", 2⟩, [32, 8], []⟩ :=
  ⟨rfl, rfl, records[1], rfl, rfl, .inl rfl, rfl⟩

/-- The two numbers exchanged are another use, and this line does not say it. As a use alone it fits
the record as well as the first. -/
example : ¬ line.Says records ⟨key% "openings", ⟨key% "tree", 2⟩, [8, 32], []⟩ :=
  fun says => absurd (says.eq line_says) (by decide)

/-- Nor does it say a number more than its own. -/
example : ¬ line.Says records ⟨key% "openings", ⟨key% "tree", 2⟩, [32, 8, 99], []⟩ :=
  fun says => absurd (says.eq line_says) (by decide)

/-- The line `openings = tree 2 (digest = 32, slot = 8, hash = "a")`. -/
def named : DeploymentUse :=
  { line with settings := line.settings ++ [⟨⟨⟨1, 1⟩, key% "hash", false⟩, .string [97]⟩] }

theorem named_says :
    named.Says records ⟨key% "openings", ⟨key% "tree", 2⟩, [32, 8], [.named key% "a"]⟩ :=
  ⟨rfl, rfl, records[1], rfl, rfl, .inr rfl, rfl⟩

/-- It does not say a second name: the unit leaves one function open. -/
example : ¬ named.Says records
    ⟨key% "openings", ⟨key% "tree", 2⟩, [32, 8], [.named key% "a", .named key% "b"]⟩ :=
  fun says => absurd (says.eq named_says) (by decide)

example : Fitting [key% "openings"] [⟨key% "tree", 2⟩] records .commitment
    ⟨key% "openings", ⟨key% "tree", 2⟩, [8, 32], []⟩ records[1] :=
  ⟨rfl, fun _ used _ => List.mem_singleton.mp used, rfl, fun _ => List.mem_singleton_self _, rfl,
    .inl rfl⟩

/-- Where the text uses the tree at another version, no use of this one fits. -/
example (use : UnitUse) (tree : use.unit = ⟨key% "tree", 2⟩) (part : UnitPart)
    (record : UnitRecord) :
    ¬ Fitting [key% "openings"] [⟨key% "tree", 1⟩] records part use record := fun fits =>
  absurd ((fits.version _ (List.mem_singleton_self _) (by rw [tree])).trans tree) (by decide)

end QuodTests.Frontend.Schemes
