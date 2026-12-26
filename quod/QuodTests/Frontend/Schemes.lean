module

public import Quod.Frontend.File
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of schemes in a text

What a scheme gives is compared with data that is written by hand: the choices of its deployment,
and its goals with their bounds. Then each rule on schemes has a text that breaks it, with the place
at which it is refused. The records of units are written here, and so is the vocabulary, which has
two kinds of oracle messages. What a text reads of a record is its name, its part, what it leaves
open, its settings and its classes.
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

/-- A protocol with two static naturals, and a relation of it. -/
abbrev head : List Nat := characters% "
protocol Ask<n: nat, m: nat> roles(P, public V)(claim: bool @all, x: index<n + 1> @P):
    a <- send x to V
    c <- draw index<m + 1> from V to P
    guard @V claim

relation Known of Ask: claim
"

/-- What the schemes of a module with these lines after the head are, seen through a function. -/
def schemes {α : Type} (read : SchemeDefinition → α) (text : List Nat) : Option (List α) :=
  valueOf (·.schemes.map read)
    (elaborate vocabulary ((characters% "module m\n") ++ head ++ text) records)

/-! ## What a scheme gives -/

abbrev full : List Nat := characters% "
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

/-- The transport is in the carrier, the tree is a commitment, and the unit of the protocol stands
by itself. -/
example : schemes (·.deployment) full = some [{
    format := 1
    carrier := .line [2, 32, 97]
      ⟨key% "line", ⟨key% "transport", 1⟩, [16], [.named key% "other"]⟩
    commitments := [
      ⟨key% "openings", ⟨key% "tree", 2⟩, [32, 8], [.named key% "sha2-256.mgf1"]⟩]
    uses := [⟨key% "entries", ⟨key% "entries", 1⟩, [], []⟩] }] := by
  kernel_rfl

example : schemes (·.goals) full = some [[
    { property := Property.soundness
      construction := none
      error := .mul (.add (.count key% "line.queries") (.ratio (.parameter 0) (.literal 1)))
        (.mul (.ratio (.literal 17) (.literal 16))
          (.ratio (.literal 1) (.add (.parameter 1) (.literal 1)))) },
    { property := Property.completeness
      construction := none
      error := .ratio (.literal 0) (.literal 1) }]] := by
  kernel_rfl

/-- A scheme holds the protocol and the relation that it names, in hand. -/
example : schemes (fun made => (made.stages.map some, some made.relation)) full =
    valueOf (fun made => List.zip (made.protocols.map ([·.linked]))
      (made.relations.map (·.definition.linked)))
      (elaborate vocabulary ((characters% "module m\n") ++ head)) := by
  kernel_rfl

/-- The lines of a scheme before what follows `deployment =`. -/
abbrev plain : List Nat := characters% "
scheme S of Ask:
    relation = Known
    deployment = "

-- The other carriers, a scheme without a goal, and a unit without its implementation.
example : schemes (fun made => (made.deployment, made.goals.length))
      (plain ++ characters% "transcript(format = 0)") =
    some [(⟨0, .transcript, [], []⟩, 0)] := by kernel_rfl

example : schemes (·.deployment) (plain ++ characters% "channel(format = 2):
        a = entries 2 (length = 7)") =
    some [⟨2, .channel, [], [⟨key% "a", ⟨key% "entries", 2⟩, [7], []⟩]⟩] := by kernel_rfl

example : schemes (·.deployment.all.map fun use => (use.arguments, use.implementations))
      (plain ++ characters% "line(purpose = \"\", format = 0):
        a = transport 1 (slot = 1)
        roots = tree 2 (digest = 2, slot = 3)") =
    some [[([1], []), ([2, 3], [])]] := by kernel_rfl

-- One unit under two keys, and a unit that leaves two functions open.
example : schemes (·.deployment.uses) (plain ++ characters% "transcript(format = 0):
        b = entries 1
        c = pair 1 (hash = \"one\", hash = \"two\")
        a = entries 1") =
    some [[⟨key% "a", ⟨key% "entries", 1⟩, [], []⟩, ⟨key% "b", ⟨key% "entries", 1⟩, [], []⟩,
      ⟨key% "c", ⟨key% "pair", 1⟩, [], [.named key% "one", .named key% "two"]⟩]] := by
  kernel_rfl

-- The commitments and the units of the protocol stand in the order of their keys, a shorter one
-- first, whatever the order of the lines.
example : schemes (fun made => (made.deployment.commitments.map (·.key),
      made.deployment.uses.map (·.key))) (plain ++ characters% "transcript(format = 0):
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

-- Classes of queries, of the transport and of another use.
example : error (characters% "2 * line::queries / n + openings::leaves") = some [[.add
    (.mul (.mul (.ratio (.literal 2) (.literal 1)) queries) (.ratio (.literal 1) (.parameter 0)))
    (.count key% "openings.leaves")]] := by kernel_rfl

/-! ## Schemes that are refused -/

/-- Whether a module with these lines after the head is refused where the mark stands. -/
def refused (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refusedIn (elaborate vocabulary · records) stage rule (head ++ marked)

/-! ### The protocol and the relation -/

example : refused .name .used (characters% "scheme ¶Known of Ask:
    relation = Known
    deployment = transcript(format = 0)") := by kernel_rfl

-- The name of a scheme is taken after it.
example : refused .name .used (plain ++ characters% "transcript(format = 0)
type ¶S = bool") := by kernel_rfl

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
    (head ++ plain ++ characters% "transcript(format = 0):
        a = ¶entries 1") := by kernel_rfl

-- A text without records has no unit to deploy.
example : refusedIn (elaborateWith []) .name (.unknown .unit)
    (head ++ plain ++ characters% "transcript(format = 0):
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

-- A commitment is used under the key of a kind, and a unit of the protocol under any key.
example : refusedUse .name (.unknown .kind)
    (characters% "¶root = tree 2 (digest = 1, slot = 1)") := by kernel_rfl

example : refusedIn (elaborateWith [] · records) .name (.unknown .kind)
    (head ++ plain ++ characters% "transcript(format = 0):
        ¶roots = tree 2 (digest = 1, slot = 1)") := by kernel_rfl

/-! ### The goals -/

example : refusedDeployment .scheme .property (characters% "transcript(format = 0)
    goal ¶knowledge <= 0") := by kernel_rfl

/-- The same for the bound of a goal, where the deployment has a line and a tree. -/
def refusedBound (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refused stage rule (goal ++ marked)

-- A class is one that a unit of the deployment counts, under the key of its use.
example : refusedBound .name (.unknown .queries) (characters% "1 / 2 + ¶line::leaves") := by
  kernel_rfl

example : refusedBound .name (.unknown .queries) (characters% "¶tree::queries") := by kernel_rfl

example : refusedBound .name (.unknown .queries) (characters% "¶transport::queries") := by
  kernel_rfl

example : refusedBound .name (.unknown .natural) (characters% "n + ¶k") := by kernel_rfl

-- The names of the ports are of no natural.
example : refusedBound .name (.unknown .natural) (characters% "¶claim") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "n ¶- 1") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "line::queries ¶^ 2") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "2 ¶^ line::queries") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "n ¶== m") := by kernel_rfl

example : refusedBound .scheme .bound (characters% "1 + ¶(n, m)") := by kernel_rfl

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
theorem transport_fits {units : List TextUnit} {text : List Nat} {made : Module}
    (accepted : elaborateWith units text records = .ok made) {scheme : SchemeDefinition}
    (found : scheme ∈ made.schemes) {purpose : List UInt8} {use : UnitUse}
    (line : scheme.deployment.carrier = .line purpose use) :
    ∃ record, UnitRecord.find? records use.unit = some record ∧ record.part = .transport ∧
      use.arguments.length = record.settings.length := by
  obtain ⟨record, fits⟩ := ((checked_of_elaborateWith accepted).schemes scheme found).uses
    .transport use (by simp [DeploymentChoices.parts, line, Carrier.transport?])
  exact ⟨record, fits.found, fits.part, fits.arguments⟩

end QuodTests.Frontend.Schemes
