module

meta import Quod.Store.Tag
meta import QuodTests.Description.Thread

/-!
The raw names below identify positions in fixtures. They are assigned independently of the
items. These tests exercise the linker, including its refusals. The store reader that checks
canonical bytes is a separate obligation.
-/

namespace QuodTests.Store.Resolution

open Quod.Datum

meta section

def name (s : String) : Digest := .of "test" s.toUTF8.data.toList
def words : Vocabulary := ⟨[], [], [], []⟩
def quiet : Interface := ⟨[], []⟩
def root := name "entry"
def source := name "definition"
def other := name "other"
def scheme : Scheme Digest := ⟨root, root, none, [], []⟩

def constant (value : Bool) : Def where
  vocabulary := words
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [], .bool, quiet⟩
  body := .mk [.compute .bool (.boolean value)] 0

def use (code : Digest) (slots packages protocols : List Filler := []) : Item :=
  .linked ⟨code, 0, [], [], slots, packages, protocols⟩

def single (code : Def) : Store :=
  ⟨[(root, use source), (source, .definition code)]⟩

def clean := single (constant true)

/-- Every negative case must fail at the named rule and give neither code nor a tag. -/
def refuses (store : Store) (error : LinkError) (v : Vocabulary := words) : Bool :=
  match store.link v root with
  | .ok _ => false
  | .error why =>
    why == error && (store.resolve v root).isNone && (scheme.tag store v).isNone

#guard (clean.find source).isSome && (clean.resolve words root).isSome
#guard (scheme.tag clean words).isSome
#guard refuses ⟨[]⟩ (.graph (.missing root))
#guard refuses ⟨[(root, use source)]⟩ (.graph (.missing source))
#guard refuses ⟨[(root, .definition (constant true))]⟩ (.wrongKind root .definition)
-- An open description is checked when the walk leaves it. It cannot fill the
-- definition entry of a verifier, even when its vocabulary is available.
def openProtocol : Store := ⟨[(root, .description QuodTests.Description.Thread.schnorr)]⟩

#guard refuses openProtocol (.undeclared root)
#guard refuses openProtocol (.wrongKind root .definition)
  QuodTests.Description.Thread.schnorr.vocabulary

def duplicate : Store := ⟨(source, .definition (constant false)) :: clean.items⟩

#guard (duplicate.find source).isNone && (duplicate.reach root).isNone
#guard refuses duplicate (.graph (.duplicate source))
#guard refuses ⟨duplicate.items.reverse⟩ (.graph (.duplicate source))
#guard refuses ⟨(root, use source) :: clean.items⟩ (.graph (.duplicate root))
#guard refuses ⟨(source, .definition (constant true)) :: clean.items⟩ (.graph (.duplicate source))

-- Only the rooted component matters. Even a conflict or cycle elsewhere is irrelevant.
def disconnected : Store :=
  ⟨(other, use other) :: (other, use root) :: (name "cycle", use (name "cycle")) :: clean.items⟩

#guard disconnected.reach root == clean.reach root
#guard (disconnected.resolve words root).isSome
#guard scheme.tag disconnected words == scheme.tag clean words

-- An extra edge to a called description cannot be silently discarded from a definition.
def extra : Store :=
  ⟨[(root, use source [] [] [⟨other, []⟩]), (source, .definition (constant true))]⟩

#guard refuses extra (.graph (.missing other))
#guard refuses ⟨(other, .definition (constant false)) :: extra.items⟩ (.protocols root)

def parent : Def := { constant true with slots := [(constant true).signature] }

def cycle : Store :=
  ⟨[(root, use source [⟨other, []⟩]), (source, .definition parent),
    (other, use source [⟨root, []⟩])]⟩

#guard cycle.reach root == some [root, source, other]
#guard refuses cycle (.cycle root)

-- A back edge need not be the last edge. The raw walk must still visit its siblings.
def afterCycle : Store :=
  ⟨[(root, use source [⟨root, []⟩, ⟨other, []⟩]), (source, .definition parent)]⟩

#guard refuses afterCycle (.graph (.missing other))
#guard refuses ⟨afterCycle.items ++ [(other, use root), (other, use root)]⟩
  (.graph (.duplicate other))
#guard (Store.mk (afterCycle.items ++ [(other, use root)])).reach root == some [root, source, other]
#guard refuses ⟨[(root, use source [⟨root, []⟩]), (source, .definition parent)]⟩ (.cycle root)
#guard refuses ⟨(name "second", use source) :: (root, use (name "second")) ::
  [(source, .definition (constant true))]⟩ (.wrongKind (name "second") .openCode)
#guard refuses (single parent) (.bindings root)
#guard refuses (single { constant true with body := .mk [] 0 }) (.code source (.scope "result"))
#guard refuses clean (.vocabulary (.order "types"))
  { words with types := [⟨key% "bit", false⟩, ⟨key% "bit", false⟩] }

/-! ## The mode and vocabulary of the entire dependency graph -/

def theory : Vocabulary :=
  ⟨[], [⟨key% "predicate", ⟨0, []⟩, [], .bool, false, true⟩], [], []⟩

def predicate : Def :=
  { constant true with
    vocabulary := theory
    body := .mk [.compute .bool (.function key% "predicate" ⟨[], []⟩ [])] 0 }

def indirect : Store :=
  ⟨[(root, use source [⟨other, []⟩]), (source, .definition parent),
    (other, use (name "predicate")), (name "predicate", .definition predicate)]⟩

#guard refuses indirect (.undeclared (name "predicate"))
#guard refuses indirect (.code (name "predicate") (.role "statement only")) theory
#guard (indirect.resolve theory root true).isSome

/-! ## What an interface is bound to -/

def asked : OperationKey := .declared key% "asked"

/-- A definition that leaves what it asks to a parameter of its interface, at a binding. -/
def bound (keys : List OperationKey) : Store :=
  ⟨[(root, .linked ⟨source, 0, [], [keys], [], [], []⟩),
    (source, .definition { constant true with
      interfaces := [.any], signature := ⟨0, [], .bool, ⟨[], [.direct 0]⟩⟩ })]⟩

-- The vocabulary of the link declares each operation that a parameter is bound to.
#guard refuses (bound [asked]) (.bindings root)
#guard refuses (bound [Core.sample.key, asked]) (.bindings root)
#guard ((bound [asked]).resolve
  { words with operations := [⟨asked, ⟨0, []⟩, [], .bool⟩] } root).isSome
#guard ((bound [Core.sample.key]).resolve words root).isSome

/-! ## Edge order and sharing -/

def leaf (value : Bool) : Def :=
  { constant value with signature := ⟨1, [], .bool, quiet⟩ }

def both : Def :=
  { parent with
    slots := [(constant true).signature, (constant true).signature]
    body := .mk [.call .bool 0 [] [], .call .bool 1 [] []] 0 }

def pair (slots : List Filler) : Store :=
  ⟨[(root, use source slots), (source, .definition both),
    (name "left", use (name "true")), (name "true", .definition (leaf true)),
    (name "right", use (name "false")), (name "false", .definition (leaf false))]⟩

def left (n : Nat) : Filler := ⟨name "left", [.literal n]⟩
def right (n : Nat) : Filler := ⟨name "right", [.literal n]⟩

def slot (entry : Resolved × List Size) : Option (Bool × Nat) := do
  let .mk code .. := entry.1
  let .mk [.compute .bool (.boolean value)] 0 := code.body | none
  let [arg] := entry.2 | none
  return (value, ← arg.literal?)

def entries (store : Store) : Option (List (Bool × Nat)) := do
  let .mk _ _ _ _ slots _ ← store.resolve words root
  slots.mapM slot

-- The same child occurs twice with different leading naturals. Its name occurs once.
#guard entries (pair [left 3, left 5]) == some [(true, 3), (true, 5)]
#guard (pair [left 3, left 5]).reach root ==
  some [root, source, name "left", name "true"]
#guard entries (pair [right 5, left 3]) == some [(false, 5), (true, 3)]
#guard entries (pair [left 3, right 5]) == some [(true, 3), (false, 5)]
#guard scheme.tag (pair [left 3, right 5]) words != scheme.tag (pair [right 5, left 3]) words
-- A second use at the wrong arity, or at an argument outside the parent, still fails.
#guard refuses (pair [left 3, ⟨name "left", []⟩]) (.bindings root)
#guard refuses (pair [left 3, ⟨name "left", [.literal 0, .literal 1]⟩]) (.bindings root)
#guard refuses (pair [left 3, ⟨name "left", [.parameter 0]⟩]) (.bindings root)
#guard refuses (pair [left 3, ⟨name "true", []⟩]) (.wrongKind (name "true") .definition)

/-- Repeated doubling. The opened tree has more than a billion occurrences at depth 30.
Linking checks only the stored nodes and their edges. -/
def doubled (depth : Nat) : Store :=
  let bottom := name "bottom"
  let branch := name "branch"
  let level := fun (i : Nat) => name ("level" ++ toString i)
  let nodes := (List.range depth).map fun i =>
    let child : Filler := ⟨level i, []⟩
    (level (i + 1), use branch [child, child])
  ⟨(level 0, use bottom) :: (bottom, .definition (constant true)) ::
    (branch, .definition both) :: nodes⟩

#guard match (doubled 30).link words (name "level30") with
  | .ok result => result.reached.length == 33 && result.code.signature.naturals == 0
  | .error _ => false

/-! ## Packages use the same discipline -/

def provider : Package where
  vocabulary := words
  families := []
  interfaces := []
  slots := [(constant true).signature]
  packages := []
  naturals := 0
  parameters := []
  state := .bool
  uses := quiet
  operations := []

def hosting : Def := { parent with packages := [provider.signature] }

def providerName := name "provider"
def providerCode := name "provider body"

def installed (package : Package := provider) (via : Item := use providerCode [⟨other, []⟩])
    (direct : Filler := ⟨other, []⟩) (handler : Filler := ⟨providerName, []⟩) : Store :=
  ⟨[(root, use source [direct] [handler]), (source, .definition hosting),
    (providerName, via), (providerCode, .package package),
    (other, use (name "shared")), (name "shared", .definition (constant false))]⟩

-- A package and its caller share a definition. The second visit is to a finished child.
#guard (installed provider).reach root ==
  some [root, source, other, name "shared", providerName, providerCode]
#guard match (installed provider).resolve words root with
  | some (.mk _ _ _ _ [_] [(.mk _ _ _ _ [_] [], [])]) => true
  | _ => false
#guard refuses (installed (handler := ⟨other, []⟩)) (.wrongKind other .package)
#guard refuses (installed (direct := ⟨providerName, []⟩)) (.wrongKind providerName .definition)
#guard refuses (installed (handler := ⟨providerName, [.literal 0]⟩)) (.bindings root)
#guard refuses (installed { provider with state := .nat }) (.bindings root)
#guard refuses (installed { provider with state := .bounded (.parameter 0) })
  (.code providerCode (.scope "signature"))
#guard refuses (installed (via := use providerCode)) (.bindings providerName)
#guard refuses (installed (via := use providerCode [⟨root, []⟩])) (.cycle root)
#guard refuses (installed (via := use providerCode [⟨other, []⟩] [] [⟨root, []⟩]))
  (.protocols providerName)
#guard refuses (installed { provider with vocabulary := theory }) (.undeclared providerCode)

/-! ## Why the bytes must also be checked -/

-- The bytes that are hashed: the version, then the count of the names reached and their
-- digests, then the count of the naturals and their bytes.
#guard verifierBytes [] [300] == [Bytes.version.toUInt8, 0, 1, 172, 2]
#guard verifierBytes [root] [] == [Bytes.version.toUInt8, 1] ++ root.write ++ [0]

-- Distinguish ordering, variable-length naturals and an empty argument list.
#guard verifierBytes [root, source] [127, 128] != verifierBytes [source, root] [127, 128]
#guard verifierBytes [root, source] [127, 128] != verifierBytes [root, source] [128, 127]
#guard verifierBytes [root] [] != verifierBytes [root] [0]

-- In two *different* raw stores these fixture names can still denote different code. The
-- same names yield the same tag. Authenticating each name belongs to the store reader.
#guard (single (constant false) |>.resolve words root).isSome
#guard scheme.tag (single (constant false)) words == scheme.tag clean words

end

end QuodTests.Store.Resolution
