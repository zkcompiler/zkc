import Zkc.Frontend.Driver.Checks
import Zkc.Frontend.Driver.Files
import Zkc.Frontend.Written.Root
import Zkc.Tests.Frontend.SyntaxHarness
import Zkc.Tests.Frontend.Fixtures

/-!
# The deployment of a scheme of the source

What the frontend makes of a `scheme`, through the whole pipeline (the phase `schemes`):

- Every scheme of `examples/` has the outcome that is stated here: deployed, with how many
  values its proof holds and how many messages and coins its transcript absorbs and derives,
  as the core's resolution of the frontend's declaration gives them; interactive; or waiting,
  with its reason. The phase refuses nothing in the examples.
- The declaration of one scheme names exactly the members stated here, each under its slot.
- The stored program of every scheme that is deployed or interactive, of the examples and of
  the rows, has no arithmetic of naturals on written numbers: a static sum, product or power
  is a number in it.
- The stored program of each scheme of the examples that is deployed or interactive has the
  size recorded here, in operations, blocks and loops.
- The tags that begin the inputs of a hash in the standard library (`zkc::domains`) differ: a
  member of the hash chain, a leaf of a tree and a node of a tree.
- The operation is one: asked of a state that ran no phase after the instances
  (`Written.sourceState`), it answers what the phase reports.
- A draw of every kind that a suite decodes (its challenge field and `nonzero` of it, an index,
  a Boolean, the suite's unit and a sized collection of it, a tuple and a sized collection of
  them) deploys, with a `squeeze` at each coin's reach.
- A scheme that breaks a rule of the language is refused by that rule, in the source's words,
  before the core is asked: a draw that no suite decodes (SC5), an input of the verifier alone
  (SC4), each case of the roles from the flows (SC3), a line that a construction does not
  admit, a line written twice, a role of an `offline` or `ideal` line that is no role, a
  layout that is no layout (SC5). These rules are refused whatever the scheme waits for; the
  rule on draws is, under a suite in source (under a suite of the catalogue its unit is not
  written, and the scheme waits). A suite one of whose members is refused is no suite of a
  deployed scheme. A suite with a member that can stop, and
  one that bounds its draws by zero, are refused where the module is formed (SP9, SP4).
- Against the language's conformance tables, which were written apart from this checker: no
  block that expects acceptance is refused by the phase, every refusal of the phase is by a
  rule that its block names, and the blocks that expect SC3, SC4 or SC5 and are not refused
  are those listed, each waiting for a line or a suite that is not constructed.
- A scheme that needs a part that is not built waits and logs nothing: a suite of the
  catalogue, `construction authored`, an offline or an ideal role under `derived`, the lines
  `context`, `grind`, `samples` and a `layout` line with `carry`, a private input of the
  verifier, a type with no leaf. (A scheme with `retry`, `commit` or `pin` has no row for its
  line: its protocol waits first, as those of the examples do.) A rule that reads no member is refused
  whatever the suite is.
- Two schemes of one protocol have each its declaration's key and its session's bytes.
-/

namespace Zkc.Tests.Frontend.SchemeDeployment
open Zkc.Frontend

/-- What a row expects of a scheme. -/
inductive Expected where
  /-- Deployed: the values that the proof holds, the messages that the transcript absorbs, the
  coins that it derives, and the counts at which it has a `squeeze`. -/
  | deployed (held absorbed derived squeezes : Nat)
  | interactive
  /-- Waiting, with a reason that has this text. -/
  | waiting (reason : String)
  /-- Refused. -/
  | refused

private def has (text part : String) : Bool := (text.splitOn part).length > 1

/-- Whether an outcome is the expected one; what it is otherwise. -/
def Expected.meets (expected : Expected) (outcome : SchemeOutcome) : Except String Unit :=
  match expected, outcome with
  | .deployed held absorbed derived squeezes, .deployed _ _ lines _ =>
    let found := match lines.derived with
      | some transcript =>
        (lines.written.length, transcript.absorbed.length, transcript.derived.length,
          transcript.squeezes.length)
      | none => (lines.written.length, 0, 0, 0)
    if found == (held, absorbed, derived, squeezes) then .ok ()
    else .error s!"deployed with (held, absorbed, derived, squeezes) = {found}, expected {(held, absorbed, derived, squeezes)}"
  | .interactive, .interactive .. => .ok ()
  | .waiting reason, .waiting found =>
    if has found reason then .ok () else .error s!"waits for `{found}`, expected a reason with `{reason}`"
  | .refused, .refused => .ok ()
  | _, found => .error s!"is `{found.describe}`"

/-- What an operation of a function is to the count of arithmetic on written numbers. -/
private inductive Shape where
  | number | arithmetic | other

private def shapeOf {V : Core.Vocabulary} : Core.LocalRaw V → Shape
  | .literal .. => .number
  | .owned name _ _ =>
    if name matches .natAdd | .natSub | .natMul | .natDiv | .natRem | .natPow then .arithmetic else .other
  | _ => .other

/-- The arithmetic of naturals under the instructions of a body whose operands are all numbers
written in the stored program, or the results of such arithmetic: the names that stand for a
written number so far, and the count. -/
private partial def writtenArithmetic {Op Who : Type} (shape : Op → Shape) :
    List (Core.Instruction Op Who) → StateM (Std.HashSet Core.Name × Nat) Unit
  | [] => pure ()
  | instruction :: rest => do
    match instruction with
    | .op _ [result] operation operands =>
      match shape operation with
      | .number => modify fun (known, count) => (known.insert result, count)
      | .arithmetic =>
        modify fun (known, count) =>
          if operands.all known.contains then (known.insert result, count + 1) else (known, count)
      | .other => pure ()
    | .op .. | .guard .. => pure ()
    | .choose _ _ _ _ (.mk _ yes _) (.mk _ no _) =>
      writtenArithmetic shape yes
      writtenArithmetic shape no
    | .cases _ _ _ _ arms => for (.mk _ body _) in arms do writtenArithmetic shape body
    | .loop _ _ _ _ _ (.mk _ body _) | .block _ _ _ (.mk _ body _)
    | .attempt _ _ _ (.mk _ body _) => writtenArithmetic shape body
    writtenArithmetic shape rest

/-- The count of arithmetic on written numbers in the definitions of a package: a static sum,
product or power is a number in the stored program, so the count is zero. -/
def staticArithmetic (package : CheckedPackage) : Nat :=
  package.named.definitions.foldl (init := 0) fun count definition =>
    let found : StateM (Std.HashSet Core.Name × Nat) Unit := match definition with
      | .fn _ _ _ _ _ (.mk _ body _) _ => writtenArithmetic shapeOf body
      | .protocol _ _ _ _ (.mk _ body _) =>
        writtenArithmetic (fun | .compute _ operation => shapeOf operation | _ => .other) body
    count + (found.run ({}, 0)).2.2

/-- The operations, the blocks and the loops under the instructions of a body. -/
private partial def sizeOf {Op Who : Type} : List (Core.Instruction Op Who) → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | instruction :: rest =>
    let add (a b : Nat × Nat × Nat) : Nat × Nat × Nat := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
    let here : Nat × Nat × Nat := match instruction with
      | .op .. => (1, 0, 0)
      | .guard .. => (0, 0, 0)
      | .choose _ _ _ _ (.mk _ yes _) (.mk _ no _) => add (sizeOf yes) (sizeOf no)
      | .cases _ _ _ _ arms => arms.foldl (fun found (.mk _ body _) => add found (sizeOf body)) (0, 0, 0)
      | .loop _ _ _ _ _ (.mk _ body _) => add (0, 0, 1) (sizeOf body)
      | .block _ _ _ (.mk _ body _) => add (0, 1, 0) (sizeOf body)
      | .attempt _ _ _ (.mk _ body _) => sizeOf body
    add here (sizeOf rest)

/-- The size of the stored program of a package: its operations, its blocks and its loops, over
all its definitions. -/
def storedSize (package : CheckedPackage) : Nat × Nat × Nat :=
  package.named.definitions.foldl (init := (0, 0, 0)) fun (operations, blocks, loops) definition =>
    let (a, b, c) := match definition with
      | .fn _ _ _ _ _ (.mk _ body _) _ => sizeOf body
      | .protocol _ _ _ _ (.mk _ body _) => sizeOf body
    (operations + a, blocks + b, loops + c)

/-- The sizes of the stored programs of the examples' schemes: operations, blocks, loops. A
change of the emitter or of a library that a scheme links changes them, and is seen here. -/
def sizes : List (String × String × (Nat × Nat × Nat)) := [
  ("chaum_pedersen.zkc", "SameLogProof", (159, 0, 9)),
  ("schnorr_example.zkc", "Proof", (152, 0, 9)),
  ("sumcheck_example.zkc", "Proof", (520, 20, 9)),
  ("inner_product.zkc", "InnerProduct8", (374, 3, 9)),
  ("inner_product.zkc", "InnerProductOnce8", (393, 3, 19)),
  ("variants_example.zkc", "OrProof", (193, 0, 9)),
  ("mixed_rounds.zkc", "Checked", (145, 6, 0)),
  ("fragments.zkc", "Dealt", (16, 0, 1))]

/-- A source through the whole pipeline, with the modules that it uses from the examples and
the libraries of a project. -/
def compile (project : System.FilePath) (entry : SourceInput) : IO Driver.Session := do
  let assembly ← Driver.assembleFiles entry
    [project / "examples", project / "libraries", project / "examples/support"]
  return (Driver.Session.start (inputNames := #[entry.name])).runAll (Driver.pipeline assembly)

/-- The refusals of the phase of schemes, each as its rule and its text. -/
def schemeRefusals (session : Driver.Session) : Array (String × String) :=
  (session.refusalsOf #["schemes"]).map fun refusal => (refusal.rule, refusal.message)

/-- The schemes of a compiled source have the expected outcomes, each named. -/
def expectSchemes (title : String) (session : Driver.Session)
    (expected : List (String × Expected)) : TestM Unit := do
  let reports := session.state.results.schemeReports
  expectTrue (reports.size == expected.length)
    s!"{title}: {reports.size} schemes reported ({reports.toList.map (·.name)}), expected {expected.length}"
  for (name, outcome) in expected do
    match reports.find? (·.name == name) with
    | none => failure s!"{title}: no report of scheme `{name}`"
    | some report =>
      match outcome.meets report.outcome with
      | .ok () => pass
      | .error why => failure s!"{title}: scheme `{name}` {why}"
      match report.outcome with
      | .deployed package .. | .interactive package _ =>
        expectTrue (staticArithmetic package == 0)
          s!"{title}: the stored program of scheme `{name}` has {staticArithmetic package} operations of arithmetic on written numbers"
      | _ => pass

/-- The schemes of the examples, by file. A file that the names or the instances already
refuse for another reason is not here. -/
def examples : List (String × List (String × Expected)) := [
  ("chaum_pedersen.zkc", [("SameLogProof", .deployed 2 1 1 1)]),
  ("schnorr_example.zkc", [
    ("Proof", .deployed 2 1 1 1),
    ("Signature", .waiting "its `context` line")]),
  ("sumcheck_example.zkc", [("Proof", .deployed 10 10 10 1)]),
  ("inner_product.zkc", [
    ("InnerProduct8", .deployed 8 6 3 1),
    ("InnerProductOnce8", .deployed 8 6 3 1)]),
  ("variants_example.zkc", [
    ("OrProof", .deployed 2 1 1 1),
    ("Lookup", .waiting "its suite `Merlin3Bls12381`")]),
  ("gkr_example.zkc", [
    ("Proof", .waiting "the statement, which holds a value of the type `Circuit<Fr, 4, 2>`, a type of the project: no layout has a leaf")]),
  ("mixed_rounds.zkc", [("Checked", .interactive)]),
  ("fragments.zkc", [("Dealt", .interactive)]),
  ("fri_example.zkc", [
    ("FriTest", .waiting "its `grind` line"),
    ("FriScalar", .deployed 31 15 16 2)]),
  ("product_check_example.zkc", [("Opening", .waiting "its protocol, which waits for")])]

/-- A source of one module with the protocols and schemes of a row. -/
private def moduleOf (body : String) : String :=
  "module deployment_rows\n\n" ++
  "use zkc::construction::{Suite}\n" ++
  "use zkc::curves::bls12_381::{Fr, G1}\n" ++
  "use zkc::hash::{Hash, Keccak256}\n" ++
  "use zkc::layout::{canonical}\n" ++
  "use zkc::option::{Option}\n" ++
  "use zkc::suites::{HashChain, Merlin3Bls12381}\n\n" ++ body

private def derived : String := "    construction derived(HashChain<Keccak256, Fr>)\n"

/-- A protocol of one message, one coin of a type and a response. -/
private def oneCoin (name coin : String) : String :=
  s!"protocol {name} roles(P, V)(x: Fr @(P, V)):\n" ++
  "    a <- send x to V\n" ++
  s!"    c <- draw {coin} from V to P\n" ++
  "    z <- send x to V\n" ++
  "    guard @V z == a\n\n"

/-- A suite in source like the library's hash chain, with one member or one natural written
otherwise. -/
private def suiteWith (name absorb challengeDraws : String) : String :=
  s!"module {name}: Suite:\n" ++
  "    module Units = canonical\n" ++
  "    type State = [byte; 32]\n" ++
  "    type Challenge = Fr\n" ++
  "    nat ChallengeUnits = 48\n" ++
  "    nat PositionUnits = 16\n" ++
  s!"    nat ChallengeDraws = {challengeDraws}\n" ++
  "    nat PositionDraws = 1\n\n" ++
  "    def start(identity): Keccak256::hash(identity)\n\n" ++
  absorb ++
  "    def squeeze(state):\n" ++
  "        (Keccak256::hash(state ++ [2]), [Keccak256::hash(state ++ [1])[i % 32] for i in 0..n])\n\n" ++
  "    def challenge(units): Some(Fr::from_nat(∑ i ∈ 0..48, units[i] * 256^i))\n\n" ++
  "    def position(units): Some((∑ i ∈ 0..16, units[i] * 256^i) % n)\n\n" ++
  "    spec def challenge_distance(): 0\n\n" ++
  "    spec def position_distance(): 0\n\n"

private def plainAbsorb : String :=
  "    def absorb(state, units): Keccak256::hash(state ++ [0] ++ units)\n\n"

private def guardedAbsorb : String :=
  "    def absorb(state, units):\n" ++
  "        guard length(units) < 1000\n" ++
  "        return Keccak256::hash(state ++ [0] ++ units)\n\n"

/-- A row over a source written here: the schemes' outcomes, and the refusals of the phase of
schemes, each by its rule and a text that its message has. `anywhere` is a rule and a text of
a refusal that any phase gives. -/
structure Row where
  title : String
  source : String
  schemes : List (String × Expected)
  refusals : List (String × String) := []
  anywhere : Option (String × String) := none
  /-- For a scheme that deploys: the reaches that its record has a `squeeze` at. -/
  reaches : List (String × List Nat) := []
  /-- For a scheme with a package: the `commit`, `opening` and `check` requests that the
  protocols of its package have, counted as they are written. -/
  requests : List (String × Nat × Nat × Nat) := []

/-- The requests under an instruction of a protocol body, each by the place of its key among
the three of a kind of oracle: `commit`, `opening`, `check`. -/
private partial def requestsOf {V : Core.Vocabulary} :
    Core.Instruction (Core.ProtocolRaw V) (List Core.Role) → List Nat
  | .op _ _ (.event (.given (.request key) _ _) _) _ => [key.number % 3]
  | .op .. | .guard .. => []
  | .choose _ _ _ _ (.mk _ yes _) (.mk _ no _) => (yes ++ no).flatMap requestsOf
  | .cases _ _ _ _ arms => arms.flatMap fun (.mk _ body _) => body.flatMap requestsOf
  | .loop _ _ _ _ _ (.mk _ body _) | .block _ _ _ (.mk _ body _)
  | .attempt _ _ _ (.mk _ body _) => body.flatMap requestsOf

/-- The counts of the three requests in the protocols of the package of a scheme. -/
def requestCounts : SchemeOutcome → Option (Nat × Nat × Nat)
  | .interactive package _ | .deployed package .. =>
    let found := package.named.definitions.flatMap fun
      | .protocol _ _ _ _ (.mk _ body _) => body.flatMap requestsOf
      | _ => []
    some (found.count 0, found.count 1, found.count 2)
  | _ => none

/-- The uses of a row with a commitment scheme. -/
private def commitments : String :=
  "use zkc::commitment::{Commitment}\nuse zkc::hash::{Sha256}\nuse zkc::merkle::{FieldTree, Tree}\n"

/-- A table of eight rows sent as an oracle and queried at two rows that the verifier draws. -/
private def spot : String :=
  "protocol Spot roles(P, V)(values: [Fr; 8] @P, expected: Fr @(P, V)):\n" ++
  "    h <- send values to V as oracle<table<Fr, 8>>\n" ++
  "    i <- draw index<8> from V to P\n" ++
  "    j <- draw index<8> from V to P\n" ++
  "    rows <- query h at [i, j]\n" ++
  "    guard @V rows[0] == expected\n"

/-- A commitment scheme in source whose digest is the table itself, with a type of its keys
and a type of its blinding. -/
private def wholeTable (name key blinding : String) : String :=
  s!"module {name}: Commitment<table<Fr, 8>>:\n" ++
  s!"    type ProverKey = {key}\n" ++
  s!"    type VerifierKey = {key}\n" ++
  s!"    type Blinding = {blinding}\n" ++
  "    type Digest = [Fr; 8]\n" ++
  "    type State = ()\n" ++
  "    type Proof<n: nat> = ()\n" ++
  "    spec def paired(prover_key, verifier_key): true\n" ++
  "    def commit(key, data, blinding): (data, ())\n" ++
  "    def opening(key, state, positions): ()\n" ++
  "    def check(key, digest, positions, rows, proof): ∀ q ∈ 0..n, digest[positions[q]] == rows[q]\n"

private def oracles : String := "use zkc::oracle::{Oracle, Pending, table}

"

/-- A function whose bounds hold when the tags of `zkc::domains` are in the order `order` and
below 256: no two of them are equal. -/
private def tagsApart (order : List String) : String :=
  "module tags_apart

" ++
  "use zkc::domains::{ChainAbsorb, ChainBlock, ChainNext, ChainStart, TreeLeaf, TreeNode}

" ++
  "pub def apart() -> nat where (
    " ++
  ", ".intercalate ((order.zip (order.drop 1 ++ ["256"])).map fun (low, high) => s!"{low} + 1 <= {high}") ++
  "
):
    0
"

def rows : List Row := [
  { title := "the tags of the hash's inputs differ: the chain's members, a tree's leaf and its node"
    source := tagsApart ["ChainStart", "ChainAbsorb", "ChainBlock", "ChainNext", "TreeLeaf", "TreeNode"]
    schemes := [] },
  { title := "the same bounds on two tags exchanged are refused, as a control"
    source := tagsApart ["ChainStart", "ChainAbsorb", "ChainBlock", "ChainNext", "TreeNode", "TreeLeaf"]
    schemes := []
    anywhere := some ("SP4", "does not hold") },
  { title := "the kinds of draw that a suite decodes"
    source := moduleOf <|
      "protocol Draws roles(P, V)(x: Fr @(P, V)):\n" ++
      "    a <- send x to V\n" ++
      "    i <- draw index<8> from V to P\n" ++
      "    b <- draw bool from V to P\n" ++
      "    u <- draw [byte; 4] from V to P\n" ++
      "    one <- draw byte from V to P\n" ++
      "    pair <- draw (Fr, index<5>) from V to P\n" ++
      "    many <- draw [nonzero<Fr>; 3] from V to P\n" ++
      "    z <- send x to V\n" ++
      "    guard @V z == a\n\n" ++
      "scheme DrawsProof = Draws:\n" ++ derived
    -- the reaches: a position (16, the index and the `bool`), four units, one unit, a challenge
    -- and a position (64, the pair), three challenges (144, the collection)
    schemes := [("DrawsProof", .deployed 2 1 6 5)]
    reaches := [("DrawsProof", [1, 4, 16, 64, 144])] },
  { title := "a decoder that is tried three times: a coin takes the units of every try"
    source := moduleOf <| suiteWith "Thrice" plainAbsorb "3" ++ oneCoin "Plain" "Fr" ++
      "scheme ThriceProof = Plain:\n    construction derived(Thrice)\n"
    schemes := [("ThriceProof", .deployed 2 1 1 1)]
    reaches := [("ThriceProof", [144])] },
  { title := "a coin of parts under that suite: the sum of the parts' units"
    source := moduleOf <| suiteWith "Thrice" plainAbsorb "3" ++ oneCoin "Parts" "(Fr, Fr, index<4>)" ++
      "scheme PartsProof = Parts:\n    construction derived(Thrice)\n"
    -- two challenges at three tries each, and a position at one
    schemes := [("PartsProof", .deployed 2 1 1 1)]
    reaches := [("PartsProof", [304])] },
  { title := "a coin that takes no unit asks for none: a `squeeze` at the reach 0"
    source := moduleOf <| oneCoin "Empty" "[Fr; 0]" ++ "scheme EmptyProof = Empty:\n" ++ derived
    schemes := [("EmptyProof", .deployed 2 1 1 1)]
    reaches := [("EmptyProof", [0])] },
  { title := "a protocol with no coin, the prover written, and the layout written"
    source := moduleOf <|
      "protocol NoCoin roles(P, V)(x: Fr @(P, V)):\n" ++
      "    a <- send x to V\n" ++
      "    guard @V a == x\n\n" ++
      "scheme NoCoinProof = NoCoin:\n    prover P\n" ++ derived ++ "    layout canonical\n"
    schemes := [("NoCoinProof", .deployed 1 0 0 0)] },
  { title := "a draw of a group element (SC5)"
    source := moduleOf <| oneCoin "DrawsGroup" "G1" ++ "scheme GroupProof = DrawsGroup:\n" ++ derived
    schemes := [("GroupProof", .refused)]
    refusals := [("SC5", "`c` (line 12) draws a value of the type `G1`; the suite `HashChain<Keccak256, Fr>` decodes its challenge field `Fr`")] },
  { title := "an input of the verifier alone (SC4)"
    source := moduleOf <|
      "protocol VerifierInput roles(P, V)(x: Fr @(P, V), y: Fr @V):\n" ++
      "    a <- send x to V\n" ++
      "    c <- draw Fr from V to P\n" ++
      "    z <- send x + c to V\n" ++
      "    guard @V z == a + c + y - y\n\n" ++
      "scheme VerifierInputProof = VerifierInput:\n" ++ derived
    schemes := [("VerifierInputProof", .refused)]
    refusals := [("SC4", "`y` is held by V alone; under `construction derived` such an input is `private`")] },
  { title := "a private input of the verifier waits"
    source := moduleOf <|
      "protocol PrivateInput roles(P, V)(x: Fr @(P, V), y: Fr @V private):\n" ++
      "    a <- send x to V\n" ++
      "    c <- draw Fr from V to P\n" ++
      "    z <- send x + c to V\n" ++
      "    guard @V z == a + c + y - y\n\n" ++
      "scheme PrivateInputProof = PrivateInput:\n" ++ derived
    schemes := [("PrivateInputProof", .waiting "its input `y`, which is private to the verifier")] },
  { title := "the verifier sends (SC3)"
    source := moduleOf <|
      "protocol VerifierSends roles(P, V)(x: Fr @(P, V)):\n" ++
      "    a <- send x to V\n" ++
      "    q <- send x from V to P\n" ++
      "    z <- send x + q to V\n" ++
      "    guard @V z == a + q\n\n" ++
      "scheme VerifierSendsProof = VerifierSends:\n" ++ derived
    schemes := [("VerifierSendsProof", .refused)]
    refusals := [("SC3", "under `derived` only the prover sends: P sends `a` (line 11) and V sends `q` (line 12)")] },
  { title := "three online roles (SC3)"
    source := moduleOf <|
      "protocol ThreeRoles roles(P, V, W)(x: Fr @(P, V)):\n" ++
      "    a <- send x to V\n" ++
      "    c <- draw Fr from V to P\n" ++
      "    z <- send x + c to V\n" ++
      "    guard @V z == a + c\n\n" ++
      "scheme ThreeRolesProof = ThreeRoles:\n" ++ derived
    schemes := [("ThreeRolesProof", .refused)]
    refusals := [("SC3", "under `derived` exactly two roles are online; P, V, W are online")] },
  { title := "a written prover that the protocol contradicts (SC3)"
    source := moduleOf <| oneCoin "Plain" "Fr" ++ "scheme WrongProver = Plain:\n    prover V\n" ++ derived
    schemes := [("WrongProver", .refused)]
    refusals := [("SC3", "`prover V` contradicts the protocol: P sends to the other online role, so the prover is P")] },
  { title := "a member of the suite that can stop (SP9)"
    source := moduleOf <| suiteWith "Guarded" guardedAbsorb "1" ++ oneCoin "Plain" "Fr" ++
      "scheme GuardedProof = Plain:\n    construction derived(Guarded)\n"
    -- the interface declares `absorb` without `partial`: the module is refused where it is formed
    schemes := [("GuardedProof", .refused)]
    anywhere := some ("SP9", "`Guarded::absorb` can stop; `Suite` declares `absorb` without `partial`") },
  { title := "a suite in source of the row, as a control"
    source := moduleOf <| suiteWith "Local" plainAbsorb "1" ++ oneCoin "Plain" "Fr" ++
      "scheme LocalProof = Plain:\n    construction derived(Local)\n"
    schemes := [("LocalProof", .deployed 2 1 1 1)] },
  { title := "a suite that bounds its draws by zero"
    source := moduleOf <| suiteWith "Never" plainAbsorb "0" ++ oneCoin "Plain" "Fr" ++
      "scheme NeverProof = Plain:\n    construction derived(Never)\n"
    schemes := [("NeverProof", .refused)]
    anywhere := some ("SP4", "ChallengeDraws") },
  { title := "an oracle that is queried at once, under no commitment"
    source := moduleOf <| oracles ++
      "protocol Spot roles(P, V)(values: [Fr; 8] @P, expected: Fr @(P, V)):\n" ++
      "    h <- send values to V as oracle<table<Fr, 8>>\n" ++
      "    i <- draw index<8> from V to P\n" ++
      "    j <- draw index<8> from V to P\n" ++
      "    rows <- query h at [i, j]\n" ++
      "    guard @V rows[0] == expected\n\n" ++
      "scheme Run = Spot:\n    prover P\n    construction interactive\n"
    schemes := [("Run", .interactive)]
    -- one commitment, and one opening and one check at the two rows
    requests := [("Run", 1, 1, 1)] },
  { title := "claims that cross an application and are opened by the caller"
    source := moduleOf <| oracles ++
      "protocol Ask roles(P, V)(\n" ++
      "    f: Oracle<table<Fr, 8>> @P -> V, places: [index<8>; 2] @(P, V)\n" ++
      ") -> (rows: [Fr; 2] @(P, V), owed: [Pending<table<Fr, 8>>; 2] @P -> V):\n" ++
      "    (rows, owed) <- query f at places deferred\n" ++
      "    return (rows, owed)\n\n" ++
      "protocol Use roles(P, V)(values: [Fr; 8] @P, expected: Fr @(P, V)):\n" ++
      "    h <- send values to V as oracle<table<Fr, 8>>\n" ++
      "    i <- draw index<8> from V to P\n" ++
      "    j <- draw index<8> from V to P\n" ++
      "    (rows, owed) <- Ask(h, [i, j])\n" ++
      "    open owed\n" ++
      "    guard @V rows[0] == expected\n\n" ++
      "scheme Run = Use:\n    prover P\n    construction interactive\n"
    schemes := [("Run", .interactive)]
    -- the claims come through a result, so nothing says that they are on one token: each is
    -- a block of its own, with its request and its check, and the `open` is one flow
    requests := [("Run", 1, 2, 2)] },
  { title := "the claims of one deferred query are one block; a claim in place is another"
    source := moduleOf <| oracles ++
      "protocol Later roles(P, V)(values: [Fr; 8] @P, expected: Fr @(P, V)):\n" ++
      "    h <- send values to V as oracle<table<Fr, 8>>\n" ++
      "    i <- draw index<8> from V to P\n" ++
      "    j <- draw index<8> from V to P\n" ++
      "    (rows, owed) <- query h at [i, j] deferred\n" ++
      "    open owed, h at 3 == expected\n\n" ++
      "scheme Run = Later:\n    prover P\n    construction interactive\n"
    schemes := [("Run", .interactive)]
    requests := [("Run", 1, 2, 2)] },
  { title := "a handle that an application returns, its data at the holder, and a claim that is made"
    source := moduleOf <| "use zkc::oracle::{Oracle, Pending, data, pending, table}\n\n" ++
      "protocol Give roles(P, V)(values: [Fr; 8] @P) -> h: Oracle<table<Fr, 8>> @P -> V:\n" ++
      "    h <- send values to V as oracle<table<Fr, 8>>\n" ++
      "    return h\n\n" ++
      "protocol Paths roles(P, V)(values: [Fr; 8] @P, expected: Fr @(P, V)):\n" ++
      "    h <- Give(values)\n" ++
      "    i <- draw index<8> from V to P\n" ++
      "    row <- query h at i\n" ++
      "    first @P = data(h)[0]\n" ++
      "    told <- send first to V\n" ++
      "    c = pending(h, 0, told)\n" ++
      "    open c\n" ++
      "    guard @V row == expected\n\n" ++
      "scheme Run = Paths:\n    prover P\n    construction interactive\n"
    schemes := [("Run", .interactive)]
    requests := [("Run", 1, 2, 2)] },
  { title := "handles collected by a loop in sequence, each queried"
    source := moduleOf <| oracles ++
      "protocol Layers roles(P, V)(xs: [Fr; 8] @P):\n" ++
      "    mut current = xs\n" ++
      "    for i in 0..3 collect (layers = layer):\n" ++
      "        current := current[0..2^(2 - i)] + current[2^(2 - i)..2^(3 - i)]\n" ++
      "        layer <- send current to V as oracle<table<Fr, 2^(2 - i)>>\n" ++
      "    for j in 0..3 collect (rows = row):\n" ++
      "        row <- query layers[j] at 0\n" ++
      "    guard @V rows[0] == rows[1]\n\n" ++
      "scheme Run = Layers:\n    prover P\n    construction interactive\n"
    schemes := [("Run", .interactive)]
    requests := [("Run", 3, 3, 3)] },
  { title := "the claims of a deferred query stay one block where a loop in sequence collects them"
    source := moduleOf <| commitments ++ oracles ++
      "protocol Layers roles(P, V)(xs: [Fr; 8] @P):\n" ++
      "    mut current = xs\n" ++
      "    for i in 0..2 collect (layers = layer):\n" ++
      "        current := current[0..2^(2 - i)] + current[2^(2 - i)..2^(3 - i)]\n" ++
      "        layer <- send current to V as oracle<table<Fr, 2^(2 - i)>>\n" ++
      "    a <- draw index<2> from V to P\n" ++
      "    for j in 0..2 collect (rows = row, owed = claim):\n" ++
      "        (row, claim) <- query layers[j] at [a, 0] deferred\n" ++
      "    open owed\n" ++
      "    guard @V rows[0][0] == rows[0][1]\n\n" ++
      "scheme Run = Layers:\n    prover P\n    construction interactive\n" ++
      "scheme Proof = Layers:\n" ++ derived ++ "    commit table<_, _> with FieldTree<Keccak256>\n"
    -- two tables, each opened once at its two rows: the proof holds two digests, the rows of
    -- two queries and the two proofs
    schemes := [("Run", .interactive), ("Proof", .deployed 5 2 1 1)]
    requests := [("Run", 2, 2, 2), ("Proof", 2, 2, 2)] },
  { title := "a kind that the protocol sends or takes has a `commit` line under `derived` (SC5)"
    source := moduleOf <| oracles ++
      "protocol Spot roles(P, V)(values: [Fr; 8] @P, expected: Fr @(P, V)):\n" ++
      "    h <- send values to V as oracle<table<Fr, 8>>\n" ++
      "    i <- draw index<8> from V to P\n" ++
      "    row <- query h at i\n" ++
      "    guard @V row == expected\n\n" ++
      "protocol Taken roles(P, V)(f: Oracle<table<Fr, 8>> @P -> V, expected: Fr @(P, V)):\n" ++
      "    i <- draw index<8> from V to P\n" ++
      "    row <- query f at i\n" ++
      "    guard @V row == expected\n\n" ++
      "scheme Sent = Spot:\n" ++ derived ++
      "scheme Port = Taken:\n" ++ derived
    schemes := [("Sent", .refused), ("Port", .refused)]
    refusals := [
      ("SC5", "no `commit` line matches `table<Fr, 8>` sent at `sites.h`"),
      ("SC5", "no `commit` line matches `table<Fr, 8>` taken at the port `f`")] },
  { title := "a kind under a commitment scheme: a tree over the bytes of its rows, and a scheme in source"
    source := moduleOf <| commitments ++ oracles ++ spot ++
      "protocol Taken roles(P, V)(f: Oracle<table<Fr, 8>> @P -> V, expected: Fr @(P, V)):\n" ++
      "    i <- draw index<8> from V to P\n" ++
      "    row <- query f at i\n" ++
      "    guard @V row == expected\n" ++
      wholeTable "Whole" "()" "()" ++
      "scheme ByTree = Spot:\n" ++ derived ++ "    commit table<_, _> with FieldTree<Keccak256>\n" ++
      "scheme ByWhole = Spot:\n" ++ derived ++ "    commit table<Fr, 8> with Whole\n" ++
      "scheme Port = Taken:\n" ++ derived ++ "    commit table<_, _> with FieldTree<Keccak256>\n"
    -- the proof holds the digest, the two rows and the proof of their block; a kind taken at a
    -- port has its digest in the statement
    schemes := [("ByTree", .deployed 3 1 2 1), ("ByWhole", .deployed 3 1 2 1), ("Port", .deployed 2 0 1 1)]
    requests := [("ByTree", 1, 1, 1), ("ByWhole", 1, 1, 1), ("Port", 0, 1, 1)] },
  { title := "the commitment scheme of a kind realizes it, once, with the keys that it has (SC5)"
    source := moduleOf <| commitments ++ oracles ++ spot ++
      "protocol Six roles(P, V)(values: [Fr; 6] @P, expected: Fr @(P, V)):\n" ++
      "    h <- send values to V as oracle<table<Fr, 6>>\n" ++
      "    i <- draw index<6> from V to P\n" ++
      "    row <- query h at i\n" ++
      "    guard @V row == expected\n" ++
      "protocol Keyed roles(S, P, V)(values: [Fr; 8] @P, expected: Fr @(P, V)):\n" ++
      "    key @S <- sample Fr\n" ++
      "    k <- send key to P, V\n" ++
      "    h <- send values to V as oracle<table<Fr, 8>>\n" ++
      "    i <- draw index<8> from V to P\n" ++
      "    row <- query h at i\n" ++
      "    guard @V row == expected\n" ++
      wholeTable "Whole" "()" "()" ++ wholeTable "WithKey" "Fr" "()" ++
      "scheme TwoLines = Spot:\n" ++ derived ++
      "    commit table<_, _> with FieldTree<Keccak256>\n    commit table<Fr, 8> with Whole\n" ++
      "scheme NotPower = Six:\n" ++ derived ++ "    commit table<_, _> with FieldTree<Keccak256>\n" ++
      "scheme OtherSize = Spot:\n" ++ derived ++ "    commit table<_, _> with FieldTree<Sha256, Fr, 2>\n" ++
      "scheme NoKey = Keyed:\n    offline S\n" ++ derived ++ "    commit table<_, _> with WithKey\n" ++
      "scheme KeyOfNone = Keyed:\n    offline S\n" ++ derived ++
      "    commit table<_, _> with Whole(prover_key = sites.k)\n"
    schemes := [("TwoLines", .refused), ("NotPower", .refused), ("OtherSize", .refused),
      ("NoKey", .refused), ("KeyOfNone", .refused)]
    refusals := [
      ("SC5", "two `commit` lines match `table<Fr, 8>`; a kind has one commitment scheme"),
      ("SC5", "`FieldTree<Keccak256>` does not realize `table<Fr, 6>`: its argument `k` is not determined by `Commitment<table<F, 2^k>>`"),
      ("SC5", "`FieldTree<Sha256, Fr, 2>` does not realize `table<Fr, 8>`"),
      ("SC5", "`WithKey` has a prover key of type `Fr`: write `prover_key = sites.x`, a pinned send of an offline role"),
      ("SC5", "`Whole` has no key of a prover: its `ProverKey` is `()`, and the line writes no `prover_key`")] },
  { title := "a commitment scheme that is not constructed waits"
    source := moduleOf <| commitments ++ oracles ++ spot ++
      wholeTable "Hiding" "()" "Fr" ++
      "scheme Hashed = Spot:\n" ++ derived ++ "    commit table<_, _> with Tree<Keccak256>\n" ++
      "scheme Hides = Spot:\n" ++ derived ++ "    commit table<_, _> with Hiding\n" ++
      "scheme Runs = Spot:\n    prover P\n    construction interactive\n" ++
      "    commit table<_, _> with FieldTree<Keccak256>\n"
    schemes := [
      ("Hashed", .waiting "its `commit` line, whose commitment scheme waits for `Tree<Keccak256, Fr, 3>::commit`, which waits for the generated member `write`"),
      ("Hides", .waiting "its commitment scheme `Hiding`, which hides"),
      ("Runs", .waiting "its `commit` line under `construction interactive`")] },
  { title := "`construction interactive` with a layout (SC5)"
    source := moduleOf <| oneCoin "Plain" "Fr" ++
      "scheme Run = Plain:\n    prover P\n    construction interactive\n    layout canonical\n"
    schemes := [("Run", .refused)]
    refusals := [("SC5", "`construction interactive` admits no `layout` line")] },
  { title := "a suite of the catalogue waits"
    source := moduleOf <| oneCoin "Plain" "Fr" ++
      "scheme Catalogue = Plain:\n    construction derived(Merlin3Bls12381)\n"
    schemes := [("Catalogue", .waiting "its suite `Merlin3Bls12381`, which is bound to the vocabulary")] },
  { title := "a rule is refused whatever the suite is (SC4)"
    source := moduleOf <|
      "protocol VerifierInput roles(P, V)(x: Fr @(P, V), y: Fr @V):\n" ++
      "    a <- send x to V\n" ++
      "    c <- draw Fr from V to P\n" ++
      "    z <- send x + c to V\n" ++
      "    guard @V z == a + c + y - y\n\n" ++
      "scheme CatalogueInput = VerifierInput:\n    construction derived(Merlin3Bls12381)\n"
    schemes := [("CatalogueInput", .refused)]
    refusals := [("SC4", "`y` is held by V alone")] },
  { title := "`construction authored` waits"
    source := moduleOf <| oneCoin "Plain" "Fr" ++ "scheme Authored = Plain:\n    construction authored\n"
    schemes := [("Authored", .waiting "its construction is `authored`")] },
  { title := "an offline role and an ideal role under `derived` wait"
    source := moduleOf <|
      "protocol Third roles(S, P, V)(x: Fr @(P, V)):\n" ++
      "    a <- send x from P to V\n" ++
      "    c <- draw Fr from V to P\n" ++
      "    z <- send x + c from P to V\n" ++
      "    guard @V z == a + c\n\n" ++
      "scheme Offline = Third:\n    offline S\n" ++ derived ++
      "scheme Ideal = Third:\n    ideal S\n" ++ derived
    schemes := [("Offline", .waiting "its `offline` line"), ("Ideal", .waiting "its `ideal` line")] },
  { title := "the lines of a later part wait"
    source := moduleOf <| oneCoin "Plain" "Fr" ++
      "def noise(x: Fr, session: [byte], place: [byte], tries: nat) -> [byte; 64] = primitive(\"rows.noise\")\n\n" ++
      "scheme WithContext = Plain:\n    context message: [byte]\n" ++ derived ++
      "scheme WithGrind = Plain:\n" ++ derived ++ "    grind 16 bits at sites.c\n" ++
      "scheme WithCarry = Plain:\n" ++ derived ++ "    layout canonical:\n        carry sites.c\n" ++
      "scheme WithSamples = Plain:\n" ++ derived ++ "    samples derived by noise\n"
    schemes := [("WithContext", .waiting "its `context` line"), ("WithGrind", .waiting "its `grind` line"),
      ("WithCarry", .waiting "its `layout` line with `carry` or `recover`"),
      ("WithSamples", .waiting "its `samples derived by` line")] },
  { title := "a retried attempt waits"
    source := moduleOf <|
      "protocol Retried roles(P, V)(x: Fr @(P, V)):\n" ++
      "    k @P <- attempt\n" ++
      "    a <- send x to V\n" ++
      "    c <- draw nonzero<Fr> from V to P\n" ++
      "    guard @P a == x else abort\n" ++
      "    z <- send x to V\n" ++
      "    guard @V z == a\n\n" ++
      "scheme WithRetry = Retried:\n" ++ derived ++ "    retry 4 from sites.k\n"
    -- the frontend does not elaborate `attempt` yet: the protocol waits before the line does
    schemes := [("WithRetry", .waiting "its protocol, which waits for `attempt`")] },
  { title := "two schemes of one protocol"
    source := moduleOf <| oneCoin "Plain" "Fr" ++
      "scheme First = Plain:\n" ++ derived ++ "scheme Second = Plain:\n" ++ derived
    schemes := [("First", .deployed 2 1 1 1), ("Second", .deployed 2 1 1 1)] },
  { title := "the roles from the flows (SC3)"
    source := moduleOf <|
      "protocol ProverDraws roles(P, V)(x: Fr @(P, V)):\n" ++
      "    a <- send x to V\n" ++
      "    c <- draw Fr from P to V\n" ++
      "    z <- send x + c to V\n" ++
      "    guard @V z == a + c\n\n" ++
      "scheme ProverDrawsProof = ProverDraws:\n" ++ derived ++
      "protocol BothDraw roles(P, V)(x: Fr @(P, V)):\n" ++
      "    c <- draw Fr from V to P\n" ++
      "    d <- draw Fr from P to V\n" ++
      "    guard @V c == c\n\n" ++
      "scheme BothDrawProof = BothDraw:\n" ++ derived ++
      "protocol OnlyDraw roles(P, V)(x: Fr @(P, V)):\n" ++
      "    c <- draw Fr from V to P\n" ++
      "    guard @V c == c\n\n" ++
      "scheme OnlyDrawProof = OnlyDraw:\n" ++ derived ++
      "protocol Silent roles(P, V)(x: Fr @(P, V)):\n" ++
      "    guard @V x == x\n\n" ++
      "scheme SilentProof = Silent:\n" ++ derived ++
      "scheme SilentWritten = Silent:\n    prover P\n" ++ derived ++
      "scheme OneOnline = Silent:\n    offline P\n    prover V\n    construction interactive\n" ++
      "scheme OfflineProver = Silent:\n    offline P\n    prover P\n    construction interactive\n"
    -- a protocol in which only the verifier draws has its prover; one with no flow has it
    -- where the scheme writes it
    schemes := [("ProverDrawsProof", .refused), ("BothDrawProof", .refused),
      ("OnlyDrawProof", .deployed 0 0 1 1), ("SilentProof", .refused),
      ("SilentWritten", .deployed 0 0 0 0), ("OneOnline", .refused), ("OfflineProver", .refused)]
    refusals := [
      ("SC3", "P sends `a` (line 11) and draws `c` (line 12): the role that sends is the prover and the role that draws is the verifier, and under `derived` they differ"),
      ("SC3", "under `derived` only the verifier draws: V draws `c` (line 19) and P draws `d` (line 20)"),
      ("SC3", "cannot tell the prover from the verifier of `Silent`: no online role sends to the other and none draws; write `prover P`"),
      ("SC3", "`construction interactive` runs two online roles or more; V alone is online"),
      ("SC3", "`construction interactive` runs two online roles or more; V alone is online")] },
  { title := "a role of an `offline` or `ideal` line that is no role, or named twice (SC5)"
    source := moduleOf <| oneCoin "Plain" "Fr" ++
      "scheme NoSuchOffline = Plain:\n    offline Q\n    prover P\n    construction interactive\n" ++
      "scheme NoSuchIdeal = Plain:\n    ideal Q\n" ++ derived ++
      "scheme Twice = Plain:\n    offline P\n    ideal P\n" ++ derived
    schemes := [("NoSuchOffline", .refused), ("NoSuchIdeal", .refused), ("Twice", .refused)]
    refusals := [("SC5", "`offline Q`: `Q` is no role of the protocol"),
      ("SC5", "`ideal Q`: `Q` is no role of the protocol"),
      ("SC5", "`ideal P`: the role is named twice")] },
  { title := "a rule is refused whatever the scheme waits for (SC5)"
    source := moduleOf <| oneCoin "Plain" "Fr" ++
      "def noise(x: Fr, session: [byte], place: [byte], tries: nat) -> [byte; 64] = primitive(\"rows.noise\")\n\n" ++
      "scheme NotSuite = Plain:\n    context message: [byte]\n    construction derived(canonical)\n" ++
      "scheme AuthoredSamples = Plain:\n    construction authored\n    samples derived by noise\n" ++
      "scheme AuthoredGrind = Plain:\n    construction authored\n    grind 16 bits at sites.c\n"
    schemes := [("NotSuite", .refused), ("AuthoredSamples", .refused), ("AuthoredGrind", .refused)]
    refusals := [("SC5", "the suite of `derived` is a path to a module that implements `zkc::construction::Suite`"),
      ("SC5", "`construction authored` admits no `samples` line"),
      ("SC5", "`construction authored` admits no `grind` line")] },
  { title := "a guard with the reason `abort` waits"
    source := moduleOf <|
      "protocol ProverAborts roles(P, V)(x: Fr @(P, V)):\n" ++
      "    a <- send x to V\n" ++
      "    c <- draw Fr from V to P\n" ++
      "    guard @P a == x else abort\n" ++
      "    z <- send x + c to V\n" ++
      "    guard @V z == a + c\n\n" ++
      "scheme ProverAbortsProof = ProverAborts:\n" ++ derived ++
      "def unlucky(x: Fr) -> Fr:\n    guard x != 0 else abort\n    return x\n\n" ++
      "protocol FunctionAborts roles(P, V)(x: Fr @(P, V)):\n" ++
      "    a <- send unlucky(x) to V\n" ++
      "    c <- draw Fr from V to P\n" ++
      "    z <- send x + c to V\n" ++
      "    guard @V z == a + c\n\n" ++
      "scheme FunctionAbortsProof = FunctionAborts:\n" ++ derived ++
      "scheme AbortsInteractive = ProverAborts:\n    prover P\n    construction interactive\n"
    schemes := [("ProverAbortsProof", .waiting "a guard with the reason `abort`: attempts are not constructed yet"),
      ("FunctionAbortsProof", .waiting "a guard with the reason `abort`"),
      ("AbortsInteractive", .waiting "a guard with the reason `abort`")] },
  { title := "a message that is not zero is written as the element"
    source := moduleOf <|
      "protocol Sends roles(P, V)(x: Fr @(P, V), n: nonzero<Fr> @(P, V)):\n" ++
      "    a <- send n to V\n" ++
      "    c <- draw Fr from V to P\n" ++
      "    z <- send x + c to V\n" ++
      "    guard @V z == x + c\n\n" ++
      "scheme NonzeroProof = Sends:\n" ++ derived
    schemes := [("NonzeroProof", .deployed 2 1 1 1)] },
  { title := "a suite one of whose members is refused is no suite of a deployed scheme"
    source := moduleOf <|
      (suiteWith "Broken" plainAbsorb "1").replace
        "    def position(units): Some((∑ i ∈ 0..16, units[i] * 256^i) % n)\n"
        "    def position(units): Some(units[0] + G1::generator())\n" ++
      oneCoin "Plain" "Fr" ++ "scheme BrokenProof = Plain:\n    construction derived(Broken)\n"
    schemes := [("BrokenProof", .refused)]
    anywhere := some ("NL6", "is not defined for") },
  { title := "the rule on draws is refused whatever the scheme waits for (SC5)"
    source := moduleOf <| oneCoin "DrawsGroup" "G1" ++
      "scheme GroupWithContext = DrawsGroup:\n    context message: [byte]\n" ++ derived
    schemes := [("GroupWithContext", .refused)]
    refusals := [("SC5", "`c` (line 12) draws a value of the type `G1`")] },
  { title := "under a suite of the catalogue the rule on draws is not checked: its unit is not written"
    source := moduleOf <| oneCoin "DrawsGroup" "G1" ++
      "scheme GroupCatalogue = DrawsGroup:\n    construction derived(Merlin3Bls12381)\n"
    schemes := [("GroupCatalogue", .waiting "its suite `Merlin3Bls12381`, which is bound to the vocabulary")] },
  { title := "a layout that is no layout, and a line written twice (SC5, SC3)"
    source := moduleOf <| oneCoin "Plain" "Fr" ++
      "scheme NotLayout = Plain:\n" ++ derived ++ "    layout HashChain<Keccak256, Fr>\n" ++
      "scheme TwoLayouts = Plain:\n" ++ derived ++ "    layout canonical\n    layout canonical\n" ++
      "scheme TwoProvers = Plain:\n    prover P\n    prover P\n" ++ derived
    schemes := [("NotLayout", .refused), ("TwoLayouts", .refused), ("TwoProvers", .refused)]
    refusals := [("SC5", "the layout of a scheme is a path to a module that implements `zkc::layout::Layout`"),
      ("SC5", "has a second `layout` line"), ("SC3", "has a second `prover` line")] },
  { title := "a written prover that is not online (SC3)"
    source := moduleOf <|
      "protocol Third roles(S, P, V)(x: Fr @(P, V)):\n" ++
      "    a <- send x from P to V\n" ++
      "    guard @V a == x\n\n" ++
      "scheme OfflineProver = Third:\n    offline S\n    prover S\n    construction interactive\n"
    schemes := [("OfflineProver", .refused)]
    refusals := [("SC3", "`prover S` names a role that is not online")] },
  { title := "a suite with static parameters one of whose members is refused"
    source := moduleOf <|
      ((suiteWith "Sized" plainAbsorb "1").replace "module Sized: Suite:" "module Sized<k: nat>: Suite:").replace
        "    def position(units): Some((∑ i ∈ 0..16, units[i] * 256^i) % n)\n"
        "    def position(units): Some(units[0] + G1::generator())\n" ++
      oneCoin "Plain" "Fr" ++ "scheme SizedProof = Plain:\n    construction derived(Sized<1>)\n"
    -- the module is formed where the scheme is deployed, and its refusal is that phase's
    schemes := [("SizedProof", .refused)]
    refusals := [("NL6", "is not defined for")] },
  { title := "a prover that is no role (SC3)"
    source := moduleOf <| oneCoin "Plain" "Fr" ++ "scheme NoSuchRole = Plain:\n    prover Q\n" ++ derived
    schemes := [("NoSuchRole", .refused)]
    refusals := [("SC3", "`Q` is no role of the protocol")] }]

/-- The members that a deployed scheme's declaration names, as the source writes their
instances: those of its suite and those of its layout, each under its slot, and the bound of
each decoder. -/
def namedMembers (session : Driver.Session) (scheme : String) :
    Option (List (Nat × String) × List (Nat × String) × List (String × Nat)) := do
  let report ← session.state.results.schemeReports.find? (·.name == scheme)
  let .deployed _ declaration _ _ := report.outcome | none
  let .derived suite _ bounds := declaration.construction | none
  let layout ← declaration.layout
  let text (key : Core.Key) : String := Static.renderInstance session.state key.number
  some (suite.members.map fun (slot, key) => (slot.number, text key),
    layout.module.members.map fun (slot, key) => (slot.number, text key),
    bounds.map fun (key, bound) => (text key, bound))

/-- The declaration of a deployed scheme and the bytes that its transcript starts on. -/
def identityOf : SchemeOutcome → Option (Core.Declaration × List Nat)
  | .deployed _ declaration lines _ => lines.derived.map fun transcript => (declaration, transcript.session)
  | _ => none

/-- **The declaration of Chaum–Pedersen's scheme names these members**: the suite's start and
absorption; the leaves of its units for a label (a length and a byte) and for a group
element; its decoder of a challenge and the `squeeze` at that decoder's count; and the leaves
of the layout for a group element and a scalar. Slots are the core's: of a suite, `start` 0,
`absorb` 1, a unit leaf's writer 2 and reader 3, `squeeze` 4, a decoder 5; of a layout, a
writer 0 and a reader 1. -/
def chaumPedersenMembers : List (Nat × String) × List (Nat × String) × List (String × Nat) :=
  ([(0, "start<Keccak256, Fr>"), (1, "absorb<Keccak256, Fr>"),
    (2, "write_natural<18446744073709551616>"), (3, "read_natural<18446744073709551616>"),
    (2, "write_natural<256>"), (3, "read_natural<256>"),
    (2, "write_group<G1>"), (3, "read_group<G1>"),
    (5, "challenge<Keccak256, Fr>"), (4, "squeeze<Keccak256, Fr, 48>")],
   [(0, "write_group<G1>"), (1, "read_group<G1>"), (0, "write_field<Fr>"), (1, "read_field<Fr>")],
   [("challenge<Keccak256, Fr>", 1)])

/-- The blocks of the language's conformance tables that expect a refusal by SC3, SC4 or SC5
and that the phase of schemes does not refuse, each with the reason its scheme waits for: the
rule is of a line or of a suite that the deployment does not construct yet. -/
def conformanceWaits : List (String × String) := [
  ("I-2", "its suite `Merlin3Bls12381`"), ("R-SC5c", "its suite `Merlin3Bls12381`"),
  ("M-SUMX3", "its suite `Poseidon2KoalaBear`"), ("M-SCHX7", "its suite `Merlin3Bls12381`"),
  ("R-SC5i", "its `pin` line"), ("V-E1", "its `layout` line with `carry` or `recover`"),
  ("V-E1b", "its `layout` line with `carry` or `recover`"), ("V-E2", "its `samples derived by` line"),
  ("N-SC5a", "its protocol, which waits for")]

/-- **The phase of schemes against the language's conformance tables**, which state for each
block what a checker answers and were written apart from this checker. For every block with a
scheme whose names and instances are not refused: where the block expects acceptance, the
phase refuses nothing; a refusal of the phase is by a rule that the block's expectation names;
and a block that expects SC3, SC4 or SC5 and has no refusal by one of them (in any phase) is
one of `conformanceWaits`, with a scheme that waits for the stated reason. -/
def conformanceSuite (project : System.FilePath) : TestM Unit := do
  let repository : Repository :=
    { language := project / "language", libraries := project / "libraries", examples := project / "examples" }
  let load (segments : Array String) : IO (Option SourceInput) := do
    for base in [repository.libraries, repository.examples, repository.examples / "support"] do
      let path := base / (("/".intercalate segments.toList) ++ ".zkc")
      if ← path.pathExists then
        return some ⟨path.toString, Syntax.parse path.toString (← IO.FS.readBinFile path)⟩
    return none
  let rules := ["SC3", "SC4", "SC5"]
  let mut compared := 0
  let mut waited : List String := []
  for parsed in ← loadConformanceBlocks repository do
    let block := parsed.block
    let .ok _ := parsed.allParsed | continue
    unless block.files.any (has · "scheme ") do continue
    let nameCheck ← (checkNames parsed.inputs load : IO _)
    unless nameCheck.refusals.isEmpty do continue
    let check := checkTyping (checkInstances nameCheck parsed.names) parsed.names
    let earlier := (check.session.refusalsOf
      #["instances", "types", "defaults", "default bodies", "packages"]).map fun refusal => refusal.rule
    let bySchemes := (check.session.refusalsOf #["schemes"]).map fun refusal => refusal.rule
    compared := compared + 1
    let expected := refusalRules block.expect
    if block.expect.startsWith "accept" then
      expectTrue bySchemes.isEmpty
        s!"conformance {block.id}: expects `{block.expect}`; the phase of schemes refuses by {bySchemes}"
    for rule in bySchemes do
      expectTrue (expected.contains rule)
        s!"conformance {block.id}: expects `{block.expect}`; the phase of schemes refuses by {rule}"
    if rules.any expected.contains && !(earlier ++ bySchemes).any rules.contains then
      waited := waited ++ [block.id]
      match conformanceWaits.find? (·.1 == block.id) with
      | none =>
        failure s!"conformance {block.id}: expects `{block.expect}`; no phase refuses by one of {rules}, and the block is not among those that wait: {check.schemes.map (·.outcome.describe)}"
      | some (_, reason) =>
        expectTrue (check.schemes.any fun report =>
            (Expected.waiting reason).meets report.outcome matches .ok ())
          s!"conformance {block.id}: no scheme waits for `{reason}`: {check.schemes.map (·.outcome.describe)}"
  expectTrue (waited.length == conformanceWaits.length)
    s!"conformance: {waited} wait; expected those of `conformanceWaits`"
  note s!"{compared} conformance blocks with a scheme compared with the phase of schemes"

def suite (project : System.FilePath) : TestM Unit := do
  conformanceSuite project
  let path := project / "examples" / "chaum_pedersen.zkc"
  let session ← compile project
    ⟨path.toString, Syntax.parseString path.toString (← IO.FS.readFile path)⟩
  match namedMembers session "SameLogProof" with
  | some found =>
    expectTrue (found == chaumPedersenMembers)
      s!"chaum_pedersen.zkc: the declaration of `SameLogProof` names {found}"
  | none => failure "chaum_pedersen.zkc: `SameLogProof` is not deployed over a suite and a layout"
  -- A consumer of a state that ran no phase after the instances runs the same operation
  let entry : SourceInput := ⟨path.toString, Syntax.parseString path.toString (← IO.FS.readFile path)⟩
  let assembly ← Driver.assembleFiles entry
    [project / "examples", project / "libraries", project / "examples/support"]
  let asked : Except String SchemeOutcome := do
    let state ← Written.sourceState assembly
    let some scheme := state.results.schemes.find? (·.name == "SameLogProof")
      | throw "no scheme `SameLogProof`"
    let checked ← Written.checkSelectionReads state
      (state.schemeReads.getD scheme.declaration #[])
    let (report, _) ← Written.evaluate checked scheme.span (Scheme.report scheme)
    return report.outcome
  let byPhase := (session.state.results.schemeReports.find? (·.name == "SameLogProof")).map (·.outcome)
  match asked with
  | .ok outcome =>
    match (Expected.deployed 2 1 1 1).meets outcome with
    | .ok () => pass
    | .error why => failure s!"chaum_pedersen.zkc, asked of a state after the instances: `SameLogProof` {why}"
    -- the same declaration, and the same bytes at the start of the transcript
    expectTrue ((identityOf outcome).isSome && identityOf outcome == byPhase.bind identityOf)
      "chaum_pedersen.zkc: the declaration or the session's bytes of `SameLogProof` differ between the phase and a state after the instances"
  | .error why => failure s!"chaum_pedersen.zkc, asked of a state after the instances: {why}"
  for (file, expected) in examples do
    let path := project / "examples" / file
    let text ← IO.FS.readFile path
    let session ← compile project ⟨path.toString, Syntax.parseString path.toString text⟩
    expectSchemes file session expected
    for (_, name, size) in sizes.filter (·.1 == file) do
      let found := (session.state.results.schemeReports.find? (·.name == name)).bind fun report =>
        match report.outcome with
        | .deployed package .. | .interactive package _ => some (storedSize package)
        | _ => none
      expectTrue (found == some size)
        s!"{file}: the stored program of `{name}` has (operations, blocks, loops) = {found}, recorded {size}"
    let refusals := schemeRefusals session
    expectTrue refusals.isEmpty s!"{file}: the phase of schemes refuses {refusals}"
  for row in rows do
    let session ← compile project ⟨"deployment_rows.zkc", Syntax.parseString "deployment_rows.zkc" row.source⟩
    expectSchemes row.title session row.schemes
    let refusals := schemeRefusals session
    expectTrue (refusals.size == row.refusals.length)
      s!"{row.title}: the phase of schemes refuses {refusals}, expected {row.refusals.length} refusals"
    for (rule, text) in row.refusals do
      expectTrue (refusals.any fun (found, message) => found == rule && has message text)
        s!"{row.title}: no refusal by {rule} with `{text}` among {refusals}"
    for (name, reaches) in row.reaches do
      let found := session.state.results.schemeReports.toList.filterMap fun report =>
        if report.name == name then
          match report.outcome with
          | .deployed _ _ lines _ => lines.derived.map fun transcript =>
              (transcript.squeezes.map (·.1)).mergeSort
          | _ => none
        else none
      expectTrue (found == [reaches])
        s!"{row.title}: scheme `{name}` has a `squeeze` at the reaches {found}, expected {reaches}"
    for (name, expected) in row.requests do
      let found := (session.state.results.schemeReports.find? (·.name == name)).bind fun report =>
        requestCounts report.outcome
      expectTrue (found == some expected)
        s!"{row.title}: the package of `{name}` has the (commit, opening, check) requests {found}, expected {expected}"
    if row.title == "two schemes of one protocol" then
      let identities := session.state.results.schemeReports.toList.filterMap fun report =>
        identityOf report.outcome
      expectTrue (identities.length == 2 &&
          (identities.map (·.1.entry)).eraseDups.length == 1 &&
          (identities.map (·.1.key)).eraseDups.length == 2 &&
          (identities.map (·.2)).eraseDups.length == 2)
        s!"{row.title}: the two declarations have one entry, and each its key and its session's bytes"
    let all := (session.state.log.entries.filter (·.isError)).map fun entry =>
      (entry.rule, Message.render Renderer.plain entry.message)
    match row.anywhere with
    | some (rule, text) =>
      expectTrue (all.any fun (found, message) => found == rule && has message text)
        s!"{row.title}: no refusal by {rule} with `{text}` among {all}"
    | none =>
      expectTrue (all.size == row.refusals.length)
        s!"{row.title}: the run refuses {all}, expected only the refusals of the schemes"

end Zkc.Tests.Frontend.SchemeDeployment
