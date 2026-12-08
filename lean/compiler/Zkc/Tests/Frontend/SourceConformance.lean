import Zkc.Tests.Frontend.Fixtures
import Zkc.Frontend.Driver.SourcePhases
import Zkc.Frontend.Emit.Root
import Zkc.Vocabulary.Security

namespace Zkc.Tests.Frontend.SourceConformance

open Zkc.Frontend Zkc.Tests.Frontend

private abbrev Loader := Array String → TestM (Option SourceInput)

private def makeLoader (repository : Repository) (fixtures? : Option SharedFixtures) : TestM Loader := do
  let load ← match fixtures? with
    | some f => pure f.programLoader
    | none => cachedLoader #[repository.libraries, repository.examples / "support", repository.examples]
  return fun segments => load segments

/-- Run every non-skip conformance block once through assemble, name resolution, instantiation,
and protocol-body typing, checking both early name-resolution invariants (including the 8
`contractCases`) and body-typing inventory counts in a single pass. -/
private def checkConformanceBlocks (blocks : Array ParsedBlock) (load : Loader) : TestM Unit := do
  let contractCases := ["R-SX6c", "R-SX6d", "R-SX6e", "N-SX6a", "V-S6", "M-SCH3", "M-GKR4", "M-IPA4"]
  let context := Typing.withProtocolBodies {vocabulary}
  let mut checked := #[]
  let mut accepted := 0
  let mut early := 0
  let mut later := 0
  let mut clean := 0
  let mut refused := 0
  let mut listed := 0
  let mut other := 0
  let mut silent := 0
  for pb in blocks do
    let block := pb.block
    if block.expect.startsWith "skip" then continue
    let inputs := pb.inputs
    let assembly ← assemble inputs load
    let assembled := (Driver.assemble assembly |>.runIn context {}).2
    let resolved := (Driver.resolve.runIn context assembled).2
    let earlyErrors := resolved.log.entries.filter (·.isError)
    let rules := refusalRules block.expect
    expectTrue (earlyErrors.all (rules.contains ·.rule))
      s!"{block.id}: expected `{block.expect}`, got {earlyErrors.map (·.rule)}"
    if contractCases.contains block.id && earlyErrors.any (fun d =>
        inputs.any (fun input => input.name == d.span.file) && rules.contains d.rule) then
      checked := checked.push block.id
    if rules.isEmpty then accepted := accepted + 1
    else if earlyErrors.isEmpty then later := later + 1
    else early := early + 1
    -- Continue linearly into instantiation and body typing on the same resolved state.
    let instanced := (Driver.instances.runIn context resolved).2
    let typed := (Typing.typeProgram.run context instanced).2
    let errors := (typed.log.entries.filter (·.isError)).map (·.rule)
    if ["N-E1", "N-E2", "N-E3", "N-E4"].contains block.id then
      expectTrue (if rules.isEmpty then errors.isEmpty else errors.any (rules.contains ·))
        s!"{block.id}: expected `{block.expect}` through body typing, got {errors}"
    if rules.isEmpty then
      if errors.isEmpty then clean := clean + 1 else refused := refused + 1
    else if errors.isEmpty then silent := silent + 1
    else if errors.any (rules.contains ·) then listed := listed + 1
    else other := other + 1
  for id in contractCases do
    expectTrue (checked.contains id) s!"{id}: the contract error must be found before instantiation"
  note s!"Through name resolution: {accepted} positive cases, {early} early refusals, {later} negative cases left to later phases"
  note s!"Through body typing: {clean} positive cases without an error and {refused} refused; {listed} negative cases refused by a listed rule, {other} by another rule, {silent} without an error"
  expectTrue ((clean, refused, listed, other, silent) == (179, 0, 213, 0, 132))
    "the outcomes of the reference cases through body typing differ from the recorded counts"

/-- What body typing makes of each block of the oracles' file: the rules of its refusals, or
what its bodies wait for, or nothing. A block that waits is typed as far as its bodies go and
is not emitted: the stored form of an oracle's events, a commitment line, an `oracle def` and
the generated member `write` are not built. V-C2 waits in the library module of KZG, where a
point of a type member is scaled. -/
private def oracleBlocks : List (String × String) := [
  ("T-O1", "refused OR8"), ("T-O1b", "waits: the stored form of the events of an oracle (layer D)"),
  ("T-O2", "refused LN2"), ("T-O3", "refused LN2"), ("T-O4", "refused OR2"),
  ("T-O5", "waits: a call of an oracle function"),
  ("T-O6", "waits: the stored form of the events of an oracle (layer D)"),
  ("T-O7", "waits: the stored form of the events of an oracle (layer D)"),
  ("S-O2", "refused OR4"), ("S-O2b", "waits: the stored form of the events of an oracle (layer D)"),
  ("S-O2c", "refused OR3"), ("S-O4a", "refused LN3"), ("S-O4b", "refused LN2"),
  ("I-8b", "refused TY5"), ("I-6", "waits: the stored form of the events of an oracle (layer D)"),
  ("R-OR1a", "waits: the stored form of the events of an oracle (layer D)"),
  ("R-OR3a", "refused OR3"), ("R-OR3b", "refused OR3"), ("R-OR4a", "refused OR4"),
  ("R-OR8a", "refused OR8"),
  ("R-SX9a", "waits: the stored form of the events of an oracle (layer D)"),
  ("R-SX9g", "waits: the generated member `write` (§8)"),
  ("R-TY16a", "waits: the stored form of the events of an oracle (layer D)"),
  ("R-SC5e", "waits: the stored form of the events of an oracle (layer D)"),
  ("R-SC5f", "waits: the stored form of the events of an oracle (layer D)"),
  ("R-SC5g", "waits: the stored form of the events of an oracle (layer D)"),
  ("R-SC5h", "waits: the stored form of the events of an oracle (layer D)"),
  ("V-S9", "waits: the stored form of the events of an oracle (layer D)"),
  ("V-S10", "waits: the stored form of the events of an oracle (layer D)"),
  ("V-C1", "waits: the stored form of the events of an oracle (layer D)"),
  ("V-C2", "waits: a member of a sort of a type member of a module parameter, in the opaque typing (SP12)"),
  ("V-P1", "typed"),
  ("N-SX9a", "waits: the stored form of the events of an oracle (layer D)"),
  ("N-SP8c", "refused SP8")]

/-- Every block of the oracles' file, by its name, against `oracleBlocks`. -/
private def checkOracleBlocks (blocks : Array ParsedBlock) (load : Loader) : TestM Unit := do
  let context := Typing.withProtocolBodies {vocabulary}
  let mut seen := 0
  for pb in blocks do
    unless pb.fileName == "layer-d.txt" do continue
    if pb.block.expect.startsWith "skip" then continue
    seen := seen + 1
    let assembly ← assemble pb.inputs load
    let mut state : Compile.State := {}
    for phase in Driver.sourcePhases assembly do state := (phase.runIn context state).2
    for phase in #[Driver.types, Driver.defaults, Driver.defaultBodies] do
      state := (phase.runIn context state).2
    let rules := ((state.log.entries.filter (·.isError)).map (·.rule)).foldl
      (fun found rule => if found.contains rule then found else found.push rule) #[]
    let waits := state.results.roots.foldl (init := #[]) fun found (id, _) =>
      match state.results.body? id with
      | some (.waiting reason) =>
        -- a root whose signature waits for a body names the body's reason
        let reason := reason.replace "a type of the signature that is not evaluated here: " ""
        if found.contains reason then found else found.push reason
      | _ => found
    let outcome :=
      if !rules.isEmpty then s!"refused {" ".intercalate rules.toList}"
      else if !waits.isEmpty then s!"waits: {"; ".intercalate waits.toList}"
      else "typed"
    match oracleBlocks.lookup pb.block.id with
    | some expected =>
      expectTrue (outcome == expected) s!"{pb.block.id}: expected `{expected}`, got `{outcome}`"
    | none => failure s!"{pb.block.id}: a block of the oracles' file without a recorded outcome: `{outcome}`"
  expectTrue (seen == oracleBlocks.length)
    s!"the oracles' file has {seen} blocks that are run and {oracleBlocks.length} recorded outcomes"

/-- SC1 and SP11 distinguish a scheme's deployment arguments from the goal's spec values. -/
private def checkSchemeArguments (blocks : Array ParsedBlock) : TestM Unit := do
  let some pb := blocks.find? (fun pb => pb.fileName == "layer-b.txt" && pb.block.id == "N-SC1a")
    | failure "missing N-SC1a"
  let some source := pb.block.files[0]? | failure "empty N-SC1a"
  for (args, expected) in [("n = 8, e = 2", ["SP11"]), ("n = 8, spec e = 2", ["SC1"]), ("n = 8", [])] do
    let file := "scheme.zkc"
    let input := Syntax.parseString file (source.replace "n = 8, e = 2" args)
    let assembly := Id.run <| assemble #[⟨file, input⟩] fun _ => pure none
    let mut state : Compile.State := {}
    for phase in Driver.sourcePhases assembly do
      state := (phase.runIn {vocabulary} state).2
    let rules := (state.log.entries.filter (·.isError)).map (·.rule)
    expectTrue (rules.toList == expected) s!"N-SC1a with {args}: expected {expected}, got {rules}"

/-- Exercise the ordinary source pipeline and require admission of the named root,
or the precise refusal at body typing. A waiting body cannot satisfy a positive case. -/
private def checkProtocol (load : Loader) (name root source : String)
    (refusal : Option String := none) : TestM Unit := do
  let input : SourceInput := ⟨name, Syntax.parseString name source⟩
  let assembly ← assemble #[input] load
  let context := Typing.withProtocolBodies {vocabulary}
  let mut s : Compile.State := {}
  for phase in Driver.sourcePhases assembly do s := (phase.runIn context s).2
  s := (Typing.typeProgram.run context s).2
  let errors := s.log.entries.filter (·.isError)
  if let some rule := refusal then
    expectTrue (errors.map (·.rule) == #[rule]) s!"{name}: expected {rule}, got {errors.map (·.rule)}"
    return
  expectTrue errors.isEmpty s!"{name}: unexpected {errors.map (·.rule)}"
  let some (id, _) := s.results.roots.find? (fun (id, _) => Static.renderInstance s id == root)
    | failure s!"{name}: missing {root}"; return
  let .ok emission := Typing.emitRoot s id | failure s!"{name}: emission failed"; return
  expectTrue (emission.package ⟨[],[],[],[],[]⟩).checkEvidence.isOk s!"{name}: admission failed"

/-- These independent programs use facts about the current value. Change that
value or the required bound and the same pipeline must refuse the use. -/
private def checkCertifiedFacts (repository : Repository) (load : Loader) : TestM Unit := do
  for (id, before, after_, rule) in [
      ("facts-mut-guard", "    return x", "    x := 8\n    return x", "TY8"),
      ("loop-mut-size-guard", "    return xs", "    xs := []\n    return xs", "TY5"),
      ("facts-no-commutativity-recovery", "xs[1 + i]", "xs[2 + i]", "TY7")] do
    let path := repository.conformance / "independent" / "cases" / id / "main.zkc"
    let source ← IO.FS.readFile path
    checkProtocol load id "f" source
    checkProtocol load (id ++ "-changed") "f" (source.replace before after_) (some rule)

/-- The same guard is useful only at its evaluating role. Include a lower bound
and a relation to an unknown index, which carry more information than an exact size. -/
private def checkSendFacts (repository : Repository) (load : Loader) : TestM Unit := do
  let cases := readBlocks (← IO.FS.readFile (repository.conformance / "layer-a-types-facts.txt"))
  for (id, rule) in [("N-TY14e", none), ("V-H1", some "TY7"), ("I-4d", some "TY4"),
      ("V-F2", some "TY4")] do
    let some block := cases.find? (·.id == id) | failure s!"missing {id}"; continue
    let #[source] := block.files | failure s!"expected one source in {id}"; continue
    checkProtocol load id "X" source rule
  for (id, rule) in [("wire-fact-does-not-cross", none), ("wire-fact-missing-receiver-guard", some "TY7"),
      ("wire-explicit-refinement", none)] do
    let source ← IO.FS.readFile (repository.conformance / "independent" / "cases" / id / "main.zkc")
    checkProtocol load id "P" source rule
  let source (steps : List String) := String.intercalate "\n" <|
    ["module t", "protocol X roles(P,V,W)(xs:[nat] @P, ys:[nat] @P, k:nat @P):"] ++
    steps.map ("    " ++ ·)
  let send := "m <- send xs to V"
  let guarded := ["guard @P k < length(xs)", send]
  let loop := [send, "n @P = length(m)", "for i in 0..n:"]
  let bounded := ["guard @P length(xs) <= 8"] ++ loop
  let offset := ["guard @P length(xs) <= 8", send, "n @P = length(m)", "guard @P k <= n", "for i in k..n:"]
  for (name, steps, rule) in [
      ("index", guarded ++ ["z @P = m[k]"], none),
      ("second-send", guarded ++ ["n <- send m from P to V", "z @P = n[k]"], none),
      ("lower-bound", ["guard @P 7 < length(xs)", send, "z @P = m[3]"], none),
      ("different-subject", ["guard @P k < length(xs)", "m <- send ys to V", "z @P = m[k]"], some "TY7"),
      ("stronger-index", guarded ++ ["z @P = m[k + 1]"], some "TY7"),
      ("bounded-loop", bounded ++ ["    z @P = xs[i]"], none),
      ("other-loop-subject", bounded ++ ["    z @P = ys[i]"], some "TY7"),
      ("offset-loop", offset ++ ["    z @P = xs[i]"], none),
      ("offset-past-end", offset ++ ["    z @P = xs[i + 1]"], some "TY7"),
      ("unbounded-loop", loop ++ ["    guard @P i < n else refused"], some "CT4"),
      ("forward-after-guard", [send, "guard @V 3 < length(m)", "n <- send m from V to W", "z @V = n[3]"], none),
      ("forward-without-guard", ["guard @P 3 < length(xs)", send, "n <- send m from V to W", "z @V = n[3]"],
        some "TY7"),
      ("multicast-peer", ["m <- send xs to V, W", "guard @V 3 < length(m)", "z @W = m[3]"], some "TY7"),
      ("arm-local", ["if k < length(xs):", "    guard @P true", send, "z @P = m[k]"], some "TY7"),
      ("independent-receives", [send, "guard @V length(m) == 8", "n <- send xs to V", "z @V = n[7]"],
        some "TY7"),
      ("receiver-only", [send, "guard @V length(m) == 8", "z @P = m[7]"], some "TY7")
      ] do
    checkProtocol load name "X" (source steps) rule

/-- A clause applies a relation as an expression does. A `where` on the head of the relation
is a condition of the clause (SP4), at the values of the protocol's instance and at the values
of the relation's own proof arguments; the operands have the types of the relation's
parameters; and the body of the relation is typed. So for a `proves` clause, and for the source
of a `reduces` clause. -/
private def checkClauseApplications (repository : Repository) (load : Loader) : TestM Unit := do
  let source (relation : String) (clause : String) (result : String := "") := "\n".intercalate [
    "module t", "type F = primitive(\"bls12-381.fr\")", "type K = primitive(\"koala-bear\")",
    "section <n: nat>:", "    " ++ relation,
    s!"    protocol Count roles(P, V)(xs: [F; n] @(P, V)){result}:",
    "        z <- draw index<n> from V to P", "        guard @V xs[z] == 0",
    (if result.isEmpty then "" else "        return xs"),
    "    spec for Count:", "        " ++ clause,
    "scheme Checked = Count<8>:", "    prover P", "    construction interactive", ""]
  let formula := "(∑ i ∈ 0..n, if xs[i] == 0 then 0 else 1) <= 1"
  let bounded := "(∑ i ∈ 0..n, if xs[i] == 0 then 0 else 1) <= e"
  let proves := "proves @V Near(xs)"
  for (name, relation, clause, rule) in [
      ("clause", s!"relation Near(xs: [F; n]): {formula}", proves, none),
      ("clause-where-holds", s!"relation Near(xs: [F; n]) where (n <= 8): {formula}", proves, none),
      ("clause-where-fails", s!"relation Near(xs: [F; n]) where (n <= 3): {formula}", proves, some "SP4"),
      ("clause-proof-argument-holds", s!"relation Near<spec e: nat>(xs: [F; n]) where (e <= 3): {bounded}",
        "proves @V Near<spec e = 3>(xs)", none),
      ("clause-proof-argument-fails", s!"relation Near<spec e: nat>(xs: [F; n]) where (e <= 3): {bounded}",
        "proves @V Near<spec e = 4>(xs)", some "SP4"),
      ("clause-operand-type", s!"relation Near(xs: [K; n]): {formula}", proves, some "TY5"),
      ("clause-body", "relation Near(xs: [F; n]): xs", proves, some "TY5")] do
    checkProtocol load name "Count<8>" (source relation clause) rule
  -- the source of a `reduces` clause
  let reduces := "reduces @V Near(xs) to Near(ys)"
  let result := " -> ys: [F; n] @(P, V)"
  for (name, relation, rule) in [
      ("reduces-where-holds", s!"relation Near(xs: [F; n]) where (n <= 8): {formula}", none),
      ("reduces-where-fails", s!"relation Near(xs: [F; n]) where (n <= 3): {formula}", some "SP4")] do
    checkProtocol load name "Count<8>" (source relation reduces result) rule
  -- the two reference cases: one is refused where the protocol is typed; the other is typed and
  -- admitted, and its rule refuses where a goal gives the value
  let blocks := readBlocks (← IO.FS.readFile (repository.conformance / "layer-b.txt"))
  for (id, rule) in [("N-SX3c", some "SP4"), ("N-GL2d", none)] do
    let some block := blocks.find? (·.id == id) | failure s!"missing {id}"; continue
    let #[text] := block.files | failure s!"expected one source in {id}"; continue
    checkProtocol load id "Count<8>" text rule

/-- Static inference through a type of a module that an import fixed: the arguments that the
import gives the module are the module's, and those written on the type are its own. `Outputs`
of the GKR example takes `c: Circuit<d, w>` with `Circuit` imported from `circuits::layered<F>`;
applied in a specification function, its `d` and `w` are found. -/
private def checkInferenceThroughImport (repository : Repository) (load : Loader) : TestM Unit := do
  let example_ ← IO.FS.readFile (repository.examples / "gkr_example.zkc")
  let imported := "use gkr<Fr>::{Gkr}"
  unless (example_.splitOn imported).length == 2 do
    failure "the GKR example does not import as this check expects"; return
  let source := example_.replace imported
      "use gkr<Fr>::{Gkr, Outputs}\nuse circuits::layered<Fr>::{Circuit}" ++
    "\nspec def applied(c: Circuit<d = 4, w = 2>, inputs: [Fr; 4], outputs: [Fr; 4]) -> bool:\n" ++
    "    Outputs(c, inputs, outputs)\n"
  checkProtocol load "inference-through-import" "Gkr<Fr, 4, 2>" source

/-- Read the two SX7 tables as rendered. A missing, extra or reordered property, a
different audience, or a drift in stage or construction is observable here. -/
private def checkProperties (repository : Repository) : TestM Unit := do
  let table (file heading : String) : TestM (List String) := do
    let source ← IO.FS.readFile (repository.language / file)
    let some section_ := (source.splitOn heading)[1]? | return []
    return (((section_.splitOn "\n\n").head!.splitOn "\n").filter (·.startsWith "| `"))
  let catalog := Zkc.Security.properties.toList
  let actual ← table "CORE-LIBRARY.md" "| Property | Honest side | Clause it needs |"
  let expected := catalog.map fun p =>
    s!"| `{p.name}` | {p.honestSide.description} | {p.clause.description} | {", ".intercalate p.stages} | {", ".intercalate p.constructions} |"
  expectTrue (actual == expected) "security vocabulary rows differ from the Lean declarations"
  let clauses ← table "LANGUAGE.md" "| Property | Hypotheses | Conclusion |"
  expectTrue (clauses.map (fun row => (row.splitOn "`")[1]!) == catalog.map (·.name))
    "SX7 clause interpretations differ from the security vocabulary"

def suite (repository : Repository) (fixtures? : Option SharedFixtures := none) : TestM Unit := do
  let load ← makeLoader repository fixtures?
  let blocks ← match fixtures? with
    | some f => liftM f.conformanceBlocks.get
    | none => liftM (loadConformanceBlocks repository)
  checkProperties repository
  checkCertifiedFacts repository load
  checkSendFacts repository load
  checkClauseApplications repository load
  checkInferenceThroughImport repository load
  for (call, rule) in [
      ("Child(a, spec bound = a, spec bound = a)", some "SX4"),
      ("Child(a, spec bound = a; spec bound = a)", some "SX3"),
      ("Child(spec bound = a, a)", some "RM3"),
      ("Child(spec bound = a, a = a)", some "RM3"),
      ("Child(a, spec bound = a) @(P = P, P = V, V = V, V = P)", some "RM1"),
      ("Child(a, spec bound = a) @(P = V, P = P, V = P, V = V)", some "RM1"),
      ("Child(a, spec bound = a)", none)] do
    checkProtocol load call "Caller" ("\n".intercalate [
      "module t", "protocol Child roles(P, V)(spec bound: bool, a: bool @P):",
      "    m <- send a to V", "protocol Caller roles(P, V)(a: bool @P):",
      "    " ++ call, ""]) rule
  checkConformanceBlocks blocks load
  checkOracleBlocks blocks load
  checkSchemeArguments blocks

end Zkc.Tests.Frontend.SourceConformance
