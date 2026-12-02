"""Check the source exporter, its issued theorem, and independently falsifiable controls."""

from concurrent.futures import ThreadPoolExecutor
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[3]
COMPILER = ROOT / "lean/compiler/.lake/build/bin/zkc-knowledge"
SOURCE = ROOT / "examples/schnorr.zkc"
ENTRY = ROOT / "examples/schnorr_example.zkc"
CHAUM_PEDERSEN = ROOT / "examples/chaum_pedersen.zkc"
CONTROL = Path(__file__).with_name("WrittenKnowledgeControls.lean.in")
CONSUMER = Path(__file__).with_name("AdmittedConsumer.lean.in")
AUDIT = Path(__file__).with_name("AuditWritten.lean")


def _workers(cap=8):
    raw = os.environ.get("ZKC_KNOWLEDGE_JOBS")
    if raw and raw.isdigit() and int(raw) > 0:
        return int(raw)
    return min(cap, max(1, os.cpu_count() or 4))


def isolated_lake_env(*, clear_lean_path=False):
    """Environment for ephemeral Lake builds that must never read or write the shared artifact cache."""
    env = dict(os.environ)
    env["LAKE_ARTIFACT_CACHE"] = "false"
    env["LAKE_RESTORE_ARTIFACTS"] = "false"
    env["LAKE_CACHE_DIR"] = ""
    if clear_lean_path:
        env.pop("LEAN_PATH", None)
    return env


def run(command, *, failure=None, cwd=None, env=None):
    result = subprocess.run(command, text=True, capture_output=True, cwd=cwd, env=env)
    output = result.stdout + result.stderr
    if failure is None:
        if result.returncode or "declaration uses `sorry`" in output or "sorryAx" in output:
            raise RuntimeError(f"{command}\n{result.stdout}{result.stderr}")
    elif result.returncode == 0 or failure not in output:
        raise RuntimeError(f"expected {failure!r} from {command}\n{result.stdout}{result.stderr}")
    return output


def replace_once(text, original, replacement):
    if text.count(original) != 1:
        raise ValueError(f"expected exactly one source occurrence of {original!r}")
    return text.replace(original, replacement)


def write_manifest(formal: Path, work: Path):
    """Write a resolved lake-manifest.json directly from the formal package's manifest,
    avoiding a slow `lake update` invocation."""
    theirs = json.loads((formal / "lake-manifest.json").read_text())
    inherited = []
    for pkg in theirs.get("packages", []):
        entry = dict(pkg)
        if entry.get("type") == "path" and "dir" in entry:
            directory = Path(entry["dir"])
            if not directory.is_absolute():
                entry["dir"] = str((formal / directory).resolve())
        entry["inherited"] = True
        inherited.append(entry)
    own = {
        "type": "path",
        "scope": "",
        "name": "zkc_formal",
        "manifestFile": "lake-manifest.json",
        "inherited": False,
        "dir": str(formal.resolve()),
        "copy": False,
        "configFile": "lakefile.toml",
    }
    manifest = {
        "version": theirs.get("version", "1.3.0"),
        "packagesDir": str((formal / ".lake/packages").resolve()),
        "packages": [own, *inherited],
        "name": "written_controls",
        "lakeDir": ".lake",
        "fixedToolchain": False,
    }
    (work / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")


def source_consumer(name, fixture):
    """Independent expectations for the two fixed source files and their three public roots."""
    if fixture == "Baseline":
        fields = ["s.src_base", "s.src_point"]
        history, history_ty = "Bool", "pointTy"
        addresses = "⟨2⟩ ⟨3⟩ ⟨6⟩"
    elif fixture in ("SameLog", "RolesReversed"):
        fields = ["s.src_g", "s.src_h", "s.src_u", "s.src_v"]
        history = "Bool × Bool × Unit"
        history_ty = "(.tuple (.cons pointTy (.cons pointTy .nil)))"
        addresses = "⟨4⟩ ⟨6⟩ ⟨9⟩"
    else:
        raise ValueError(f"unknown source fixture {fixture!r}")

    def inputs(last):
        result = f"(.cons {last} .nil)"
        for field in reversed(fields):
            result = f"(.cons {field} {result})"
        return result

    values = {
        "CERTIFICATE_NAMESPACE": name,
        "SOURCE_HISTORY_TY": history_ty,
        "SOURCE_HISTORY": history,
        "SOURCE_ADDRESSES": addresses,
        "SOURCE_PROVER": "1" if fixture == "RolesReversed" else "0",
        "SOURCE_VERIFIER": "0" if fixture == "RolesReversed" else "1",
        "SOURCE_INPUTS": inputs("()"),
        "SOURCE_RELATION": inputs("w"),
        "SOURCE_EXTRACTOR": inputs("[(a,l.challenge,l.suffix,()),(a,r.challenge,r.suffix,())]"),
    }
    consumer = CONSUMER.read_text()
    for key, value in values.items():
        consumer = consumer.replace(key, value)
    return consumer


def run_parallel(tasks, *, max_workers=None):
    workers = min(max_workers or _workers(), max(1, len(tasks)))
    if workers <= 1 or len(tasks) <= 1:
        return [fn() for fn in tasks]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(fn) for fn in tasks]
        return [fut.result() for fut in futures]


def check(work):
    names = ["Baseline", "Renamed", "Zero", "OtherRelation", "OtherVerifier", "Simulator", "Swapped",
             "SameLog", "RolesReversed", "Reordered", "MissingGuard", "ScalarGuard", "NativeOnly",
             "ProjectedGuards", "RunLength", "Context", "Named", "NamedArguments", "ReversedNumerator",
             "PrivateControl"]
    formal = (ROOT / "lean/formal").resolve()
    (work / "lean-toolchain").write_text((formal / "lean-toolchain").read_text())
    (work / "lakefile.toml").write_text(
        'name = "written_controls"\n'
        'enableArtifactCache = false\n'
        f'packagesDir = {json.dumps(str(formal / ".lake/packages"))}\n'
        '[[require]]\nname = "zkc_formal"\n' + f'path = {json.dumps(str(formal))}\n'
        '[[lean_lib]]\nname = "Variants"\n' + f'roots = {json.dumps([*names, "AuditLocal", "AuditVendor", "Checks", "OddFork"])}\n'
    )
    write_manifest(formal, work)

    default_entry = ENTRY.read_text()
    original = SOURCE.read_text()
    same_log = CHAUM_PEDERSEN.read_text()
    counter = itertools.count()
    gen_root = work / "_gen"
    gen_root.mkdir(parents=True, exist_ok=True)

    def generate_isolated(source, proof=True, failure=None, *, same_log_flag=False,
                          namespace=None, scheme=None, goal=None, clause=None,
                          entry_text=None):
        sub = gen_root / f"case_{next(counter)}"
        sub.mkdir(parents=True, exist_ok=True)
        selected_entry = sub / (CHAUM_PEDERSEN.name if same_log_flag else ENTRY.name)
        if same_log_flag:
            selected_input = selected_entry
            selected_input.write_text(source)
        else:
            selected_entry.write_text(default_entry if entry_text is None else entry_text)
            selected_input = sub / SOURCE.name
            selected_input.write_text(source)
        flags = [] if proof else ["--target-only"]
        if namespace:
            flags.extend(["--namespace", namespace])
        if goal:
            flags.extend(["--goal", goal])
        if clause:
            flags.extend(["--clause", clause])
        subject = [] if goal else [scheme or ("SameLogProof" if same_log_flag else "Proof")]
        out = run([COMPILER, *flags, selected_entry, ROOT, *subject], failure=failure)
        return out, selected_input

    def generate(source, proof=True, failure=None, *, same_log=False, namespace=None,
                 scheme=None, goal=None, clause=None, entry_text=None):
        out, _ = generate_isolated(
            source, proof, failure, same_log_flag=same_log, namespace=namespace,
            scheme=scheme, goal=goal, clause=clause, entry_text=entry_text,
        )
        return out

    # Prepare all source variants upfront.
    private_control = replace_once(original, "    nonce @P <- sample", """    if scalar == 0:
        guard @P scalar == scalar
    for i in 0..2:
        salt @P <- sample G::Scalar
    nonce @P <- sample""")
    private_control = replace_once(private_control, "    proves DLog",
                                   "    proves @P local_check: scalar == scalar\n    proves DLog")

    renamed = replace_once(original, "    response <- send", "    #[site(response)]\n    local_response <- send")
    renamed = replace_once(renamed, "@V base * response ==", "@V base * local_response ==")

    clause = "knowledge DLog(base, point) by response_difference"
    named_args = replace_once(original, clause, "knowledge DLog(point = point, base = base) by response_difference")
    swapped = replace_once(original, clause, "knowledge DLog(point, base) by response_difference")
    swapped = replace_once(swapped, "    guard gap != 0", "    guard point == base * 0\n    guard gap != 0")
    zero = replace_once(original, "spec for Schnorr:", """pub def zero_result<G: PrimeOrderGroup>(
    base: G, point: G, runs: Schnorr<G>::Runs<2>
) -> G::Scalar:
    return 0

spec for Schnorr:""")
    zero = replace_once(zero, clause, "knowledge DLog(base, point) by zero_result")
    reversed_numerator = replace_once(original, "runs[0].response - runs[1].response",
                                      "runs[1].response - runs[0].response")
    other_relation = replace_once(original, "    point == base * scalar", "    point != base * scalar")
    other_verifier = replace_once(original, "guard @V base * response == commitment + point * challenge",
                                  "guard @V base * response == base * response")
    simulator = replace_once(original, "inputs.base * response - inputs.point * coins.challenge",
                             "inputs.point * response - inputs.base * coins.challenge")

    roles_reversed = replace_once(same_log, "roles(P, V)", "roles(V, P)")
    roles_reversed = replace_once(roles_reversed, "    construction derived", "    prover P\n    construction derived")
    second_guard = "        guard @V h * z == b + v * c\n"
    first_guard = "        guard @V g * z == a + u * c\n"
    reordered = replace_once(same_log, first_guard + second_guard, second_guard + first_guard)
    missing = replace_once(same_log, second_guard, "")
    scalar_guard = replace_once(same_log, second_guard, second_guard + "        guard @V z == c\n")

    projected = replace_once(same_log, first_guard, "        guard @P x == x\n        guard @(P, V) c == c\n" + first_guard)
    projected = replace_once(projected, "        #[site(commitment)]\n", "")
    projected = replace_once(projected, "    construction derived", "    prover P\n    construction derived")
    projected = replace_once(projected, "        proves SameLog", "        proves @V SameLog")
    sized = replace_once(same_log, "        difference =", "        n = length(runs)\n        difference =")

    native_only = replace_once(original, "return (runs[0].response - runs[1].response) / gap",
                               "return runs[0].response + runs[1].response")

    first = "knowledge first: DLog(base, point) by zero_result"
    second = "knowledge second: ((DLog(base, point))) by response_difference"
    labelled = replace_once(zero, clause.replace("response_difference", "zero_result"), first + "\n    " + second)
    goals = "\ngoal chosen = special_soundness(Proof, stage = written, clause = second)\n"

    # Phase 1: generate all 20 variant modules in parallel.
    module_specs = [
        ("Baseline", original, True, False, {}),
        ("PrivateControl", private_control, True, False, {}),
        ("Renamed", renamed, False, False, {}),
        ("NamedArguments", named_args, True, False, {}),
        ("Swapped", swapped, False, False, {}),
        ("ReversedNumerator", reversed_numerator, False, False, {}),
        ("Zero", zero, False, False, {}),
        ("OtherRelation", other_relation, False, False, {}),
        ("OtherVerifier", other_verifier, False, False, {}),
        ("Simulator", simulator, False, False, {}),
        ("SameLog", same_log, True, True, {}),
        ("RolesReversed", roles_reversed, True, True, {}),
        ("Reordered", reordered, True, True, {}),
        ("MissingGuard", missing, False, True, {}),
        ("ScalarGuard", scalar_guard, True, True, {}),
        ("ProjectedGuards", projected, True, True, {}),
        ("RunLength", sized, False, True, {}),
        ("NativeOnly", native_only, False, False, {}),
        ("Context", original, True, False, {"scheme": "Signature"}),
        ("Named", labelled, True, False, {"goal": "chosen", "entry_text": default_entry + goals}),
    ]

    def build_module(spec):
        name, src, proof, is_same_log, extra = spec
        generated = generate(src, proof, same_log=is_same_log, namespace=name, **extra)
        (work / f"{name}.lean").write_text(generated)
        return name, generated

    generated_map = dict(run_parallel([lambda s=s: build_module(s) for s in module_specs]))
    base = generated_map["Baseline"]
    same_log_module = generated_map["SameLog"]
    zero_text = generated_map["Zero"]
    proof = generated_map["ProjectedGuards"]
    native_target = generated_map["NativeOnly"]

    for name in ["DLog", "response_difference", "commitment", "challenge", "response"]:
        if f'("{name}",' not in base:
            raise RuntimeError(f"missing source provenance for {name}")
    if '("zero_result",' not in zero_text:
        raise RuntimeError("the clause did not select its replacement extractor")
    if '("site1",' not in proof:
        raise RuntimeError("the generated Run lost its unnamed commitment")
    if "def compiledObligation" not in native_target or "def extractor {" in native_target:
        raise RuntimeError("native-only target must use the ordinary function meaning")

    # Phase 2: write Checks, OddFork, AuditVendor, AuditLocal and build with Lake (parallel across modules).
    controls = work / "Checks.lean"
    imports = [f"public import {name}" for name in [*names, "ZkcFormal.Written.FiniteModel"]]
    controls.write_text("\n".join(["module", "", *imports, "", CONTROL.read_text(),
                                   *(source_consumer(name, fixture) for name, fixture in
                                     [("Baseline", "Baseline"), ("SameLog", "SameLog"), ("Context", "Baseline"),
                                      ("Named", "Baseline"), ("NamedArguments", "Baseline"), ("RolesReversed", "RolesReversed")]),
                                   """
open ZkcFormal.Written.FiniteModel in
example (s : Context.PublicStatement model) :
    model.Val (.seq (.fin 256) none) × model.Val (.seq (.fin 256) none) :=
  (s.src_message, s.src_domain)
open ZkcFormal.Written.FiniteModel in
example : ¬ (Context.PublicStatement.mk (M := model) true false [256] []).Valid := by
  intro h
  exact (Nat.lt_irrefl 256) (h.2.2.1.1 256 (by simp))
example : Named.selectedScheme = "Proof" ∧ Named.selectedGoal = some "chosen" ∧
    Named.selectedStage = "written" ∧ Named.selectedClause = some "second" ∧
    Named.uncoveredClauses.any (fun x => x.1 == "knowledge" && x.2.1 == some "first") := by decide
"""]))
    (work / "OddFork.lean").write_text(Path(__file__).with_name("OddFork.lean.in").read_text())
    (work / "AuditVendor.lean").write_text("module\npublic import Baseline\n"
        "namespace AuditVendor\nprivate axiom extra : False\n"
        "public theorem exported : False := extra\nend AuditVendor\n")
    (work / "AuditLocal.lean").write_text("module\npublic import AuditVendor\n"
        "public theorem AuditLocal.fromExternal : False := AuditVendor.exported\n")
    lake_env = isolated_lake_env(clear_lean_path=True)
    run(["lake", "-q", "build", "+AuditLocal", "+Checks", "+OddFork"], cwd=work, env=lake_env)

    # Query LEAN_PATH once so direct `lean` invocations avoid repeated `lake` workspace loading.
    lean_path = run(["lake", "-q", "env", "printenv", "LEAN_PATH"], cwd=work, env=lake_env).strip()
    lean_env = {**lake_env, "LEAN_PATH": lean_path}

    # Phase 3: run AuditWritten, all 11 Lean rejection controls, and all CLI refusal controls in parallel!
    audit_output = [None]

    def run_audit():
        audit_output[0] = run(["lean", str(AUDIT)], cwd=work, env=lean_env)

    lean_checks = [run_audit]

    def add_lean_check(idx, content, *, failure=None, must_contain=None):
        def _task(idx=idx, content=content, failure=failure, must_contain=must_contain):
            target = work / f"Rejected_{idx}.lean"
            target.write_text(content)
            out = run(["lean", str(target)], failure=failure, cwd=work, env=lean_env)
            if must_contain is not None and must_contain not in out:
                raise RuntimeError("residual proof failure did not identify the source module")
        lean_checks.append(_task)

    rej_idx = itertools.count()
    for name, issued in [("Baseline", base), ("SameLog", same_log_module)]:
        weakened = issued.split("theorem certified_core_admitted {", 1)[0]
        weakened = replace_once(weakened, "public import ZkcFormal.Written.GroupReplay",
                                "public import ZkcFormal.Written.GroupReplay\npublic import ZkcFormal.Written.FiniteModel")
        weakened += f"theorem certified_source_admitted : True := trivial\nend «{name}»\n"
        add_lean_check(next(rej_idx), weakened + source_consumer(name, name), failure="Function expected")

    reindexed = Path(__file__).with_name("ReindexedConsumer.lean.in").read_text()
    add_lean_check(next(rej_idx), reindexed)
    add_lean_check(next(rej_idx), reindexed + source_consumer("Reindexed", "Baseline"), failure="mismatch")

    prefix = base.split("theorem certified (", 1)[0]
    damaged = replace_once(prefix, "return (← divide ops (ops.sub left.suffix right.suffix) local0)",
                           "return ops.zero")
    add_lean_check(next(rej_idx), damaged + "\nend Baseline\n", failure="WK-PROOF")

    def add_residual_check(changed, is_same_log):
        i1 = next(rej_idx)
        i2 = next(rej_idx)
        def _task():
            generated, src_path = generate_isolated(changed, same_log_flag=is_same_log)
            correspondences = generated.split("theorem certified (", 1)[0]
            f1 = work / f"Rejected_{i1}.lean"
            f1.write_text(correspondences + "\nend WrittenKnowledge\n")
            run(["lean", str(f1)], cwd=work, env=lean_env)
            f2 = work / f"Rejected_{i2}.lean"
            f2.write_text(generated)
            diagnostic = run(["lean", str(f2)], failure="WK-PROOF", cwd=work, env=lean_env)
            if str(src_path) not in diagnostic:
                raise RuntimeError("residual proof failure did not identify the source module")
        lean_checks.append(_task)

    for changed, is_same_log in [(zero, False), (other_verifier, False), (missing, True)]:
        add_residual_check(changed, is_same_log)

    # All CLI refusal and selection controls.
    cli_checks = []

    cli_checks.append(lambda: generate(replace_once(private_control, "proves @P local_check", "proves @V local_check"), failure="SX6"))
    cli_checks.append(lambda: generate(replace_once(private_control, "proves @P local_check: scalar == scalar",
                                                    "proves local_check: base == base"), failure="SX6"))
    cli_checks.append(lambda: generate(replace_once(original, "    nonce @P <- sample", """    for i in 0..2:
        guard @V base == base
    nonce @P <- sample"""), proof=False, failure="unsupported verifier control flow"))

    handles = replace_once(original, "module schnorr", """module schnorr
use zkc::oracle::data as contents
use zkc::oracle::{Kind}""") + """
protocol Probe<K: Kind> roles(P, V)(h: Oracle<K> @P -> V):
    guard @P true
spec for Probe:
    proves @V contents(h) == contents(h)
"""
    cli_checks.append(lambda: generate(handles, proof=False))
    cli_checks.append(lambda: generate(replace_once(handles, "proves @V contents", "proves @P contents"), proof=False, failure="SX6"))

    for args in ("base = base, base = point", "point = point, missing = base"):
        cli_checks.append(lambda args=args: generate(replace_once(original, clause, f"knowledge DLog({args}) by response_difference"), failure="FN6"))
    cli_checks.append(lambda: generate(replace_once(original, clause, clause + '\n    knowledge DLog(base = base, base = point) by external("other")'), failure="FN6"))
    cli_checks.append(lambda: generate(native_only, failure="WK-PROOF"))

    def check_labelled():
        selected_first = generate(labelled, proof=False, clause="first", entry_text=default_entry + goals)
        if '("zero_result",' not in selected_first:
            raise RuntimeError("first label failed to select the distinct extractor")
    cli_checks.append(check_labelled)
    cli_checks.append(lambda: generate(labelled, proof=False, failure="WK-CLAUSE", entry_text=default_entry + goals))
    cli_checks.append(lambda: generate(labelled, proof=False, clause="absent", failure="WK-CLAUSE", entry_text=default_entry + goals))
    for old, new in [("stage = written", "stage = derived"), ("special_soundness(Proof", "knowledge_soundness(Proof")]:
        cli_checks.append(lambda old=old, new=new: generate(labelled, proof=False, goal="chosen", failure="WK-GOAL",
                                                            entry_text=default_entry + goals.replace(old, new)))

    secondary_entry = default_entry + """
module secondary:
    scheme Proof = Schnorr<G1>:
        construction interactive
        prover P
    goal fork = special_soundness(Proof, stage = written)
"""
    for selector in ("scheme", "goal"):
        short = "Proof" if selector == "scheme" else "fork"
        outer = f"schnorr_example::{short}"
        inner = f"schnorr_example::secondary::{short}"
        def check_ambiguous(selector=selector, short=short, outer=outer, inner=inner):
            ambiguous = generate(original, proof=False, failure=f"ambiguous {short}",
                                 entry_text=secondary_entry, **{selector: short})
            if outer not in ambiguous or inner not in ambiguous:
                raise RuntimeError(f"missing qualified choices for {short}")
        cli_checks.append(check_ambiguous)
        for query, expected in [(outer, outer), (inner, inner), (f"secondary::{short}", inner)]:
            def check_qualified(selector=selector, query=query, expected=expected):
                rendered = generate(original, proof=False, entry_text=secondary_entry, **{selector: query})
                field = f'selectedSchemePath : String := "{expected}"' if selector == "scheme" else (
                    f'selectedGoalPath : Option String := (some "{expected}")')
                if field not in rendered:
                    raise RuntimeError(f"{query} selected the wrong declaration")
                scheme_path = expected.rsplit("::", 1)[0] + "::Proof"
                if selector == "goal" and f'selectedSchemePath : String := "{scheme_path}"' not in rendered:
                    raise RuntimeError(f"{query} selected a scheme from another namespace")
            cli_checks.append(check_qualified)

    for source, diagnostic in [
        (replace_once(original, "Schnorr<G>::Runs<2>", "Schnorr<G>::Runs<3>"), "WK-VIEW"),
        (replace_once(original, "    nonce @P <- sample G::Scalar",
                      "    secret_coin @V <- sample G::Scalar\n    nonce @P <- sample G::Scalar"), "WK-VIEW"),
        (replace_once(original, "zero_knowledge honest: by simulate using coins",
                      "zero_knowledge honest: by DLog using coins"), "SX6"),
        (replace_once(original, clause, clause + '\n    knowledge DLog(base) by external("other")'), "SX3"),
        (replace_once(original, "pub def response_difference", "pub spec def response_difference"), "SX6"),
        (replace_once(original, "spec for Schnorr:", "spec for response_difference:\n    requires false\n\nspec for Schnorr:"), "WK-CLAUSE"),
        (replace_once(original, "runs[0].challenge", "runs[2].challenge"), "TY7"),
        (replace_once(original, clause, clause + "\n    " + clause), "WK-CLAUSE"),
        (replace_once(original, "    response <- send", "    #[site(challenge)]\n    response <- send"), "EV3"),
    ]:
        cli_checks.append(lambda s=source, d=diagnostic: generate(s, proof=False, failure=d))

    def add_reject_both(source, diagnostic, **selection):
        for proof_mode in (False, True):
            cli_checks.append(lambda s=source, pm=proof_mode, d=diagnostic, sel=selection:
                              generate(s, pm, failure=d, **sel))

    specialized = replace_once(same_log, "{Fr, G1}", "{Fr, G1, G2}\nuse chaum_pedersen::ChaumPedersen<G2> as Alternate")
    specialized = replace_once(specialized, "runs: ChaumPedersen::Runs", "runs: Alternate::Runs")
    line, column = next((i, text.index("Alternate::Runs<2>") + 1)
                        for i, text in enumerate(specialized.splitlines(), 1) if "Alternate::Runs<2>" in text)
    type_span = f"{line}:{column}-{line}:{column + len('Alternate::Runs<2>')}"
    add_reject_both(specialized, f"{type_span}: WK-VIEW: different protocol specialization", same_log=True)
    cli_checks.append(lambda: generate(replace_once(specialized, "ChaumPedersen<G2> as Alternate", "ChaumPedersen<G1> as Alternate"), same_log=True))

    for source, diagnostic in [
        (replace_once(same_log, "    protocol ChaumPedersen", "    spec protocol ChaumPedersen"), "WK-ROOT"),
        (replace_once(same_log, "    construction derived", "    prover V\n    construction derived"), "SC3"),
        (replace_once(same_log, "    construction derived", "    prover P\n    prover P\n    construction derived"), "SC3"),
        (replace_once(same_log, "    construction derived", "    ideal V\n    construction derived"), "WK-VIEW"),
        (replace_once(same_log, "    construction derived", "    offline P\n    construction derived"), "WK-VIEW"),
        (replace_once(same_log, "construction derived(HashChain<Keccak256, Fr>)", "construction interactive"), "SC3"),
        (replace_once(same_log, "        proves SameLog", "        proves @P SameLog"), "SX6"),
        (replace_once(same_log, "        knowledge SameLog", "    spec for ChaumPedersen:\n        knowledge SameLog"), "SX5"),
        (replace_once(same_log, "runs[0].c", "runs[0].1"), "TY7"),
        (replace_once(same_log, "runs[0].c", "runs[0][1]"), "NL6"),
        (replace_once(same_log, "runs[0].c", "runs.0.c"), "TY7"),
        (replace_once(same_log, "        r @P <- sample G::Scalar", "        r @P <- sample G::Scalar\n        #[site(second)]\n        r @P <- sample G::Scalar"), "NL2"),
        (replace_once(projected, "        c <- draw", "        #[site(site1)]\n        c <- draw"), "WK-VIEW"),
    ]:
        add_reject_both(source, diagnostic, same_log=True)

    add_reject_both(original, "WK-NAMESPACE", namespace="Broken.name")
    add_reject_both(original, "SX5", entry_text=default_entry + "\nspec for Schnorr:\n    requires false\n")

    library_scheme = replace_once(original, "module schnorr\n", "module schnorr\nuse zkc::curves::bls12_381::{G1}\n")
    library_scheme += "\nscheme Proof = Schnorr<G1>:\n    construction interactive\n    prover P\n"
    cli_checks.append(lambda: generate(library_scheme))
    add_reject_both(library_scheme, "WK-ROOT", entry_text="module schnorr_example\nuse schnorr::{Schnorr}\n")

    # Run Lean checks (bounded to 6 workers for RAM) and fast CLI checks!
    run_parallel(lean_checks, max_workers=_workers(cap=6))
    print(audit_output[0], end="", flush=True)
    print("Checked both admitted certificates, permitted forks, and four source counterexamples.", flush=True)
    run_parallel(cli_checks, max_workers=_workers(cap=8))
    print("Rejected false certificates, incompatible views, duplicate clauses and duplicate sites.", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="zkc-written-") as directory:
        check(Path(directory))
