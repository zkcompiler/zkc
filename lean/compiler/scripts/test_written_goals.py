"""Exercise goal selection, aggregation and exported challenges through zkc-check."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from textwrap import indent
import threading


PKG = Path(__file__).resolve().parent.parent
CHECKER = PKG / ".lake" / "build" / "bin" / "zkc-check"
LIBRARIES = PKG.parent.parent / "libraries"


def _workers():
    for var in ("ZKC_GOAL_JOBS", "ZKC_JOBS"):
        raw = os.environ.get(var)
        if raw and raw.isdigit() and int(raw) > 0:
            return int(raw)
    return min(8, max(1, os.cpu_count() or 4))


_SUBPROCESS_SEM = threading.Semaphore(_workers())


def _run_all(tasks):
    """Run independent callables concurrently and re-raise the first failure."""
    if len(tasks) <= 1:
        for fn in tasks:
            fn()
        return
    with ThreadPoolExecutor(max_workers=min(_workers(), len(tasks))) as pool:
        futures = [pool.submit(fn) for fn in tasks]
        for fut in futures:
            fut.result()


def _subdir(work, name):
    path = work / name
    path.mkdir(parents=True, exist_ok=True)
    return path

SOURCE = """module sibling
use zkc::security::{soundness}
def custom(x: bool) -> bool = primitive("project.custom")
relation IsSet(x: bool): x
relation Other(x: bool): custom(x)
protocol Check roles(P,V)(x: bool @(P,V)):
    guard @V x
spec for Check:
    proves @V primary: IsSet(x)
    proves @V secondary: Other(x)
scheme Checked = Check:
    prover P
    construction interactive
goal first = soundness(Checked, clause = primary)
goal second = soundness(Checked, clause = secondary)
"""


def run(files, selectors, output, code, *, file_limit=None):
    args = [str(CHECKER), "written-goals", "--library", str(LIBRARIES)]
    for selector in selectors:
        args.extend(["--goal", selector])
    cmd = [*args, "--output", str(output), *(str(f) for f in files)]
    if file_limit is not None:
        # Apply byte-exact RLIMIT_FSIZE in a fresh process via posix_spawn instead of
        # multithreaded preexec_fn/fork.
        trampoline = (
            "import os, resource, signal, sys; "
            "signal.signal(signal.SIGXFSZ, signal.SIG_IGN); "
            "lim = int(sys.argv[1]); "
            "resource.setrlimit(resource.RLIMIT_FSIZE, (lim, lim)); "
            "os.execv(sys.argv[2], sys.argv[2:])"
        )
        cmd = [sys.executable, "-c", trampoline, str(file_limit), *cmd]

    with _SUBPROCESS_SEM:
        result = subprocess.run(cmd, text=True, capture_output=True)
    assert result.returncode == code, (args, result.stdout, result.stderr)
    lines = result.stdout.splitlines()
    # Diagnostics may continue on subsequent lines.
    rows = []
    for line in lines:
        if " -> " in line:
            rows.append(line)
        elif rows:
            rows[-1] += "\n" + line
    assert [line.split(" -> ", 1)[0] for line in rows] == selectors, lines
    artifacts = {str(f.relative_to(output)): f.read_bytes() for f in output.rglob("*.lean")}
    return rows, artifacts


def check(work):
    base_dir = _subdir(work, "base")
    src = base_dir / "sibling.zkc"
    src.write_text(SOURCE)
    one, target = run([src], ["first"], base_dir / "one", 0)
    assert len(target) == 4 and any(name.endswith("/Challenge.lean") for name in target)
    assert sorted(name.rsplit("/", 1)[1] for name in target) == ["Challenge.lean", "Fees.lean", "Stated.lean", "Views.lean"]
    assert "sibling::first: issued" in one[0]

    original = SOURCE.replace("Other(x: bool): custom(x)", "Other(x: bool): x")
    tasks = []

    for i, (text, diagnostic) in enumerate([
        (SOURCE, "project.custom"),
        (SOURCE.replace(" = secondary)", " = absent)"), "GL3"),
        (SOURCE.replace("secondary: Other(x)", "secondary: Other(x and x)"), "WK-CLAUSE"),
        (SOURCE.replace("soundness(Checked, clause = secondary)", "soundness(Missing)"), "NL"),
    ]):
        for j, selectors in enumerate([["second", "first"], ["sibling::first", "second", "first"]]):
            def _mixed(i=i, j=j, text=text, diagnostic=diagnostic, selectors=selectors):
                sub = _subdir(work, f"mixed-{i}-{j}")
                s = sub / "sibling.zkc"
                s.write_text(text)
                rows, artifacts = run([s], selectors, sub / "out", 1)
                assert artifacts == target, (i, rows)
                for selector, row in zip(selectors, rows, strict=True):
                    if selector == "second":
                        assert "sibling::second: refused" in row and diagnostic in row and s.name in row, row
                    else:
                        assert "sibling::first: issued" in row, row
            tasks.append(_mixed)

    def _both_and_renumbered():
        sub = _subdir(work, "both")
        s = sub / "sibling.zkc"
        s.write_text(original)
        _, good = run([s], ["second", "first", "sibling::first"], sub / "both", 0)
        assert len(good) == 8 and target.items() <= good.items()
        prior = "protocol Prior roles(P,V)(x: bool @(P,V)):\n    guard @V x\n"
        s2 = sub / "renumbered_src.zkc"
        s2.write_text(original.replace("protocol Check", prior + "protocol Check"))
        rows, renumbered = run([s2], ["first"], sub / "renumbered", 0)
        assert rows[0].split(", root ")[1].split(",")[0] != one[0].split(", root ")[1].split(",")[0]
        assert renumbered.keys() == target.keys() and renumbered != target
    tasks.append(_both_and_renumbered)

    def _tableless():
        sub = _subdir(work, "tableless")
        charged = """module charged
use zkc::security::{soundness}
relation Holds(claim: bool): claim
protocol Once roles(P, V)(claim: bool @(P, V)):
    z <- draw index<8> from V to P
protocol Caller roles(P, V)(claim: bool @(P, V)):
    first <- Once(claim)
    guard @V claim
spec for Caller:
    proves @V Holds(claim)
    charge sites.first <= 1 / 8
scheme Checked = Caller:
    prover P
    construction interactive
goal capped = soundness(Checked) <= 1 / 2
goal bare = soundness(Checked)
"""
        other = sub / "charged.zkc"
        other.write_text(charged)
        rows, tableless = run([other], ["capped", "bare"], sub / "tableless", 1)
        assert len(tableless) == 4, sorted(tableless)
        assert "charged::capped: issued" in rows[0] and "no table of caps" in rows[0] and "`sites.first` is no draw" in rows[0], rows[0]
        assert "charged::bare: refused" in rows[1] and "GL4" in rows[1] and "`sites.first` is no draw" in rows[1], rows[1]
        stated = next(text for name, text in tableless.items() if name.endswith("/Stated.lean")).decode()
        assert "number := .ceiling written'bound0 none }" in stated, stated[-600:]
        rows, alone = run([other], ["capped"], sub / "tableless-alone", 0)
        assert alone == tableless and "no table of caps" in rows[0]
    tasks.append(_tableless)

    def _missing():
        sub = _subdir(work, "missing")
        s = sub / "sibling.zkc"
        s.write_text(original)
        rows, files = run([s], ["missing", "missing"], sub / "out", 1)
        assert not files and all("WK-GOAL" in row for row in rows)
    tasks.append(_missing)

    def _long_names():
        sub = _subdir(work, "names")
        s = sub / "sibling.zkc"
        long_name = "가" * 42
        longer = long_name + "x"
        selectors = ["root", "verifier", "root0", long_name, longer]
        extras = "".join(f"goal {name} = soundness(Checked, clause = primary)\n" for name in selectors)
        s.write_text(original + extras)
        rows, issued = run([s], selectors, sub / "names", 0)
        assert len(issued) == 4 * len(selectors)
        for row in rows:
            module = row.split(": issued ")[1].split()[0]
            folder = module.removesuffix(".Challenge").replace(".", "/")
            stated_module = module.removesuffix(".Challenge") + ".Stated"
            assert issued[f"{folder}/Challenge.lean"].startswith(f"import {stated_module}\n".encode())
        _, reversed_names = run([s], list(reversed(selectors)), sub / "names-reversed", 0)
        assert issued == reversed_names
    tasks.append(_long_names)

    def _short_write():
        sub = _subdir(work, "short-write")
        s = sub / "sibling.zkc"
        large_relation = "x" + " and x" * 24
        s.write_text(original.replace("Other(x: bool): x", f"Other(x: bool): {large_relation}")
                     + "goal last = soundness(Checked, clause = primary)\n")
        _, full = run([s], ["first", "second", "last"], sub / "unlimited", 0)
        survivors = {key: data for key, data in full.items() if "__second/" not in key}
        limit = max(map(len, full.values())) - 1
        assert max(map(len, survivors.values())) <= limit and len(survivors) == 8
        rows, partial = run([s], ["first", "second", "sibling::second", "last"],
                            sub / "limited", 1, file_limit=limit)
        assert partial == survivors and not (sub / "limited" / ".pending").exists()
        assert all("export failed" in row for row in rows[1:3]), rows
        rows, kept = run([s], ["first", "last"], sub / "unlimited", 1)
        assert kept == full and all("export failed" in row for row in rows)
    tasks.append(_short_write)

    def _ambiguous_and_shadow():
        sub = _subdir(work, "shadow")
        s = sub / "sibling.zkc"
        s.write_text(original)
        other = sub / "other.zkc"
        other.write_text(original.replace("module sibling", "module other"))
        rows, files = run([s, other], ["first", "sibling::first", "other::first"], sub / "ambiguous", 1)
        assert "ambiguous" in rows[0] and len(files) == 8
        assert rows[1].split(": issued ")[1] != rows[2].split(": issued ")[1]

        nested = sub / "nested.zkc"
        block = original.split("::{soundness}\n", 1)[1]
        nested.write_text("module a\nuse zkc::security::{soundness}\nmodule b:\n"
                          + indent(block.replace(" = primary)", " = absent)"), "    "))
        leaf = sub / "leaf.zkc"
        leaf.write_text(original.replace("module sibling", "module a::b"))
        for order, inputs in enumerate([[nested, leaf], [leaf, nested]]):
            rows, files = run(inputs, ["b::first", "a::b::first", "first"], sub / f"shadow-{order}", 1)
            assert not files and all("ambiguous" in row for row in rows), rows
        rows, files = run([nested], ["b::first"], sub / "nested-alone", 1)
        assert not files and "GL3" in rows[0]
        run([leaf], ["a::b::first"], sub / "leaf-alone", 0)
    tasks.append(_ambiguous_and_shadow)

    def _hypothesis():
        sub = _subdir(work, "hypothesis")
        s = sub / "sibling.zkc"
        other = sub / "other.zkc"
        other.write_text(original.replace("module sibling", "module other"))
        s.write_text(original.replace("spec for Check:", "spec for Check:\n    requires false"))
        rows, files = run([s, other], ["sibling::first", "other::first"], sub / "hypothesis", 1)
        assert "SX7" in rows[0] and "requires" in rows[0] and "issued" in rows[1] and len(files) == 4
        private_port = original.replace("x: bool @(P,V)):", "x: bool @(P,V), hidden: bool @P, "
                                        "localFlag: bool @V private, spec note: bool):")
        s.write_text(private_port)
        _, bare = run([s], ["first"], sub / "no-hypothesis", 0)
        for case, expr, code in [("private", "hidden and x", 0), ("shared", "x", 1),
                                 ("verifier", "localFlag", 1), ("spec", "note", 1)]:
            s.write_text(private_port.replace("spec for Check:", f"spec for Check:\n    requires {expr}"))
            rows, files = run([s], ["first"], sub / f"requires-{case}", code)
            if code == 0:
                expected = bare.copy()
                stated = next(name for name in bare if name.endswith("/Stated.lean"))
                before = "  ⟨written'application0, 0, ".encode()
                after = "  ⟨written'application0, 1, ".encode()
                assert bare[stated].count(before) == 1
                expected[stated] = bare[stated].replace(before, after)
                assert files == expected
                s.write_text(private_port.replace("    proves @V secondary:", f"    requires {expr}\n    proves @V secondary:"))
                _, after_primary = run([s], ["first"], sub / "requires-after-primary", 0)
                assert after_primary == bare
            else:
                assert "SX7" in rows[0] and not files
    tasks.append(_hypothesis)

    def _error_paths():
        sub = _subdir(work, "errors")
        s = sub / "sibling.zkc"
        s.write_text(original + """
protocol Broken roles(P,V)(x: bool @(P,V)):
    guard @V x + 1
spec for Broken:
    proves @V IsSet(x)
scheme Unusable = Broken:
    prover P
    construction interactive
goal broken = soundness(Unusable)
""")
        rows, files = run([s], ["broken", "first"], sub / "admission", 1)
        assert "refused" in rows[0] and "issued" in rows[1] and len(files) == 4, rows
        s.write_text(SOURCE.replace("guard @V x", "guard @V custom(x)"))
        rows, files = run([s], ["first", "second"], sub / "shared", 1)
        assert not files and all("project.custom" in row for row in rows)
        s.write_text("module broken\nthis is not a declaration\n")
        rows, files = run([s], ["first", "second"], sub / "parse", 1)
        assert not files and all(": refused:" in row for row in rows)
        rows, files = run([sub / "absent.zkc"], ["first", "second"], sub / "read", 1)
        assert not files and all("absent.zkc" in row and "refused" in row for row in rows)
        run([s], [], sub / "empty", 2)
    tasks.append(_error_paths)

    _run_all(tasks)


def check_member_ownership(work):
    src = work / "owners.zkc"
    prelude = "module owners\nuse zkc::security::{soundness}\n"
    protocol = """relation Holds(x: bool): x
protocol Check roles(P,V)(x: bool @(P,V)):
    guard @V via<M<1>>(x)
spec for Check:
    proves @V Holds(x)
scheme Checked = Check:
    prover P
    construction interactive
goal tested = soundness(Checked)
"""
    # A common interface supplies a single declaration through both arms of a diamond.
    diamond = """interface Common:
    def pick(x: bool) -> bool
interface A where (Self: Common)
interface B where (Self: Common)
module M: A + B + Common:
    def pick(x): x
def via<H: B>(x: bool) -> bool: H::pick(x)
"""
    shared = prelude + diamond + protocol.replace("via<M<1>>", "via<M>")
    src.write_text(shared)
    _, original = run([src], ["tested"], work / "diamond", 0)
    src.write_text(shared.replace("A + B + Common", "Common + B + A"))
    _, reversed_header = run([src], ["tested"], work / "diamond-reversed", 0)
    assert len(original) == 4 and original == reversed_header

    # A selected instance can fail while an independent goal still issues.
    generic = """interface I<n: nat>:
    def pick(x: bool) -> bool
module M<n: nat>: I<n> + I<0>:
    def pick(x): x
def via<H: I<0>>(x: bool) -> bool: H::pick(x)
"""
    clean = """protocol Clean roles(P,V)(x: bool @(P,V)):
    guard @V x
spec for Clean:
    proves @V Holds(x)
scheme CleanScheme = Clean:
    prover P
    construction interactive
goal good = soundness(CleanScheme)
"""
    shared = prelude + generic + protocol + clean
    src.write_text(shared)
    _, good = run([src], ["good"], work / "owner-good", 0)
    rows, kept = run([src], ["tested", "good"], work / "owner-local", 1)
    assert "SP8" in rows[0] and ": issued " in rows[1] and len(good) == 4 and kept == good

    # A parameterless module is a shared compilation root even when only good is requested.
    src.write_text(shared.replace("module M<n: nat>: I<n>", "module M: I<1>")
                   .replace("via<M<1>>", "via<M>"))
    for selectors in [["good"], ["tested", "good"]]:
        rows, files = run([src], selectors, work / f"owner-default-{len(selectors)}", 1)
        assert not files and all("SP8" in row for row in rows), rows


def check_selected_module(work):
    src = work / "selected.zkc"
    source = """module selected
use zkc::security::{soundness}
interface Carrier:
    def required(x: bool) -> bool
module M<n: nat>: Carrier:
    pub nat Width = n
    pub def helper(x: bool) -> bool: x
section <spec e: nat>:
    relation Holds(x: bool): if e == 0 then x else M<1>::helper(x)
    protocol Check roles(P,V)(x: bool @(P,V)):
        guard @V x
    spec for Check:
        proves @V Holds(x)
scheme Checked = Check:
    prover P
    construction interactive
goal good = soundness(Checked, spec e = 0)
goal bad = soundness(Checked, spec e = 1)
"""
    repaired = source.replace("    pub nat Width", "    def required(x): x\n    pub nat Width")
    src.write_text(repaired)
    _, healthy = run([src], ["good"], work / "selected-healthy", 0)
    tasks = []
    for index, (text, rule) in enumerate([
        (source, "SP8"),
        (repaired.replace("def required(x): x", "def required(x): (x,x)"), "TY5"),
        (repaired.replace("def required(x): x", "def required(x): (x,x)")
         .replace("section <spec", "def pass<H: Carrier>(x: bool) -> bool: x\nsection <spec")
         .replace("M<1>::helper(x)", "pass<M<1>>(x)"), "TY5"),
        (source.replace("spec e = 1)", "spec e = M<1>::Width)")
               .replace("if e == 0 then x else M<1>::helper(x)", "x"), "SP8"),
        (source.replace("spec e = 1)", "spec e = 1) <= M<1>::Width")
               .replace("if e == 0 then x else M<1>::helper(x)", "x"), "SP8"),
    ]):
        for order, names in enumerate([["bad", "good"], ["good", "bad"]]):
            def _sel(index=index, order=order, text=text, rule=rule, names=names):
                sub = _subdir(work, f"selected-{index}-{order}")
                s = sub / "selected.zkc"
                s.write_text(text)
                rows, files = run([s], names, sub / "out", 1)
                assert rule in rows[names.index("bad")] and files == healthy, rows
            tasks.append(_sel)

    # Every goal that uses this deployed guard or charge needs the source module.
    for label, text in [
        ("guard", source.replace("guard @V x", "guard @V M<1>::helper(x)")),
        ("charge", source.replace("section <spec", 'type F = primitive("bls12-381.fr")\nsection <spec')
         .replace("guard @V x", "r <- draw F from V to P\n        guard @V x")
         .replace("proves @V Holds(x)", "proves @V Holds(x)\n        charge sites.r <= M<1>::Width / 2")),
    ]:
        def _dep(label=label, text=text):
            sub = _subdir(work, f"selected-{label}")
            s = sub / "selected.zkc"
            s.write_text(text)
            rows, files = run([s], ["good", "bad"], sub / "out", 1)
            assert all("SP8" in row for row in rows) and not files, rows
        tasks.append(_dep)
    _run_all(tasks)


def check_transitive_owners(work):
    """A written goal needs the sources that determined its types, operations and law eligibility."""
    src = work / "transitive.zkc"
    selected = """relation Holds(x: bool): x
protocol Check roles(P,V)(x: bool @(P,V)):
    guard @V EXPRESSION
spec for Check:
    proves @V Holds(x)
scheme Checked = Check:
    prover P
    construction interactive
goal tested = soundness(Checked)
"""
    base = """module transitive
use zkc::security::{soundness}
interface Carrier:
    def required(x: bool) -> bool
module M<n: nat>: Carrier:
    pub def flag(x: bool) -> bool: x
"""
    view = """protocol Source roles(P,V)(x: bool @(P,V)):
    guard @V M<1>::flag(x)
def dependency<T>(x: bool) -> bool: x
"""
    cases = [
        ("intrinsic", '    pub def size<T>(xs: [T]) -> nat = primitive("seq.length")\n',
         "M<1>::size([x]) == 1", "SP8"),
        ("bound", "    pub interface Mark\nmodule N<n: nat>: M<n>::Mark:\n"
         "    pub def check(x: bool) -> bool: x\n", "N<1>::check(x)", "SP8"),
        ("child", "interface Parent:\n    module Child: Carrier\nmodule N<n: nat>: Parent:\n"
         "    module Child = M<n>\n    pub def check(x: bool) -> bool: x\n", "N<1>::check(x)", "SP8"),
        ("default", "interface Parent:\n    def apply<H: Carrier>(x: bool) -> bool\n"
         "module N<n: nat>: Parent:\n    def apply(x): x\n    pub def check(x: bool) -> bool: x\n",
         "N<1>::check(x)", "TY5"),
        ("view-cold", view, "dependency<Source::Run>(x)", "SP8"),
        ("view-warm", view + "def first(v: Source::Run) -> bool: true\n",
         "dependency<Source::Run>(x)", "SP8"),
        ("other-view-warm", view + "def first(v: Source::Run) -> bool: true\n",
         "dependency<Source::Received<V>>(x)", "SP8"),
        ("inputs-only", view + "def first(v: Source::Inputs<V>) -> bool: true\n",
         "dependency<Source::Inputs<V>>(x)", None),
    ]
    good = base.replace("    pub def flag", "    def required(x): x\n    pub def flag")
    tasks = []
    for label, declarations, expression, rule in cases:
        bad = good.replace("def required(x): x", "def required(x): (x,x)") if label == "default" else base
        for variant, text, expected in [("bad", bad, rule), ("good", good, None)]:
            def _case(label=label, declarations=declarations, expression=expression,
                      variant=variant, text=text, expected=expected):
                sub = _subdir(work, f"transitive-{label}-{variant}")
                s = sub / "transitive.zkc"
                s.write_text(text + declarations + selected.replace("EXPRESSION", expression))
                rows, files = run([s], ["tested"], sub / "out", int(bool(expected)))
                if expected:
                    assert expected in rows[0] and not files, (label, rows)
                else:
                    assert "issued" in rows[0] and len(files) == 4, (label, rows)
            tasks.append(_case)

    # Checking whether a law applies consumes the source of the condition on either outcome.
    law = """    pub nat Height = 0
interface Parent:
    type T
module N<n: nat>: Parent:
    type T = bool
    pub def check(x: bool) -> bool: x
    law reflexive(x: bool) where (M<n>::Height == VALUE): x == x
"""
    for value in [0, 1]:
        for valid in [False, True]:
            def _pred(value=value, valid=valid):
                sub = _subdir(work, f"predicate-{value}-{valid}")
                s = sub / "transitive.zkc"
                text = good if valid else base
                s.write_text(text + law.replace("VALUE", str(value)) + selected.replace("EXPRESSION", "N<1>::check(x)"))
                rows, files = run([s], ["tested"], sub / "out", int(not valid))
                if valid:
                    assert "issued" in rows[0] and len(files) == 4, rows
                else:
                    assert "SP8" in rows[0] and not files, rows
            tasks.append(_pred)
    _run_all(tasks)


def check_enclosing_scheme(work):
    src = work / "scheme.zkc"
    src.write_text("""module library
use zkc::security::{soundness}
interface Carrier:
    def required(x: bool) -> bool
protocol Check roles(P,V)(x: bool @(P,V)):
    guard @V x
relation Holds(x: bool): x
spec for Check:
    proves @V Holds(x)
module Box: Carrier:
    def required(x): x
    pub scheme Checked = Check:
        prover P
        construction interactive
goal tested = soundness(Box::Checked)
""")
    closed = src.read_text()
    rows, artifacts = run([src], ["tested"], work / "scheme-closed", 0)
    assert len(artifacts) == 4 and "issued" in rows[0]
    for label, text, rule in [
        ("missing", closed.replace("    def required(x): x\n", ""), "SP8"),
        ("open", closed.replace("module Box:", "module Box<n: nat>:"), "SP6"),
    ]:
        src.write_text(text)
        rows, artifacts = run([src], ["tested"], work / f"scheme-{label}", 1)
        assert rule in rows[0] and not artifacts, rows


def check_waiting_owner(work):
    src = work / "waiting.zkc"
    source = """module waiting
interface Width:
    nat Size
module Stub<n: nat>: Width = primitive("project.stub")
def use_width<H: Width>(x: bool) -> bool: if H::Size == 1 then x else false
interface Carrier:
    def required(x: bool) -> bool
module M<n: nat>: Carrier:
    def required(x): use_width<Stub<n>>(x)
    pub def flag(x: bool) -> bool: x
def selected(x: bool) -> bool: M<1>::flag(x)
def healthy(x: bool) -> bool: x
"""
    for waiting in [True, False]:
        src.write_text(source if waiting else source.replace(' = primitive("project.stub")', ':\n    nat Size = 1'))
        lines = subprocess.run([str(CHECKER), "types", "--library", str(LIBRARIES), str(src)],
                               capture_output=True, text=True, check=True).stdout.splitlines()
        prefix = "package selected: waiting for the member" if waiting else "package selected: admitted"
        assert any(line.startswith(prefix) for line in lines), lines
        assert any(line.startswith("package healthy: admitted") for line in lines), lines
        assert f"{int(waiting)} waiting" in next(line for line in lines if line.startswith("packages:")), lines


def check_instance_summary(work):
    source = work / "signature.zkc"
    source.write_text("""module signature
interface Carrier:
    type T
    def required(x: bool) -> bool
module M<n: nat>: Carrier:
    type T = bool
def project(x: M<1>::T) -> bool: x
""")
    checker = str(CHECKER)
    inventory = subprocess.run([checker, "instances", "--contents", str(source)], capture_output=True,
                               text=True, check=True).stdout
    assert "from signature and default checks" in inventory and "project" in inventory, inventory
    checked = subprocess.run([checker, "types", str(source)], capture_output=True, text=True)
    assert checked.returncode == 1 and "SP8" in checked.stdout, checked


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        root = Path(folder)
        _run_all([
            lambda: check(_subdir(root, "check")),
            lambda: check_member_ownership(_subdir(root, "member_ownership")),
            lambda: check_selected_module(_subdir(root, "selected_module")),
            lambda: check_transitive_owners(_subdir(root, "transitive_owners")),
            lambda: check_waiting_owner(_subdir(root, "waiting_owner")),
            lambda: check_enclosing_scheme(_subdir(root, "enclosing_scheme")),
            lambda: check_instance_summary(_subdir(root, "instance_summary")),
        ])
