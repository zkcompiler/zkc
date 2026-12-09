#!/usr/bin/env python3
"""Check the local links, heading fragments and reachability of this repository's Markdown.

The checked pages are the Markdown files that git tracks or would track (those it does not
ignore), wherever they are. Every inline link to a local path must name a file or directory of
the public tree (synchronised with `.github/scripts/public-tree-guard.sh`), and a fragment into
a Markdown page must name one of its headings. Every checked page other than the top-level root
pages must be reachable from README.md or docs/README.md by following local links. External
links are not fetched.
"""

import argparse
import collections
import os
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
GUARD_SCRIPT = ROOT / ".github" / "scripts" / "public-tree-guard.sh"

ROOT_PAGES = ["README.md", "AGENTS.md", "CLAUDE.md"]
START_PAGES = ["README.md", "docs/README.md"]

# Local ignored files/directories that may exist in developer checkouts but are outside the
# published tree.
LOCAL_IGNORED = (
    "AGENTS.local.md",
    "CLAUDE.local.md",
    "docs/decisions.md",
    ".agents",
    ".claude",
    ".codex",
)

LINK = re.compile(r'(?<!!)\[[^]]*\]\(([^)\s]+)(?:\s+"[^"]*")?\)')
HEADING = re.compile(r"^#{1,6}\s+(.*?)\s*#*$", re.M)


def load_excluded_prefixes():
    """Parse the canonical `EXCLUDED=(...)` array from `.github/scripts/public-tree-guard.sh`."""
    text = GUARD_SCRIPT.read_text(encoding="utf-8")
    match = re.search(r"EXCLUDED=\((.*?)\)", text, re.S)
    if not match:
        raise RuntimeError(f"could not parse EXCLUDED array from {GUARD_SCRIPT}")
    prefixes = re.findall(r'"([^"]+)"', match.group(1))
    if not prefixes:
        raise RuntimeError(f"empty EXCLUDED array in {GUARD_SCRIPT}")
    return tuple(prefixes)


EXCLUDED_PATHS = tuple(
    (ROOT / p).resolve() for p in (*load_excluded_prefixes(), *LOCAL_IGNORED)
)


def unfenced(text):
    """Blank fenced code blocks, keeping one output line per input line."""
    kept = []
    fence = None
    for line in text.splitlines():
        match = re.match(r"^\s*(`{3,}|~{3,})", line)
        if match:
            if fence is None:
                fence = match[1][0]
            elif fence == match[1][0]:
                fence = None
            kept.append("")
            continue
        kept.append("" if fence else line)
    return "\n".join(kept)


def anchors(path):
    """The fragments that the ATX headings of a page define, as GitHub derives them."""
    seen = collections.Counter()
    result = set()
    for title in HEADING.findall(unfenced(path.read_text(encoding="utf-8"))):
        title = re.sub(r"\[([^]]+)\]\([^)]*\)", r"\1", title)
        title = re.sub(r"<[^>]*>", "", title).lower()
        title = re.sub(r"[^\w\-\s]", "", title).replace(" ", "-")
        result.add(title + ("-" + str(seen[title]) if seen[title] else ""))
        seen[title] += 1
    return result


def public(path):
    target = path.resolve()
    if not target.is_relative_to(ROOT):
        return False
    return not any(target == excl or target.is_relative_to(excl) for excl in EXCLUDED_PATHS)


def listed_markdown():
    """The Markdown files that git tracks or would track: ignored files are not pages."""
    listing = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.md"],
        cwd=ROOT, check=True, capture_output=True).stdout
    return [ROOT / os.fsdecode(name) for name in listing.split(b"\0") if name]


def pages():
    """The checked pages, and an error for each root page that does not exist."""
    listed = [ROOT / name for name in ROOT_PAGES]
    found = listed + [page for page in listed_markdown() if public(page)]
    errors = [[str(p.relative_to(ROOT)), "-", "listed page missing"]
              for p in listed if not p.is_file()]
    return sorted({p.resolve() for p in found if p.is_file()}), errors


def check():
    checked, errors = pages()
    links = fragments = 0
    outgoing = collections.defaultdict(set)
    for page in checked:
        label = str(page.relative_to(ROOT))
        # Link text may wrap across lines, so it is matched without a line bound.
        for target in LINK.findall(unfenced(page.read_text(encoding="utf-8"))):
            target = target.strip("<>")
            url = urlsplit(target)
            if url.scheme or target.startswith("//"):
                continue
            links += 1
            path = (page.parent / unquote(url.path)).resolve() if url.path else page
            if not public(path):
                errors.append([label, target, "outside the public repository"])
                continue
            if not path.exists():
                errors.append([label, target, "missing"])
                continue
            outgoing[page].add(path)
            if url.fragment and path.suffix == ".md":
                fragments += 1
                if unquote(url.fragment) not in anchors(path):
                    errors.append([label, target, "no such heading"])
    reached = {(ROOT / name).resolve() for name in START_PAGES}
    frontier = list(reached)
    while frontier:
        for target in outgoing[frontier.pop()]:
            if target not in reached:
                reached.add(target)
                frontier.append(target)
    roots = {(ROOT / name).resolve() for name in ROOT_PAGES}
    for page in checked:
        if page not in reached and page not in roots:
            errors.append([str(page.relative_to(ROOT)), "-",
                           "unreachable from README.md and docs/README.md"])
    return len(checked), links, fragments, errors


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.parse_args()
    count, links, fragments, errors = check()
    for page, target, reason in errors:
        print(f"{page}: {target}: {reason}")
    status = "fail" if errors else "pass"
    print(f"{status}: {count} pages, {links} local links, {fragments} fragments, "
          f"{len(errors)} errors")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
