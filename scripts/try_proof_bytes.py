#!/usr/bin/env python3
"""Try what the check of the bytes of a proof is to refuse, with no build.

`check_proof_bytes.py` compares the Python of `docs/proof-bytes.md` with the examples that Lean
wrote. A comparison that asked too little would find nothing, whatever the page says. So here the
page and the examples are each made wrong in one place, and the comparison is to refuse them:

* wrong readings of the page (`WRONG`), each a change of its Python, such as two fields exchanged or
  a length in one byte. Each is refused at the place that stands beside it;
* Python that takes something else (`FOREIGN`), also where nothing runs it;
* a change of one file by hand (`by_hand`): the examples at one instance left out; and on the page
  another row of naturals, another digit of the question, each byte of the proof with another digit,
  each row of the proof left out, with no byte, with its number alone and without its mark, each two
  rows exchanged, another example named before a drawing, the name of no example, and an example of
  a release, of one scheme of the tests or of another where only the others can stand. Each is given
  to the whole of the comparison (`differs`), so a part of that which is not done is found;
* one digit changed in the examples at each instance: at the front, in the middle and at the end of
  each line that a question rests on, and of a proof in its first message (`changed`).

This fails where one of them is taken, where nothing of a kind is tried, and where the page and the
examples as they are differ. `just cases` runs it on the examples that it writes, so a page or a
script that changes with no example is tried where `just test-proof-bytes` is run.
"""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import replace
from itertools import combinations
import re
import sys

from check_proof_bytes import (
    Files, PROOF, QUESTION, ROW, Refused, Release, blocks, compare, differences, differs, digest,
    drawn, each, files, front, last, names_in, names_on, naturals, naturals_differ, parts, python,
    read_examples, rules)

# Some Python that the page may not have.
FOREIGN = ("import os", "import hashlib", "from hashlib import __builtins__ as sha256", "open",
           "def unused():\n    return open", "def other(open):\n    return open\n\n\nopen",
           "int.__base__", "(one for one in bytes()).gi_frame")

# Wrong readings: what is misread, the Python of the page, what stands in its place, and where it is
# refused: at an example, at a line of an instance, or at the table of naturals.
WRONG = (
    ("a natural with its highest digit first",
     "[digit + 128 for digit in digits[:-1]] + digits[-1:]",
     "[digit + 128 for digit in digits[:0:-1]] + digits[:1]", "sum-check/true-claim"),
    ("the lowest digit of a natural for the whole",
     "while value := value // 128:", "while value := 0:", "sum-check/true-claim"),
    ("a natural of three digits, written by another base",
     "digits.append(value % 128)", "digits.append(value % 127)", "naturals/100000"),
    ("a natural of three digits, read as one of two",
     "unit * 128", "128", "naturals/100000"),
    ("a frame with the number after the bytes",
     "return natural(len(data)) + data", "return data + natural(len(data))",
     "sum-check/true-claim"),
    ("a list without the number of its items",
     "return natural(len(items)) + ", "return ", "sum-check/true-claim"),
    ("a natural in a longer form",
     "if digit == 0 and unit > 1:", "if digit < 0:", "sum-check/length-in-long-form"),
    ("a length that is taken modulo 2^64",
     "return value + digit * unit", "return (value + digit * unit) % 2 ** 64",
     "sum-check/length-past-a-word"),
    ("bytes that end within a frame",
     "if count > len(self.rest):", "if count < 0:", "sum-check/length-too-large"),
    ("a record that is taken at any digest",
     "if sha256(item).digest() != instance:", "if not item:", "sum-check/record"),
    ("a record in any form",
     "reader.take(5) != bytes([0, 4, 0, 0, 2])", "not reader.take(5)", "sum-check/record"),
    ("a record with a commitment that is passed over",
     "if reader.natural():", "if reader.natural() < 0:", "sum-check/record"),
    ("a record with one digest for each unit",
     "reader.take(64)", "reader.take(32)", "sum-check/record"),
    ("a tag without the two bytes before the digest",
     "sha256(bytes([0, 6]) + instance)", "sha256(instance)", "sum-check/tag"),
    ("a tag without its frame",
     "given = frame(run_tag(instance))", "given = run_tag(instance)", "sum-check/true-claim"),
    ("the naturals before the tag",
     "frame(run_tag(instance)) + frame(numbers)", "frame(numbers) + frame(run_tag(instance))",
     "sum-check/true-claim"),
    ("the naturals without a frame for each",
     "frame(natural(value)) for value", "natural(value) for value", "sum-check/true-claim"),
    ("the naturals with one byte for each", "frame(natural(value)) for value",
     "frame(bytes([value % 256])) for value", "release/true-claim"),
    ("the naturals without a frame for all",
     "frame(numbers)", "numbers", "sum-check/true-claim"),
    ("a claim without its frame", "+ frame(claim)", "+ claim", "sum-check/true-claim"),
    ("the tag, the naturals and the claim without the frame of the three",
     "frame(given) + ", "given + ", "sum-check/true-claim"),
    ("a purpose without its frame",
     "return frame(purpose)", "return purpose", "sum-check/true-claim"),
    ("the chunks without their frames",
     "frame(chunk) for chunk", "chunk for chunk", "sum-check/true-claim"),
    ("the key of each use for `line`",
     "frame(key) + frame(unit)", 'frame(b"line") + frame(unit)', "release/true-claim"),
    ("the unit before the key of its use",
     "frame(key) + frame(unit)", "frame(unit) + frame(key)", "sum-check/true-claim"),
    ("the arguments without their number",
     "listed([natural(argument) for argument in arguments])", "natural(arguments[0])",
     "sum-check/true-claim"),
    ("the slot in one byte among the arguments",
     "listed([natural(argument) for argument in arguments])",
     "listed([bytes([argument]) for argument in arguments])", "release/true-claim"),
    ("an operation without the byte before its name",
     'natural(0) + frame(b"line.hash")', 'frame(b"line.hash")', "sum-check/true-claim"),
    ("an operation without its frame",
     "return (frame(operation)", "return (operation", "sum-check/true-claim"),
    ("a question without one of the two numbers that are 0",
     "natural(0) + natural(0) +", "natural(0) +", "sum-check/true-claim"),
    ("the number of the coins for that of the bytes",
     "natural(arguments[0] * coins)", "natural(coins)", "sum-check/true-claim"),
    ("the number of the bytes of a reply in one byte",
     "natural(arguments[0] * coins)", "bytes([arguments[0] * coins % 256])", "release/true-claim"),
    ("the line in a frame", "pieces(said)", "frame(said)", "sum-check/true-claim"),
    ("the line after the number of the bytes of the reply",
     "pieces(said) + natural(0) + natural(0) +\n            natural(arguments[0] * coins))",
     "natural(0) + natural(0) +\n            natural(arguments[0] * coins) + pieces(said))",
     "sum-check/true-claim"),
    ("a line without the last of its pieces",
     "range(full + 1)", "range(full)", "sum-check/true-claim"),
    ("a line without the last of its pieces where that has no bytes",
     "for at in range(full + 1)]", "for at in range(full + 1) if data[127 * at:]]",
     "release/true-claim"),
    ("a piece without the number of its bytes",
     "bytes([len(piece)]) + piece", "piece", "sum-check/true-claim"),
    ("pieces of 126 bytes", "len(data) // 127\n    cut = [data[127 * at:127 * at + 127]",
     "len(data) // 126\n    cut = [data[126 * at:126 * at + 126]", "sum-check/true-claim"),
    ("a counter with its lowest byte first", '"big"', '"little"', "sum-check/true-claim"),
    ("a counter that begins at 1",
     "asked + at.to_bytes", "asked + (at + 1).to_bytes", "sum-check/true-claim"),
    ("a counter of eight bytes", "at.to_bytes(4", "at.to_bytes(8", "sum-check/true-claim"),
    ("a counter before the question",
     'asked + at.to_bytes(4, "big")', 'at.to_bytes(4, "big") + asked',
     "sum-check/true-claim"),
    ("a reply without its last hash where one byte of that is left",
     "(count + 31) // 32", "(count + 30) // 32", "release/true-claim"),
    ("a slot with its highest byte first",
     '"little") % size', '"big") % size', "sum-check/true-claim"),
    ("a coin of at most 16^s values, also where their number divides 256^s",
     "if 256 ** slot % size and size > 16 ** slot:", "if size > 16 ** slot:",
     "release/true-claim"),
    ("a coin of any number of values up to 256^s",
     "size > 16 ** slot", "size > 256 ** slot", "sum-check/true-claim"),
    ("the first 32 bytes for the whole slot",
     "slot * (place + 1)", "slot * place + 32", "sum-check/true-claim"),
    ("a slot with the byte after it",
     "slot * (place + 1)", "slot * (place + 1) + 1", "release/true-claim"),
    ("each coin from the first slot",
     "slot * place:slot * (place + 1)", ":slot", "opened-entry/zero-at-0"),
    ("each coin from the slot after its own", "slot * place:slot * (place + 1)",
     "slot * (place + 1):slot * (place + 2)", "opened-entry/zero-at-0"),
    ("a coin past the end of the reply",
     "if len(found) < slot:", "if len(found) < 0:", "sum-check/true-claim"),
    ("a coin drawn before the message",
     "claim, said[:heard])", "claim, said[:heard - 1])", "sum-check/true-claim"),
    ("an element with its highest byte first",
     '32], "little")', '32], "big")', "sum-check/true-claim"),
    ("a residue that is not below the modulus",
     "any(value >= PRIME for value in values)", "any([])", "sum-check/residue-too-large"),
    ("the modulus for a residue",
     "value >= PRIME", "value > PRIME", "sum-check/claim-modulus-for-zero"),
    ("a byte that is left after a value",
     "len(data) != 32 * count", "len(data) < 32 * count", "sum-check/value-byte-added"),
    ("a value without its last byte",
     "len(data) != 32 * count", "len(data) > 32 * count", "sum-check/claim-byte-cut"),
    ("a chunk that is left at the end",
     "said = chunks(proof)", "said = chunks(proof)[:n]", "sum-check/chunk-added"),
    ("any number of messages",
     "    if len(said) != n:\n        return False\n", "", "sum-check/message-too-few"),
    ("any number of messages that is at least that of the rounds",
     "len(said) != n", "len(said) < n", "sum-check/message-too-many"),
    ("the coefficients of a message in the opposite order",
     "enumerate(polynomial)", "enumerate(polynomial[::-1])", "sum-check/true-claim"),
    ("the rows of a table without the coin",
     "(low + r * (high - low))", "low", "sum-check/true-claim"),
    ("a round whose message is not compared with the claim",
     "if (polynomial[0] + sum(polynomial) - total) % PRIME != 0:", "if n < 0:",
     "sum-check/false-claim"),
    ("a last row that is not compared with the claim",
     "return product == total", "return True", "sum-check/zeros-changed-at-message-3"),
)

# A change of the page: what is changed, how what is said of it is to begin, and the page after it.
Change = tuple[str, str, str]


# Each of the four functions that try something gives a string for each try: what is wrong, and an
# empty one where the thing is refused as it is to be.

def misreadings(text: str, given: list[Release]) -> Iterator[str]:
    """Tries each wrong reading of the page where it is to be refused."""
    code, named = python(text), {release.name: release for release in given}
    for what, written, wrong, place in WRONG:
        if code.count(written) != 1:
            yield f"{what}: the page has {code.count(written)} times `{written}`"
            continue
        page, (name, _, at) = rules(code.replace(written, wrong)), place.partition("/")
        found = (any(at == there for there, _ in differences(page, named[name])) if name in named
                 else place in naturals_differ(page, naturals(text)))
        yield "" if found else f"{what}: not refused at {place}"


def takings() -> Iterator[str]:
    """Tries Python that the page may not have."""
    for other in FOREIGN:
        try:
            rules(other)
        except Refused:
            yield ""
        else:
            yield f"the page may say `{other}`"


def turned(line: str, at: int) -> str:
    """A line with another digit at a place."""
    return line[:at] + ("2" if line[at] == "1" else "1") + line[at + 1:]


def by_hand(text: str, given: list[Release], cases: Release) -> Iterator[tuple[str, str, Files]]:
    """Changes of one file by hand: what is changed, how what is said of it is to begin, and the
    files after it."""
    for place, release in enumerate(everything := [*given, cases]):
        for part in parts(release.examples):
            files = [*everything]
            files[place] = replace(release, examples=release.examples.replace(part, ""))
            yield (f"an instance left out at {release.name}", f"{release.name}/instances: ",
                   (text, files[:-1], files[-1]))
    for what, said, other in (*named_by_hand(text, given, cases), *drawn_by_hand(text)):
        yield f"{what} on the page", said, (other, given, cases)


def named_by_hand(text: str, given: list[Release], cases: Release) -> Iterator[Change]:
    """Changes of the table of naturals and of the names on the page."""
    yield ("another row of naturals", "naturals/",
           re.sub(ROW, r"| \g<1>1 | `\2` |", text, count=1, flags=re.M))
    # The last name of a release's example, the last one of a scheme of the tests, which stands in
    # the item on this scheme alone, and one that another scheme of the tests has.
    released = {name for release in given for name in names_in(release)}
    ours = last([name for name in names_on(text) if name in released])
    tested = last([name for name in names_on(text) if name not in released])
    others = last([name for one in each(cases) if tested not in names_in(one)
                   for name in names_in(one) if name not in released])
    for what, where, name, other in (
            ("the name of no example", "among those of ", tested, "no-example"),
            ("a release's example for one of the tests", "among those of ", tested, ours),
            ("an example of another scheme of the tests", "among those of ", tested, others),
            ("an example of the tests for a release's", "in a release: ", ours, tested)):
        yield (what, f"the page names an example that is not {where}",
               text.replace(f"`{name}`", f"`{other}`"))
    for folder, drawing in zip((PROOF, QUESTION), blocks(text, "text")):
        name, (file,) = drawn(text, drawing), [one for one in (*given, cases) if one.name == folder]
        there, at = names_in(file), text.rindex(f"`{name}`", 0, text.index(drawing)) + 1
        other = there[(there.index(name) + 1) % len(there)]
        yield ("the next example named before a drawing", f"{folder}/{other}: the page draws ",
               text[:at] + other + text[at + len(name):])


def drawn_by_hand(text: str) -> Iterator[Change]:
    """Changes of the two drawings of the page."""
    proof, question = blocks(text, "text")
    yield ("another digit of the question", f"{QUESTION}/{drawn(text, question)}: the page draws ",
           text.replace(question, turned(question, 0)))
    lines = proof.splitlines(keepends=True)
    changes = [(f"rows {one + 1} and {other + 1} of the proof exchanged",
                [*lines[:one], lines[other], *lines[one + 1:other], lines[one], *lines[other + 1:]])
               for one, other in combinations(range(len(lines)), 2)]
    for at, line in enumerate(lines):
        # The bytes of the row, its mark, which one with all bytes of its chunk does not have, and
        # the number at its front, which ends with the first byte below 128.
        shown = front(line).removesuffix(" …")
        mark = front(line)[len(shown):]
        number, = re.findall("^(?:[89a-f][0-9a-f] )*[0-9a-f]{2}", shown)
        others = [("left out", ""), *(
            (what, line.replace(front(line), other, 1)) for what, other in (
                ("with no byte", mark.strip()), ("with its number alone", number + mark),
                ("without its mark", shown),
                *(("with another digit", turned(shown, digit) + mark)
                  for digit in range(0, len(shown), 3))))]
        changes += [(f"row {at + 1} of the proof {what}", [*lines[:at], other, *lines[at + 1:]])
                    for what, other in others if other != line]
    for what, other in changes:
        yield (what, f"{PROOF}/{drawn(text, proof)}: the page draws ",
               text.replace(proof, "".join(other)))


def missed(text: str, given: list[Release], cases: Release) -> Iterator[str]:
    """Tries each change of a file by hand."""
    for what, said, files in by_hand(text, given, cases):
        yield "" if any(one.startswith(said) for one in differs(*files)) else (
            f"{what}: nothing is said that begins with `{said}`")


def changed(alone: Release) -> Iterator[tuple[str, str, Release]]:
    """A release at one instance with one digit of its examples changed, after the line and the
    name of its example. The digit is at the front, in the middle or at the end of a line that
    a question rests on. These are the lines of the instance, where every example stays and no name
    is given; and of an example with a question, which stays alone, the claim, each question with
    its reply and its coins, and the first chunk of the proof where the last question is asked
    after a message. A line that says `-` has no digit."""
    head, *examples = re.split("^(?=example )", alone.examples, flags=re.M)
    before_blocks = [int(heard) for heard in re.findall("^block ([0-9]+)", head, flags=re.M)]
    for name, before, lines, after in (
            ("", "", head.splitlines(), "".join(examples)),
            *((one.split()[1], head, one.splitlines(), "") for one in examples
              if "\nasked " in one)):
        asked = sum(line.startswith("asked ") for line in lines)
        for place, line in enumerate(lines):
            word, _, rest = line.partition(" ")
            if word in ("example", "verdict") or rest == "-":
                continue
            if word == "proof" and not before_blocks[asked - 1]:
                continue
            end = 2 + 2 * int(rest[:2], 16) if word == "proof" else len(rest)
            for at in sorted({0, end // 2, end - 1}):
                other = [*lines[:place], f"{word} {turned(rest, at)}", *lines[place + 1:], after]
                yield line, name, replace(alone, examples=before + "\n".join(other))


def untold(text: str, given: list[Release]) -> Iterator[str]:
    """Tries each change of a digit. One in an example is to be refused there. There is to be one in
    the lines of each instance, and in each example with a question."""
    page = rules(python(text))
    untried = {(instance.digest, name) for release in given
               for instance in read_examples(release.examples)
               for name in ("", *(one.name for one in instance.examples if one.asked))}
    for line, name, other in (
            change for release in given for alone in each(release) for change in changed(alone)):
        untried.discard((digest(other.theorems.split()[2]), name))
        place = f"{other.name}/{name or 'instances'}"
        try:
            found = compare(page, other)
        except Refused:
            found = {place: "it has another form"}
        yield "" if place in found or found and not name else (
            f"{place}: `{line[:60]}` is taken with a digit changed")
    for instance, name in sorted(untried):
        yield f"{name or 'instances'}: no digit is changed at 0x{instance.hex()}"


def main() -> int:
    tried = {}
    try:
        text, given, cases = files()
        if not (findings := differs(text, given, cases)):
            tried = {what: list(found) for what, found in (
                ("wrong readings of the page", misreadings(text, [*given, cases])),
                ("pieces of Python that take something else", takings()),
                ("changes of a file by hand", missed(text, given, cases)),
                ("changes of a digit of an example", untold(text, [*given, cases])))}
            findings = [finding for what, found in tried.items()
                        for finding in found or [f"no {what} are tried"] if finding]
    except (NameError, OSError, Refused) as error:
        findings = [str(error)]
    if findings:
        print("\n".join(findings), file=sys.stderr)
        return 1
    print("the check of the bytes of a proof refuses "
          + ", ".join(f"{len(found)} {what}" for what, found in tried.items()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
