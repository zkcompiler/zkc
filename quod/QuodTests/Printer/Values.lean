module

public meta import Quod.Datum.Equality
public meta import QuodTests.Codec.Words
public meta import QuodTests.Support.Printed

/-!
# Values that are hard to say

Sizes that no operation on sizes gives, keys whose bytes are no text or hold the marks of a string,
bytes, and code in which blocks stand deep in one another. Of each, Lean reads in the printed source
the value itself. Some sources are written here, so a change of the form is seen. Where one word of
a source is another, Lean reads another value.
-/

namespace QuodTests.Printer.Values

open Quod.Datum Quod.Printer QuodTests.Codec

public meta section

/-! ## Sizes -/

/-- Sizes that the operations give. -/
def built : List Size := [
  .literal 0, .literal 7, .add (.parameter 1) (.literal 2),
  .add (.mul (.literal 3) (.mul (.parameter 0) (.index 1)))
    (.two (.add (.parameter 2) (.literal 1))),
  .select [1, 0, 5] (.index 0), .sum (.select [2, 3] (.index 0)) (.parameter 0),
  .two (.two (.parameter 0))]

/-- Zero as a term, which no operation gives. -/
def nought : Size := .mk [.mk 0 [] (.mk [])]

/-- Sizes that no operation gives: a term that is zero, two terms of one product, factors in another
order, a power of two that is a number, and zero as a term in the exponent, in the read of a table
and in a sum. -/
def raw : List Size := [
  nought,
  .mk [.mk 1 [.parameter 0] (.mk []), .mk 1 [.parameter 0] (.mk [])],
  .mk [.mk 1 [.index 0, .parameter 0] (.mk [])],
  .mk [.mk 1 [] (.literal 1)],
  .mk [.mk 1 [.parameter 0] nought],
  .mk [.mk 1 [.select [4, 5] nought] (.mk [])],
  .mk [.mk 1 [.sum nought (.parameter 1)] (.mk [])]]

#guard built.map (fun size => decide ((sizeBuilt size).size = size)) = List.replicate 7 true
#guard raw.map (fun size => decide ((sizeBuilt size).size = size)) = List.replicate 7 false

#guard printed% built = built
#guard printed% raw = raw

#guard built.map (fun size => (written size).text) = [
  ".literal 0", ".literal 7", ".add (.parameter 1) (.literal 2)",
  ".add (.mul (.literal 2) (.two (.parameter 2))) " ++
    "(.mul (.mul (.literal 3) (.parameter 0)) (.index 1))",
  ".select [1, 0, 5] (.index 0)", ".sum (.select [2, 3] (.index 0)) (.parameter 0)",
  ".two (.two (.parameter 0))"]
#guard (raw.take 2).map (fun size => (written size).text) = [
  ".mk [.mk 0 [] (.mk [])]",
  ".mk [.mk 1 [.parameter 0] (.mk []), .mk 1 [.parameter 0] (.mk [])]"]

/-! ## Keys and bytes -/

/-- Keys of names with the marks of a string, a line break, a letter that is no ASCII and a zero;
the key of no byte; and keys of bytes that are no text. -/
def keys : List Key := [
  key% "tree.leaf", key% "a \"b\" \\ c", key% "two\nlines", key% "«end»", key% "é", key% "\x00",
  key% "", .ofBytes ⟨#[255]⟩, .ofBytes ⟨#[97, 200]⟩]

#guard printed% keys = keys
#guard keys.map (fun key => (written key).text) = [
  "key% \"tree.leaf\"", "key% \"a \\\"b\\\" \\\\ c\"", "key% \"two\\nlines\"", "key% \"«end»\"",
  "key% \"é\"", "key% \"\\x00\"", "key% \"\"", ".mk 256", ".mk 25289"]

def bytes : List Expression := [.bytes ⟨#[]⟩, .bytes ⟨#[0, 10, 34, 92, 255]⟩]

#guard words (printed% bytes) == words bytes

/-! ## Blocks in blocks -/

/-- Branches in one another, so many deep. -/
def nested : Nat → Body
  | 0 => .mk [.compute .bool (.boolean true)] 0
  | depth + 1 =>
    .mk [.branch .bool .boolean 0 [nested depth, .mk [.compute .bool (.boolean false)] 0]] 0

#guard words (printed% (nested 16)) == words (nested 16)

/-- A body of many statements, each of which stands in a line of its own. -/
def long (count : Nat) : Body :=
  .mk ((List.range count).map fun position => .compute .nat (.natural (.literal position))) 7

#guard words (printed% (long 300)) == words (long 300)

/-! ## A source with another word -/

def signature : Signature :=
  ⟨2, [.sequence (.primitive key% "field") (.two (.parameter 1)), .bounded (.parameter 0)], .bool,
    ⟨[.ofKind key% "word" .query], [.hear 3]⟩⟩

#guard (read% (written signature).text : Signature) = signature

/-- The source of the signature with one word in the place of another. -/
def changed (old new : String) : String := (written signature).text.replace old new

#guard (read% (changed "\"field\"" "\"group\"") : Signature) ≠ signature
#guard (read% (changed ".two" ".mul (.literal 2)") : Signature) ≠ signature
#guard (read% (changed "query" "send") : Signature) ≠ signature
#guard (read% (changed "hear 3" "hear 4") : Signature) ≠ signature

end

end QuodTests.Printer.Values
