module

import Quod.Frontend.Text
meta import Quod.Frontend.Refusal
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Tests of the tokens of a text

The tokens are compared with lists written by hand, places included, and each rule of the first
stage has a text that breaks it. The kernel decides each comparison.
-/

namespace QuodTests.Frontend.Text

open Quod.Datum Quod.Frontend

/-! ## Tokens and their places -/

example :
    tokensOf (characters% "ab := x1.0") =
      .ok [
        ⟨⟨1, 1⟩, .name key% "ab"⟩, ⟨⟨1, 4⟩, .symbol key% ":="⟩, ⟨⟨1, 7⟩, .name key% "x1"⟩,
        ⟨⟨1, 9⟩, .symbol key% "."⟩, ⟨⟨1, 10⟩, .number 0⟩, ⟨⟨1, 11⟩, .newline⟩,
        ⟨⟨1, 11⟩, .finish⟩] := by
  kernel_rfl

-- A path has the key of the name with dots, and is another token than that name.
example :
    tokensOf (characters% "field::mul(a)") =
      .ok [
        ⟨⟨1, 1⟩, .path key% "field.mul"⟩, ⟨⟨1, 11⟩, .symbol key% "("⟩,
        ⟨⟨1, 12⟩, .name key% "a"⟩, ⟨⟨1, 13⟩, .symbol key% ")"⟩, ⟨⟨1, 14⟩, .newline⟩,
        ⟨⟨1, 14⟩, .finish⟩] := by
  kernel_rfl

-- Two characters are one symbol where the language has it: a range is no number with a dot.
example :
    valueOf (·.map (·.tok)) (tokensOf (characters% "0..12 <- -> == = <a>: _")) =
      some [
        .number 0, .symbol key% "..", .number 12, .symbol key% "<-", .symbol key% "->",
        .symbol key% "==", .symbol key% "=", .symbol key% "<", .name key% "a",
        .symbol key% ">", .symbol key% ":", .symbol key% "_", .newline, .finish] := by
  kernel_rfl

-- `<=` is one symbol and opens no bracket. One stroke is a symbol, and two start a comment.
example :
    valueOf (·.map (·.tok)) (tokensOf (characters% "a <= b / c// d")) =
      some [
        .name key% "a", .symbol key% "<=", .name key% "b", .symbol key% "/", .name key% "c",
        .newline, .finish] := by
  kernel_rfl

/-! ## Strings -/

-- A string is one token of the bytes that it stands for. Neither a bracket nor two strokes have a
-- meaning in it, and the token after it stands where the text has it.
example :
    tokensOf (characters% "f(\"a//(]\\x0a\\xff ~\", b) // c") =
      .ok [
        ⟨⟨1, 1⟩, .name key% "f"⟩, ⟨⟨1, 2⟩, .symbol key% "("⟩,
        ⟨⟨1, 3⟩, .string [97, 47, 47, 40, 93, 10, 255, 32, 126]⟩, ⟨⟨1, 20⟩, .symbol key% ","⟩,
        ⟨⟨1, 22⟩, .name key% "b"⟩, ⟨⟨1, 23⟩, .symbol key% ")"⟩, ⟨⟨1, 24⟩, .newline⟩,
        ⟨⟨1, 24⟩, .finish⟩] := by
  kernel_rfl

example :
    tokensOf (characters% "\"\"  // d") =
      .ok [⟨⟨1, 1⟩, .string []⟩, ⟨⟨1, 3⟩, .newline⟩, ⟨⟨1, 3⟩, .finish⟩] := by
  kernel_rfl

-- The quote and the stroke back are written by their numbers.
example :
    valueOf (·.map (·.tok)) (tokensOf (characters% "\"\\x22\\x5c\\x00\"")) =
      some [.string [34, 92, 0], .newline, .finish] := by
  kernel_rfl

-- A string ends on its line.
example : refusedAt .text 1 3 .openString (tokensOf (characters% "a \"b\nc\"")) = true := by
  kernel_rfl

-- A quote that nothing closes: the string is not read as ended by the end of the text.
example : refusedAt .text 1 1 .openString (tokensOf (characters% "\"b\\x22")) = true := by
  kernel_rfl

/-- Whether a string that holds these characters after two others is refused at the first of
them. -/
def noString (characters : List Nat) : Bool :=
  refusedAt .text 1 4 .stringCharacter (tokensOf ((characters% "\"ab") ++ characters ++ [34]))

-- A character beside those of ASCII, a hidden one, a tab and the last of ASCII.
example : [0x00E9, 0x202E, 0x200B, 0x0009, 0x007F, 0x1F600].all (noString [·]) = true := by
  kernel_rfl

-- A stroke back without `x`, one digit, a large letter, and the end of the string.
example : [characters% "\\n", characters% "\\\\", characters% "\\x4", characters% "\\x4g",
    characters% "\\x0A", characters% "\\X0a", characters% "\\"].all noString = true := by
  kernel_rfl

-- A character that is written as itself is not written by its number, so bytes have one string.
example : [characters% "\\x41", characters% "\\x20", characters% "\\x7e"].all noString = true := by
  kernel_rfl

/-! ## Lines and suites -/

-- Lines with a comment or with nothing are no lines, at any column. Two suites end at once.
example :
    tokensOf (characters% "a:
    b:

      // a comment: é, 문
        c // more
d") =
      .ok [
        ⟨⟨1, 1⟩, .name key% "a"⟩, ⟨⟨1, 2⟩, .symbol key% ":"⟩, ⟨⟨1, 3⟩, .newline⟩,
        ⟨⟨2, 5⟩, .indent⟩, ⟨⟨2, 5⟩, .name key% "b"⟩, ⟨⟨2, 6⟩, .symbol key% ":"⟩,
        ⟨⟨2, 7⟩, .newline⟩,
        ⟨⟨5, 9⟩, .indent⟩, ⟨⟨5, 9⟩, .name key% "c"⟩, ⟨⟨5, 10⟩, .newline⟩,
        ⟨⟨6, 1⟩, .dedent⟩, ⟨⟨6, 1⟩, .dedent⟩, ⟨⟨6, 1⟩, .name key% "d"⟩, ⟨⟨6, 2⟩, .newline⟩,
        ⟨⟨6, 2⟩, .finish⟩] := by
  kernel_rfl

-- Inside a bracket a line goes on at any column, and the suites are as they were.
example :
    valueOf (·.map (·.tok)) (tokensOf (characters% "a(
  b,
         c):
    d")) =
      some [
        .name key% "a", .symbol key% "(", .name key% "b", .symbol key% ",", .name key% "c",
        .symbol key% ")", .symbol key% ":", .newline, .indent, .name key% "d", .newline, .dedent,
        .finish] := by
  kernel_rfl

-- The end of the last line may be written or not.
example : tokensOf (characters% "a\n") = tokensOf (characters% "a") := by kernel_rfl

-- What stands after the last token of a line, or of the text, moves no place.
example :
    tokensOf (characters% "a:\n    b  // last  \n\n  // the end\n\n") =
      .ok [
        ⟨⟨1, 1⟩, .name key% "a"⟩, ⟨⟨1, 2⟩, .symbol key% ":"⟩, ⟨⟨1, 3⟩, .newline⟩,
        ⟨⟨2, 5⟩, .indent⟩, ⟨⟨2, 5⟩, .name key% "b"⟩, ⟨⟨2, 6⟩, .newline⟩,
        ⟨⟨2, 6⟩, .dedent⟩, ⟨⟨2, 6⟩, .finish⟩] := by
  kernel_rfl

/-! ## Texts that have no tokens -/

example : refusedAt .text 1 3 .character (tokensOf (characters% "a ? b")) = true := by kernel_rfl

-- A letter that is not of the English alphabet is no part of a name.
example : refusedAt .text 1 2 .character (tokensOf (characters% "aé")) = true := by kernel_rfl

-- A tab is no space.
example : refusedAt .text 2 1 .character (tokensOf (characters% "a:\n\tb")) = true := by
  kernel_rfl

-- An end of line of two characters: the first of them is refused where it stands.
example : refusedAt .text 1 2 .character (tokensOf (characters% "a\r\nb")) = true := by
  kernel_rfl

/-- Whether a comment that holds a character is refused at the character. -/
def hidden (c : Nat) : Bool :=
  refusedAt .text 1 6 .hiddenCharacter (tokensOf ((characters% "a // ") ++ [c, 98]))

-- A mark that turns the direction of the line would show another comment than the text has.
example : [0x061C, 0x200E, 0x200F, 0x202A, 0x202B, 0x202C, 0x202D, 0x202E,
    0x2066, 0x2067, 0x2068, 0x2069].all hidden = true := by kernel_rfl

-- A viewer may end the line at these, and show what follows as code.
example : [0x000B, 0x000C, 0x000D, 0x0085, 0x2028, 0x2029].all hidden = true := by kernel_rfl

-- A viewer shows these as nothing.
example : [0x0000, 0x0008, 0x007F, 0x00AD, 0x034F, 0x115F, 0x1160, 0x17B4, 0x180E, 0x200B,
    0x200C, 0x200D, 0x2060, 0x2064, 0x206F, 0x3164, 0xFE0F, 0xFEFF, 0xFFA0, 0xFFF9,
    0xE0001, 0xE007F].all hidden = true := by kernel_rfl

-- These numbers are no character.
example : [0xD800, 0xDFFF, 0x110000].all hidden = true := by kernel_rfl

-- Characters beside those are shown, and a comment holds them.
example : [0x0020, 0x00A0, 0x00AE, 0x00E9, 0x2010, 0x2027, 0x202F, 0x2070, 0x3131, 0xBB38,
    0xFFFC, 0x1F600].any hidden = false := by kernel_rfl

example : refusedAt .text 2 3 .indentation (tokensOf (characters% "a:\n  b")) = true := by
  kernel_rfl

-- One line starts one suite.
example : refusedAt .text 2 9 .indentation (tokensOf (characters% "a:\n        b")) = true := by
  kernel_rfl

-- A suite starts after a line that ends with `:`, and nowhere else. A comment ends no line.
example : refusedAt .text 2 5 .indentation (tokensOf (characters% "a\n    b")) = true := by
  kernel_rfl

example : refusedAt .text 1 5 .indentation (tokensOf (characters% "    a")) = true := by
  kernel_rfl

example : refusedAt .text 3 5 .indentation (tokensOf (characters% "a: b\n// c:\n    d")) =
    true := by kernel_rfl

example : valueOf (·.map (·.tok)) (tokensOf (characters% "a: // b\n\n    c")) =
    some [.name key% "a", .symbol key% ":", .newline, .indent, .name key% "c", .newline, .dedent,
      .finish] := by kernel_rfl

-- A line goes back to the column of a suite.
example :
    refusedAt .text 3 3 .indentation (tokensOf (characters% "a:\n    b\n  c")) = true := by
  kernel_rfl

example : refusedAt .text 1 5 .leadingZero (tokensOf (characters% "a = 01")) = true := by
  kernel_rfl

example : refusedAt .text 1 4 .closing (tokensOf (characters% "f(a]")) = true := by kernel_rfl

example : refusedAt .text 1 2 .closing (tokensOf (characters% "a)")) = true := by kernel_rfl

-- The first bracket that nothing closes, and not the end of the text.
example : refusedAt .text 1 2 .opening (tokensOf (characters% "f(a, g(b\nc")) = true := by
  kernel_rfl

/-! ## What a refusal says -/

#guard (Refusal.mk ⟨3, 7⟩ .leadingZero).shown =
  "3:7: text: a number is written without a zero in front"

-- What is not declared is shown, by its sort and its name, and so are two versions.
#guard [Mention.function key% "a.b", .type key% "field", .kind key% "tree",
    .operation (.declared key% "draw"), .operation (.ofKind key% "tree" .query)].map (fun mention =>
      (Refusal.mk ⟨2, 5⟩ (.check (.undeclared mention "slot"))).shown) =
  ["the function `a::b`", "the type `field`", "the kind `tree`", "the operation `draw`",
    "the kind `tree`"].map (fun said =>
      s!"2:5: code: the check of the code refuses this: not declared, {said} (slot)")
#guard (Refusal.mk ⟨2, 5⟩ (.twoVersions key% "tree" 1 2)).shown =
  "2:5: scheme: the text uses `tree` at version 1, and its deployment at version 2"

-- So is the name of a protocol that a declaration has as well.
#guard (Refusal.mk ⟨2, 5⟩ (.inScope key% "n")).shown =
  "2:5: name: the protocol has a static natural or a port `n`, which is in scope here: this " ++
    "declaration and those before it have other names"

-- A token is shown as a text writes it.
#guard [Tok.string [97, 34, 10, 255], .path key% "a.b", .symbol key% "<="].map Tok.shown =
  ["`\"a\\x22\\x0a\\xff\"`", "`a::b`", "`<=`"]

end QuodTests.Frontend.Text
