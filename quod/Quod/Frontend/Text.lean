module

public import Quod.Frontend.Refusal

/-!
# From characters to tokens

A text is a list of characters, each given as the number of its code point, so that the kernel
reads it as it reads any list of numbers. The reading goes line by line and, in a line,
character by character: each function is structural on what it reads.

- A line that holds a space or a comment and nothing else is no line of the program. A comment
  goes from `//` to the end of its line.
- Outside every bracket a line starts at the column of a suite: at that of the line before, at
  that of a suite around it, or four spaces further in where the line before ends with `:`.
  Inside a bracket the lines go on.
- A bracket is closed by the bracket of its form. `<` and `>` are the brackets of static
  arguments and of nothing else: the language orders no values with them.
- A string stands between two quotes on one line. It holds the characters of ASCII that are shown,
  each for its byte, and any other byte as `\x` and two hexadecimal digits. So a sequence of bytes
  is written in one way.
- A character that starts no token is refused where it stands. A comment holds any character
  that is shown, in its place and on its line.
- A line ends after its last token, and so does the text: spaces and comments after that are not
  the place of anything.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-! ## Characters -/

/-- A letter of the alphabet of English. -/
def isLetter (c : Nat) : Bool := (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90)

/-- A decimal digit. -/
def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

/-- A character of a name after its first: a letter, a digit or `_`. -/
def isNamed (c : Nat) : Bool := isLetter c || isDigit c || c == 95

/-- The first and the last of each run of characters that a viewer may show as nothing, as the
end of a line or as a new order of what stands around them:

- the control characters, and the numbers that are no character;
- the separators of lines and paragraphs, `2028` and `2029`;
- the marks of direction, and the characters that Unicode tells a viewer to show as nothing
  (`Default_Ignorable_Code_Point`), such as `200B` and `FEFF`;
- the marks of an annotation, `FFF9` to `FFFB`. -/
def hiddenRuns : List (Nat × Nat) := [
  (0x0000, 0x001F), (0x007F, 0x009F), (0x00AD, 0x00AD), (0x034F, 0x034F), (0x061C, 0x061C),
  (0x115F, 0x1160), (0x17B4, 0x17B5), (0x180B, 0x180F), (0x200B, 0x200F), (0x2028, 0x202E),
  (0x2060, 0x206F), (0x3164, 0x3164), (0xD800, 0xDFFF), (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF),
  (0xFFA0, 0xFFA0), (0xFFF0, 0xFFFB), (0x1BCA0, 0x1BCA3), (0x1D173, 0x1D17A),
  (0xE0000, 0xE0FFF)]

/-- A character that a comment does not hold, since a reader would see another text. -/
def isHidden (c : Nat) : Bool :=
  0x10FFFF < c || hiddenRuns.any fun (first, last) => first ≤ c && c ≤ last

/-! ## Names and numbers -/

/-- The rest of a name: the code of its key after `code`, the number of characters after `read`,
and whether the name is a path. The two colons of a path stand in the key as the byte of `.`. -/
def restOfName : List Nat → (code read : Nat) → (path : Bool) → Nat × Nat × Bool
  | 58 :: 58 :: c :: rest, code, read, path =>
    if isLetter c then restOfName rest ((code * 256 + 47) * 256 + c + 1) (read + 3) true
    else (code, read, path)
  | c :: rest, code, read, path =>
    if isNamed c then restOfName rest (code * 256 + c + 1) (read + 1) path
    else (code, read, path)
  | [], code, read, path => (code, read, path)

/-- The rest of a number: its value after `value` and the number of digits after `read`. -/
def restOfNumber : List Nat → (value read : Nat) → Nat × Nat
  | c :: rest, value, read =>
    if isDigit c then restOfNumber rest (value * 10 + (c - 48)) (read + 1) else (value, read)
  | [], value, read => (value, read)

/-- The token of a name with this key. -/
def nameToken (key : Key) (path : Bool) : Tok :=
  if path then .path key else if words.contains key then .word key else .name key

/-- The symbol at the start of what is left of a line, and its number of characters. -/
def symbolAt : List Nat → Option (Key × Nat)
  | 60 :: 45 :: _ => some (key% "<-", 2)
  | 45 :: 62 :: _ => some (key% "->", 2)
  | 58 :: 61 :: _ => some (key% ":=", 2)
  | 60 :: 61 :: _ => some (key% "<=", 2)
  | 61 :: 61 :: _ => some (key% "==", 2)
  | 46 :: 46 :: _ => some (key% "..", 2)
  -- One character: `( ) * + , - . / : ; < = > @ [ ] ^ _`.
  | c :: _ =>
    if [40, 41, 42, 43, 44, 45, 46, 47, 58, 59, 60, 61, 62, 64, 91, 93, 94, 95].contains c
    then some (⟨c + 1⟩, 1) else none
  | [] => none

/-- The bracket that closes a bracket. -/
def closingOf (key : Key) : Option Key :=
  if key = key% "(" then some key% ")"
  else if key = key% "[" then some key% "]"
  else if key = key% "<" then some key% ">"
  else none

/-! ## Strings -/

/-- The value of a hexadecimal digit. Its letters are small. -/
def hexDigit (c : Nat) : Option Nat :=
  if isDigit c then some (c - 48) else if 97 ≤ c && c ≤ 102 then some (c - 87) else none

/-- The rest of a string from a column on, where its first quote stands at `opening`: its bytes, and
the number of its characters up to the quote that closes it and with that one. -/
def restOfString (opening : Position) : List Nat → (column : Nat) →
    Except Refusal (List UInt8 × Nat)
  | [], _ => refuse opening .openString
  | 34 :: _, _ => .ok ([], 1)
  | 92 :: 120 :: high :: low :: rest, column =>
    match hexDigit high, hexDigit low with
    | some high, some low => do
      let byte := high * 16 + low
      if isPlain byte then refuse ⟨opening.line, column⟩ .stringCharacter
      let (bytes, read) ← restOfString opening rest (column + 4)
      return (byte.toUInt8 :: bytes, read + 4)
    | _, _ => refuse ⟨opening.line, column⟩ .stringCharacter
  | c :: rest, column => do
    if !isPlain c then refuse ⟨opening.line, column⟩ .stringCharacter
    let (bytes, read) ← restOfString opening rest (column + 1)
    return (c.toUInt8 :: bytes, read + 1)

/-! ## A line -/

/-- The first character of a comment that is hidden, by its distance from the start. -/
def hiddenIn : List Nat → Nat → Option Nat
  | [], _ => none
  | c :: rest, read => if isHidden c then some read else hiddenIn rest (read + 1)

/-- The brackets that are open: what closes each, and where it stands. -/
abbrev Brackets := List (Key × Position)

/-- The brackets after a symbol that stands at a place. -/
def bracketsAfter (key : Key) (position : Position) (brackets : Brackets) :
    Except Refusal Brackets :=
  match closingOf key with
  | some closing => .ok ((closing, position) :: brackets)
  | none =>
    if key = key% ")" || key = key% "]" || key = key% ">" then
      match brackets with
      | (closing, _) :: rest => if key = closing then .ok rest else refuse position .closing
      | [] => refuse position .closing
    else .ok brackets

/-- What a line gives: its tokens, the column after the last of them, and the brackets that are
open after the line. -/
structure LineTokens where
  tokens : List Token
  after : Nat
  brackets : Brackets

/-- The tokens of what is left of a line. `skip` characters belong to the token read last, which
ends before the column `after`. -/
def tokensOfLine : List Nat → (skip line column after : Nat) → Brackets →
    Except Refusal LineTokens
  | [], _, _, _, after, brackets => .ok ⟨[], after, brackets⟩
  | _ :: rest, skip + 1, line, column, after, brackets =>
    tokensOfLine rest skip line (column + 1) after brackets
  | c :: rest, 0, line, column, after, brackets =>
    let read (tok : Tok) (more : Nat) (brackets : Brackets) := do
      let found ← tokensOfLine rest more line (column + 1) (column + 1 + more) brackets
      return { found with tokens := ⟨⟨line, column⟩, tok⟩ :: found.tokens }
    if c = 32 then tokensOfLine rest 0 line (column + 1) after brackets
    else if isLetter c then
      let (code, more, path) := restOfName rest (c + 1) 0 false
      read (nameToken ⟨code⟩ path) more brackets
    else if isDigit c then
      let (value, more) := restOfNumber rest (c - 48) 0
      if c = 48 && more ≠ 0 then refuse ⟨line, column⟩ .leadingZero
      else read (.number value) more brackets
    else if c = 34 then do
      let (bytes, more) ← restOfString ⟨line, column⟩ rest (column + 1)
      read (.string bytes) more brackets
    else match c, rest with
      | 47, 47 :: comment =>
        match hiddenIn comment (column + 2) with
        | some place => refuse ⟨line, place⟩ .hiddenCharacter
        | none => .ok ⟨[], after, brackets⟩
      | _, _ => match symbolAt (c :: rest) with
        | none => refuse ⟨line, column⟩ .character
        | some (key, length) => do
          let brackets ← bracketsAfter key ⟨line, column⟩ brackets
          read (.symbol key) (length - 1) brackets

/-! ## The lines -/

/-- The lines of a text: what stands between the ends of lines. -/
def lines : List Nat → List (List Nat)
  | [] => [[]]
  | 10 :: rest => [] :: lines rest
  | c :: rest => match lines rest with
    | line :: others => (c :: line) :: others
    | [] => [[c]]

/-- The number of spaces at the start of a line. -/
def spacesBefore : List Nat → Nat
  | 32 :: rest => spacesBefore rest + 1
  | _ => 0

/-- The ends of suites at a place. -/
def dedents (position : Position) : Nat → List Token
  | 0 => []
  | count + 1 => ⟨position, .dedent⟩ :: dedents position count

/-- The number of suites around a line that starts after `spaces` spaces, where the line before
it stands in `depth` suites, and the tokens that say so. One more suite starts where that line
`opens` one. -/
def layoutTokens (position : Position) (spaces depth : Nat) (opens : Bool) :
    Except Refusal (Nat × List Token) :=
  if spaces = 4 * depth then .ok (depth, [])
  else if opens && spaces = 4 * depth + 4 then .ok (depth + 1, [⟨position, .indent⟩])
  else if spaces % 4 = 0 && spaces < 4 * depth then
    .ok (spaces / 4, dedents position (depth - spaces / 4))
  else refuse position .indentation

/-- The tokens of lines, the first of which is the line of the number `line`: `depth` suites are
open, and the brackets `brackets`, and the last token before them ends at `before`. It is a `:`
where `opens`, and then a suite can start. -/
def tokensOfLines : List (List Nat) → (line depth : Nat) → (opens : Bool) → Brackets →
    (before : Position) → Except Refusal (List Token)
  | [], _, depth, _, brackets, before =>
    match brackets.getLast? with
    | some (_, position) => refuse position .opening
    | none => .ok (dedents before depth ++ [⟨before, .finish⟩])
  | text :: rest, line, depth, opens, brackets, before => do
    let found ← tokensOfLine text 0 line 1 1 brackets
    if found.tokens.isEmpty then tokensOfLines rest (line + 1) depth opens found.brackets before
    else
      let spaces := spacesBefore text
      let (inside, suites) ←
        if brackets.isEmpty then layoutTokens ⟨line, spaces + 1⟩ spaces depth opens
        else .ok (depth, [])
      let after : Position := ⟨line, found.after⟩
      let ending := if found.brackets.isEmpty then [⟨after, .newline⟩] else []
      let opening := found.tokens.getLast?.any (·.tok = .symbol key% ":")
      return suites ++ found.tokens ++ ending ++
        (← tokensOfLines rest (line + 1) inside opening found.brackets after)

/-- **The tokens of a text**, or the place at which it has none. -/
def tokensOf (text : List Nat) : Except Refusal (List Token) :=
  tokensOfLines (lines text) 1 0 false [] ⟨1, 1⟩

end

end Quod.Frontend
