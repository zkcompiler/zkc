module

public import Quod.Datum.Key

/-!
# Tokens

A text is read as a list of tokens, each with the place at which it starts: a word of the
language, a name, a path, a number, a string, a symbol, the end of a line, and the start and the
end of an indented suite. Names, words and symbols are held as keys, so that two of them are
compared as two numbers. A path `a::b` is the name of a declaration that a unit gives, of the query
of a kind of oracle message (`entries::query`) or, in a bound, of what the use `a` of a deployment
has under the name `b`: a class of queries that it counts, or the number that it gives a setting.
Its key is the key of `a.b`. A text gives such a name to nothing.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- A place in a text: the line and the column, both counted from one. -/
structure Position where
  line : Nat
  column : Nat
  deriving DecidableEq

/-- What a token is, without its place. -/
inductive Tok where
  /-- A word that has a meaning of its own (`words`). -/
  | word (key : Key)
  | name (key : Key)
  /-- `a::b`, under the key of `a.b`. -/
  | path (key : Key)
  | number (value : Nat)
  /-- `"…"`, by the bytes that it stands for. -/
  | string (bytes : List UInt8)
  /-- A symbol, under the key of its characters. -/
  | symbol (key : Key)
  /-- The end of a line that is outside every bracket. -/
  | newline
  /-- A line starts one suite further in than the line before it. -/
  | indent
  /-- A suite ends. -/
  | dedent
  | finish
  deriving DecidableEq

/-- A token and the place at which it starts. -/
structure Token where
  position : Position
  tok : Tok

/-- A character that a string holds as itself: a space or a character of ASCII that is shown, but
for the quote and `\`. -/
def isPlain (c : Nat) : Bool := 32 ≤ c && c ≤ 126 && c != 34 && c != 92

/-- The words that have a meaning of their own, and so are the name of nothing. -/
def words : List Key := [
  key% "module", key% "pub", key% "type", key% "def", key% "protocol", key% "roles",
  key% "public", key% "given", key% "asks", key% "return", key% "guard", key% "mut", key% "if",
  key% "then", key% "else", key% "for", key% "in", key% "carry", key% "collect", key% "and",
  key% "or", key% "not", key% "true", key% "false", key% "sample", key% "send", key% "privately",
  key% "to", key% "from", key% "as", key% "draw", key% "ask", key% "all"]

/-- The names of the types of the language itself. A text gives none of them to anything. -/
def typeWords : List Key := [
  key% "bool", key% "nat", key% "bytes", key% "index", key% "Oracle"]

end

end Quod.Frontend
