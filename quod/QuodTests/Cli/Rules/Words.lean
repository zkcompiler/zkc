module

public meta import Quod.Cli.Rules.Function
public meta import Quod.Cli.Rules.Line

/-!
# The words of printed terms

A printed module is text. Here are the pieces that it is made of: brackets by how strongly a term
holds together, names that do not meet, and lines of the width.
-/

namespace QuodTests.Cli.Rules.Words

open Quod.Cli.Rules

meta section

def a : Phrase := word "a"
def b : Phrase := word "b"
def c : Phrase := word "c"

/-! ## Brackets -/

#guard ((a.plus b).times c).text = "(a + b) * c"
#guard ((a.times b).plus c).text = "a * b + c"
#guard ((a.minus b).minus c).text = "a - b - c"
#guard (a.minus (b.minus c)).text = "a - (b - c)"
#guard ((a.plus b).power c).text = "(a + b) ^ c"
-- A multiple binds more than a product and less than a power, and goes to the right.
#guard ((a.multiple b).plus c).text = "a • b + c"
#guard (a.multiple (b.plus c)).text = "a • (b + c)"
#guard ((a.times b).multiple c).text = "(a * b) • c"
#guard (a.multiple (b.multiple c)).text = "a • b • c"
#guard ((a.multiple b).multiple c).text = "(a • b) • c"
#guard (apply "f" [a, a.times b, apply "g" [c]]).text = "f a (a * b) (g c)"
#guard (apply "f" []).text = "f"
#guard ((apply "f" [a]).part 1).text = "(f a).2.1"
#guard ((a.equals b).holds).text = "(a = b) = true"
#guard (conjunction [a, a.equals b]).text = "a ∧ a = b"
#guard (conjunction []).text = "True"
-- Of two truth values "and" binds more than "or", and an equality more than both.
#guard ((a.either b).both c).text = "(a || b) && c"
#guard ((a.both b).either c).text = "a && b || c"
#guard (a.either (b.both c)).text = "a || b && c"
#guard ((a.both b).both c).text = "a && b && c"
#guard (a.both (b.both c)).text = "a && (b && c)"
#guard (a.either (b.either c)).text = "a || (b || c)"
#guard ((a.either b).holds).text = "(a || b) = true"
-- A negation takes the next term, and an equality behind it would be a part of that.
#guard (a.both b.negated).text = "a && !b"
#guard ((a.both b).negated).text = "!(a && b)"
#guard (apply "f" [a, b.negated]).text = "f a (!b)"
#guard ((apply "f" [a]).negated.equals b).text = "(!f a) = b"
#guard (tuple []).text = "()"
#guard (tuple ["a", "b"]).text = "(a, b, ())"

/-! ## Functions of names

A term that is a function at these names is that function. -/

#guard (function "i" "a").text = "fun i => a"
#guard (function "i" "fun j => a").text = "fun i j => a"
#guard (under ["x", "y"] (apply "f" [a, word "x", word "y"])).text = "f a"
#guard (under ["x", "y"] (apply "f" [word "y", word "x"])).text = "fun x y => f y x"
#guard (under ["x", "y"] (apply "f" [word "x", a])).text = "fun x _ => f x a"
-- The name stands in the function too, so the function is not one of the name.
#guard (under ["x"] (apply "f" [word "x", word "x"])).text = "fun x => f x x"

/-! ## Names -/

#guard uses "s.1 + state" "s"
#guard !uses "state" "s"
#guard occurrences "x + x2 * x" "x" = 2
#guard put "x + x2 * x" "x" "(a)" = "(a) + x2 * (a)"
-- A name with a dot in it is one name.
#guard mentions "(Round.check a)" "Round.check"
#guard !mentions "Round.check2 a" "Round.check"
#guard !mentions "Other.Round.check a" "Round.check"

#guard unused ["x", "x2"] "x" = "x3"
#guard distinct ["message", "coin", "message"] = ["message1", "coin", "message2"]
-- The number behind a name may make a name that is there.
#guard distinct ["x", "x", "x2"] = ["x1", "x2", "x22"]
-- A name that stands for something else has a prime behind it.
#guard renamed ["F", "I"].contains ["n", "F", "F2"] = ["n", "F'", "F2"]
#guard renamed ["F", "I"].contains ["_", "_"] = ["_", "_2"]
#guard ["a_b", "a_"].all (underscores · |>.isNone) && (underscores "a__b").isSome
#guard letter ["i", "j"] (["i"].contains ·) = "j"
#guard letter ["i", "j"] (["i", "j", "j2"].contains ·) = "j3"
-- A place has a letter that the text around it has no use of.
#guard placeOf (fun place => s!"s {place.text}") = "j"
#guard placeOf (fun place => s!"j {place.text}") = "k"

/-! ## Marks

A term has the classes of Lean by which it is computed, each by its number. -/

#guard computedBy (a.plus b).text = []
#guard computedBy ((computed [2, 0] (a.plus b)).times (computed [0] c)).text = [2, 0]
#guard unmarked ((computed [2, 0] (a.plus b)).times (computed [0] c)).text = "(a + b) * c"
-- A function of the text has its namespace where a variable of the declaration has its name.
#guard plainly "Rules" [] [s!"theorem one (x : F) : {ofText "value"} x = x"] =
  ["theorem one (x : F) : value x = x"]
#guard plainly "Rules" [] ["/-- Of a value. -/", s!"theorem one : {ofText "value"} 1 = 1"] =
  ["/-- Of a value. -/", "theorem one : value 1 = 1"]
#guard plainly "Rules" [] ["theorem one (value : F) :", s!"    {ofText "value"} value = 1"] =
  ["theorem one (value : F) :", "    Rules.value value = 1"]
-- And so it has in the declarations of a protocol behind whose name its own stands too.
#guard plainly "Rules" ["Round.value"]
    ["/-- Of a value. -/", s!"theorem Round.step1 : {ofText "value"} 1 = 1"] =
  ["/-- Of a value. -/", "theorem Round.step1 : Rules.value 1 = 1"]
#guard plainly "Rules" ["Round.value"] [s!"theorem Other.step1 : {ofText "value"} 1 = 1"] =
  ["theorem Other.step1 : value 1 = 1"]
#guard titleOf ["omit [Ring F] in", "/-- Of one. -/", "theorem Round.one{x : F} : x = x"] =
  some "Round.one"
-- Lean looks behind each part of the name of the declaration, and not behind the whole.
#guard isHiddenIn ["Round.value"] "Round.Passes.mono" "value"
#guard isHiddenIn ["Round.Passes.value"] "Round.Passes.mono" "value"
#guard !isHiddenIn ["Round.value"] "Round" "value"
#guard !isHiddenIn ["Round.value"] "value" "value"
-- The name of the function is no use of the variable.
#guard orBlank s!"{ofText "value"} x" "value" = "_"
-- A letter or a word of the printer may have a number behind it.
#guard ["i", "x2", "known", "known2"].all (isOwn ownWords)
#guard !["Round", "total", "knowns"].any (isOwn ownWords)
-- A term with an operation of the unit in it is known by a mark, which goes with the others.
#guard operates (operated [0] (a.plus b)).text && !operates (computed [0] (a.plus b)).text
#guard computedBy (operated [2] (a.plus b)).text = [2]
#guard unmarked ((operated [2] (a.plus b)).times c).text = "(a + b) * c"
-- Where something has no word, the first reason that is said is the one that is given.
#guard lacking [a.text, (a.plus b).text] = none
#guard lacking [nothing.text] = some unworded
#guard lacking [(a.plus nothing).text, ((wordless "one").plus (wordless "two")).text] = some "one"

/-! ## A part of a state that is applied

Lean takes an item of a part only where the type of the state is written. A part is applied where it
is the first of its term, whatever stands before the term, and is not where it is an argument. -/

#guard ["(s.1, s.2.1 && s.1 0, ())", "(s.1, x || s.1 0, ())", "(s.1, !s.1 0, ())",
  "(s.1, decide (x = s.1 0), ())", "(s.1, x • s.1 i, ())", "(s.1 (i + 1), ())",
  "if i < 1 then s.1 0 else x", "(x, f (s.2.1 i) y, ())"].all (appliesPart · "s")
#guard !["(s.1, s.2.1 && x, ())", "(s.1, f s.1 0, ())", "(s.1, f (F := F) s.1 0, ())",
  "(xs.1 0, ())", "if s.1 then x else y", "(x.s.1 0, ())"].any (appliesPart · "s")
-- A mark behind what stands before the part is no word between the two.
#guard !appliesPart s!"({(computed [0] (word "nth")).text} s.1 0, ())" "s"

/-! ## Lines -/

def terms (count : Nat) : String :=
  " ".intercalate (List.replicate count "(f (g a) b)")

def fits (lines : List String) : Bool :=
  lines.all (·.length ≤ width)

/-- The words of some lines, in one line. -/
def again (lines : List String) : String :=
  " ".intercalate (lines.map (·.trimAscii.toString))

#guard balanced [] (terms 8) = [terms 8]
#guard fits (balanced [] (terms 40)) && again (balanced [] (terms 40)) = terms 40
#guard fits (filled (terms 40)) && again (filled (terms 40)) = terms 40
-- A line is broken where the fewest brackets are open, though more words would fit.
#guard balanced [] s!"theorem name : {terms 6} (f (g (h a b c d e f)) (g (h a b c d e f)))" =
  [s!"theorem name : {terms 6}", "    (f (g (h a b c d e f)) (g (h a b c d e f)))"]
-- What follows the mark stands on a line of its own.
#guard balanced [] "  one⏎two" = ["  one", "      two"]
-- A tactic stays with its configuration, and a comment has its mark in each line.
#guard (filled s!"{terms 7} (by decide +kernel) rfl").map (·.contains "by decide +kernel") =
  [false, true]
#guard (balanced [] s!"-- {terms 12}").all (·.startsWith "-- ")
-- A word that is longer than a line stays whole.
#guard balanced [] ("".pushn 'x' 120) = ["".pushn 'x' 120]

/-- A line whose last blank within the width stands behind the name of a type. -/
def typed : String := "".pushn 'x' 91 ++ " Element I and more"

-- The name of a type of the unit stays with what stands behind it.
#guard (balanced [] typed).map (·.endsWith " Element") = [true, false]
#guard balanced ["Element"] typed = ["".pushn 'x' 91, "    Element I and more"]

end

end QuodTests.Cli.Rules.Words
