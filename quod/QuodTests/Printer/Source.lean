module

public meta import QuodTests.Codec.Forms
public meta import QuodTests.Support.Printed
public import Quod.Datum.Resolved

/-!
# A module of data and its source

The source of a small module is written here in full: its imports, its text in lines of the width,
its declarations, and a name in the place of what is declared above. Lean reads in it the values
that were printed. In a second module the first parts of the names are words of Lean, types of the
module, its other names, and the second parts themselves. In a third a part of a value has a name of
its own further down.
-/

namespace QuodTests.Printer.Source

open Quod.Datum Quod.Printer QuodTests.Codec

public meta section

def vocabulary : Vocabulary := ⟨[⟨key% "field", true⟩], [], [], []⟩

/-- A definition that gives its argument. -/
def same : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence (.primitive key% "field") (.parameter 0)],
    .sequence (.primitive key% "field") (.parameter 0), ⟨[], []⟩⟩
  body := .mk [] 0

/-- A definition with a slot for that one. -/
def twice : Def := { same with
  slots := [same.signature]
  body := .mk [
    .call (.sequence (.primitive key% "field") (.parameter 0)) 0 [.parameter 0] [0],
    .call (.sequence (.primitive key% "field") (.parameter 0)) 0 [.parameter 0] [0]] 0 }

def module : Quod.Printer.Source where
  imports := [`Quod.Datum.Resolved]
  title := "Two definitions"
  paragraphs := ["The first gives its argument, and the second calls the first two times. " ++
    "This paragraph goes on in a second line."]
  space := `QuodTests.Printer.Source.Printed
  declarations := [
    ⟨`fileDigest, "A digest.", .digest (2 ^ 248)⟩,
    ⟨`vocabulary, "What both declare.", .vocabulary vocabulary⟩,
    ⟨`same.code, "It gives its argument.", .definition same⟩,
    ⟨`twice.code, "It calls the other.", .definition twice⟩,
    ⟨`twice.linked, "`twice` with what it calls.",
      .code (.mk twice 1 [] [] [(.mk same 1 [] [] [] [], [.parameter 0])] [])⟩]

/-- The source of the module. -/
def written : String := "module

public import Quod.Datum.Resolved

/-!
# Two definitions

The first gives its argument, and the second calls the first two times. This paragraph goes on in a
second line.
-/

namespace QuodTests.Printer.Source.Printed

open Quod.Datum

@[expose] public section

/-- A digest. -/
def fileDigest : Nat := 0x0100000000000000000000000000000000000000000000000000000000000000

/-- What both declare. -/
def vocabulary : Vocabulary where
  types := [⟨key% \"field\", true⟩]
  functions := []
  operations := []
  kinds := []

/-- It gives its argument. -/
def same.code : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [.sequence (.primitive key% \"field\") (.parameter 0)],
    .sequence (.primitive key% \"field\") (.parameter 0), ⟨[], []⟩⟩
  body := .mk [] 0

/-- It calls the other. -/
def twice.code : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [same.code.signature]
  packages := []
  signature := ⟨1, [.sequence (.primitive key% \"field\") (.parameter 0)],
    .sequence (.primitive key% \"field\") (.parameter 0), ⟨[], []⟩⟩
  body := .mk [
    .call (.sequence (.primitive key% \"field\") (.parameter 0)) 0 [.parameter 0] [0],
    .call (.sequence (.primitive key% \"field\") (.parameter 0)) 0 [.parameter 0] [0]] 0

/-- `twice` with what it calls. -/
def twice.linked : Resolved :=
  .mk twice.code 1 [] [] [(.mk same.code 1 [] [] [] [], [.parameter 0])] []

end

end QuodTests.Printer.Source.Printed
"

#guard module.text = written

/-! ## Names -/

/-- Words of Lean, types and names of the module, and the second parts of names. -/
def firstParts : List String := [
  "end", "match", "fun", "at", "by", "let", "where", "requires", "theorem", "Def", "List",
  "Resolved", "vocabulary", "fileDigest", "code", "linked"]

/-- A definition of so many naturals. -/
def numbered (naturals : Nat) : Def :=
  { same with signature := { same.signature with naturals }, vocabulary := ⟨[], [], [], []⟩ }

/-- Code in hand of each of these definitions, which calls the one before it. -/
def chained : Nat → Resolved
  | 0 => .mk (numbered 0) 0 [] [] [] []
  | last + 1 => .mk (numbered (last + 1)) 0 [] [] [(chained last, [])] []

/-- A module that declares under each first part a definition and the same with what it calls. -/
def names : Quod.Printer.Source := { module with
  space := `QuodTests.Printer.Source.Names
  declarations := ⟨`vocabulary, "None.", .vocabulary ⟨[], [], [], []⟩⟩ ::
    ⟨`fileDigest, "None.", .digest 0⟩ ::
    firstParts.zipIdx.flatMap fun (first, naturals) => [
      ⟨.str (.mkSimple first) "code", "Code.", .definition (numbered naturals)⟩,
      ⟨.str (.mkSimple first) "linked", "Linked.", .code (chained naturals)⟩] }

/-! ## A part that has a name further down -/

/-- The code of `once` stands in what stands above it, and the whole stands again below. -/
def further : Quod.Printer.Source :=
  let whole : Resolved := .mk twice 1 [] [] [(.mk same 1 [] [] [] [], [.parameter 0])] []
  { module with
    space := `QuodTests.Printer.Source.Further
    declarations := [
      ⟨`first.linked, "The whole.", .code whole⟩,
      ⟨`once.code, "A part of it.", .definition same⟩,
      ⟨`second.linked, "The whole again.", .code whole⟩] }

-- The name of the whole stands for it.
#guard further.text.contains "def second.linked : Resolved := first.linked\n"

-- A name stands for a value of its type, and for no other with the same term.
#guard (Written.known "A" (.parts [])).naming [⟨`one, "A", .parts []⟩] == .word "one"
#guard (Written.known "B" (.parts [])).naming [⟨`one, "A", .parts []⟩] == .known "B" (.parts [])

end

end QuodTests.Printer.Source

/-! ## What Lean reads in the sources -/

printed_module QuodTests.Printer.Source.module.text
printed_module QuodTests.Printer.Source.names.text

namespace QuodTests.Printer.Source

open Quod.Datum QuodTests.Codec

public meta section

#guard Printed.fileDigest = 2 ^ 248
#guard Printed.vocabulary = vocabulary
#guard words Printed.same.code = words same
#guard words Printed.twice.code = words twice
#guard words Printed.twice.linked =
  words (Resolved.mk twice 1 [] [] [(.mk same 1 [] [] [] [], [.parameter 0])] [])
#guard words Printed.twice.code ≠ words same

-- Each name stands for its own value, and the last for a value that holds all of them.
#guard [Names.end.code, Names.match.code, Names.fun.code, Names.at.code, Names.by.code,
    Names.let.code, Names.where.code, Names.requires.code, Names.theorem.code, Names.Def.code,
    Names.List.code, Names.Resolved.code, Names.vocabulary.code, Names.fileDigest.code,
    Names.code.code, Names.linked.code].map (·.signature.naturals) = List.range 16
#guard words Names.linked.linked = words (chained 15)
-- In the source each value holds the one above it by its name.
#guard (names.text.splitOn "[(linked.linked, ").length = 1
#guard firstParts.dropLast.all fun first => names.text.contains s!"[({first}.linked, [])]"

end

end QuodTests.Printer.Source
