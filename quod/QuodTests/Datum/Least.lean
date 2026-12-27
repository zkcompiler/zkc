module

public import Quod.Datum.Least
public import Quod.Datum.Check.Code
import Quod.Datum.Check.Least
import Quod.Datum.Equality
import QuodTests.Support.KernelRfl

/-!
# The least vocabulary of a definition

One vocabulary with more than any definition here mentions, and definitions that mention a
declaration in each way: by code, by a type, by an interface, and through another declaration.
The least vocabulary of each is computed and passes the check, and without any one declaration of
it the check refuses the definition. Two headers of one body have one least vocabulary where the
check passes both and one vocabulary holds both, and controls leave each of the two out.
-/

namespace QuodTests.Datum.Least

open Quod.Datum

@[expose] public section

def noStatics : StaticArgs := ⟨[], []⟩

def letter : Ty := .primitive key% "letter"
def colour : Ty := .primitive key% "colour"

/-- A kind of words of two letters, asked at a position and read by a function of its own. -/
def word : KindDecl where
  key := key% "word"
  statics := ⟨0, []⟩
  payload := .tuple [letter, letter]
  index := .bool
  answer := letter
  read := key% "word.at"
  readArgs := noStatics

def aWord : Ty := .handle word.key [] []

/-- A kind that is read by a function with a type parameter that its signature does not write. The
kind gives a handle of a word there, so one kind mentions another. -/
def riddle : KindDecl where
  key := key% "riddle"
  statics := ⟨0, []⟩
  payload := .bool
  index := .bool
  answer := .bool
  read := key% "riddle.at"
  readArgs := ⟨[], [aWord]⟩

/-- A choice of a colour by a letter. -/
def choose : OperationDecl := ⟨.declared key% "choose", ⟨0, []⟩, [letter], colour⟩

/-- A question about a word. -/
def ask : OperationDecl := ⟨.declared key% "ask", ⟨0, []⟩, [aWord], .bool⟩

/-- Everything that the definitions below mention, and one declaration of each list that none
does. -/
def wide : Vocabulary where
  types := [⟨key% "shape", false⟩, ⟨key% "colour", true⟩, ⟨key% "letter", true⟩]
  functions := [⟨key% "vowel", ⟨0, []⟩, [letter], .bool, false, false⟩,
    ⟨key% "word.at", ⟨0, []⟩, [.tuple [letter, letter], .bool], letter, false, false⟩,
    ⟨key% "shape.of", ⟨0, []⟩, [colour], .primitive key% "shape", false, false⟩,
    ⟨riddle.read, ⟨0, [⟨0, .any⟩]⟩, [.bool, .bool], .bool, false, false⟩]
  operations := [ask, ⟨.declared key% "beep", ⟨0, []⟩, [], .bool⟩, choose]
  kinds := [word, { word with key := key% "phrase" }, riddle]

example : wide.check = .ok () := by decide +kernel

/-- A definition of one parameter that calls nothing. -/
def ofOne (parameter result : Ty) (interface : List OperationKey) (body : Body) : Def where
  vocabulary := wide
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [parameter], result, interface⟩
  body

/-- The declarations of a vocabulary by their keys: types, functions, operations, kinds. -/
def keys (vocabulary : Vocabulary) : List Key × List Key × List OperationKey × List Key :=
  (vocabulary.types.map (·.key), vocabulary.functions.map (·.key),
    vocabulary.operations.map (·.key), vocabulary.kinds.map (·.key))

/-- The vocabularies with one declaration less. -/
def oneLess (vocabulary : Vocabulary) : List Vocabulary :=
  (List.range vocabulary.types.length).map
      (fun place => { vocabulary with types := vocabulary.types.eraseIdx place }) ++
    (List.range vocabulary.functions.length).map
      (fun place => { vocabulary with functions := vocabulary.functions.eraseIdx place }) ++
    (List.range vocabulary.operations.length).map
      (fun place => { vocabulary with operations := vocabulary.operations.eraseIdx place }) ++
    (List.range vocabulary.kinds.length).map
      (fun place => { vocabulary with kinds := vocabulary.kinds.eraseIdx place })

/-- Whether a definition passes the check with its least vocabulary, and how many vocabularies
with one declaration less it passes the check with. -/
def passesWith (definition : Def) : Bool × Nat :=
  (passed definition.least.check, (oneLess definition.least.vocabulary).countP fun vocabulary =>
    passed ({ definition with vocabulary } : Def).check)

end

/-! ## What is kept -/

/-- A letter that is asked nothing: the type alone. -/
def same : Def := ofOne letter letter [] (.mk [] 0)

example : keys same.least.vocabulary = ([key% "letter"], [], [], []) := by kernel_rfl
example : passesWith same = (true, 0) := by kernel_rfl

/-- A function by its key, with the types of its declaration: the definition has a colour in no
type of its own signature. -/
def shaped : Def := ofOne letter .bool [] (.mk [
  .compute .bool (.function key% "vowel" noStatics [0])] 0)

example : keys shaped.least.vocabulary = ([key% "letter"], [key% "vowel"], [], []) := by kernel_rfl
example : passesWith shaped = (true, 0) := by kernel_rfl

/-- An operation in the code: its reply is a colour, which nothing but the declaration and the
binder writes. -/
def chosen : Def := ofOne letter .bool [choose.key] (.mk [
  .op colour choose.key noStatics [0], .compute .bool (.boolean true)] 0)

example : keys chosen.least.vocabulary =
    ([key% "colour", key% "letter"], [], [choose.key], []) := by kernel_rfl
example : passesWith chosen = (true, 0) := by kernel_rfl

/-- A kind that only a type mentions keeps the function that reads it and the types of both. -/
def unread : Def := ofOne aWord .bool [] (.mk [.compute .bool (.boolean true)] 0)

example : keys unread.least.vocabulary =
    ([key% "letter"], [key% "word.at"], [], [word.key]) := by kernel_rfl
example : passesWith unread = (true, 0) := by kernel_rfl

/-- A kind that another kind mentions is kept, with the function and the type that it mentions. -/
def asked : Def := ofOne (.handle riddle.key [] []) .bool [] (.mk [
  .compute .bool (.boolean true)] 0)

example : keys asked.least.vocabulary =
    ([key% "letter"], [key% "word.at", riddle.read], [], [word.key, riddle.key]) := by kernel_rfl
example : passesWith asked = (true, 0) := by kernel_rfl

/-- An operation of a kind mentions the kind. -/
def read : Def := ofOne aWord letter [.ofKind word.key .query] (.mk [
  .compute .bool (.boolean true),
  .op letter (.ofKind word.key .query) noStatics [1, 0]] 0)

example : keys read.least.vocabulary = keys unread.least.vocabulary := by kernel_rfl
example : passesWith read = (true, 0) := by kernel_rfl

/-- A declared operation that takes a handle mentions the kind, which only its declaration
writes. -/
def asksNothing : Def := ofOne .bool .bool [ask.key] (.mk [] 0)

example : keys asksNothing.least.vocabulary =
    ([key% "letter"], [key% "word.at"], [ask.key], [word.key]) := by kernel_rfl

/-- What only an interface lists is kept, and the check asks for it: the operation, and with it the
kind, the function and the type that are there for it. -/
example : passesWith asksNothing = (true, 0) := by kernel_rfl

/-- The same of a definition that performs nothing itself and may call what asks. -/
def callsNothing : Def := { same with slots := [⟨0, [aWord], .bool, [ask.key]⟩] }

example : keys callsNothing.least.vocabulary = keys asksNothing.least.vocabulary := by kernel_rfl
example : passesWith callsNothing = (true, 0) := by kernel_rfl

/-- Nothing is mentioned, and nothing is kept. -/
example : (ofOne .bool .bool [] (.mk [] 0)).least.vocabulary = .none := by kernel_rfl

/-- The rounds of the closure are as many as the declarations. With one round what is mentioned is
taken, and what that mentions is not. -/
example : (reachedIn 1 wide.declared [.kind riddle.key],
      reachedIn wide.declared.length wide.declared [.kind riddle.key]) =
    ([.kind riddle.key], [.kind riddle.key, .function riddle.read, .kind word.key,
      .type key% "letter", .function word.read]) := by
  kernel_rfl

/-! ## One body under two headers -/

/-- The same definition where the header declares no operation. -/
def quiet : Def := { read with vocabulary := { wide with operations := [] } }

/-- Two definitions that differ in what their headers declare have one least vocabulary. -/
example : quiet ≠ read ∧ quiet.least = read.least := by decide +kernel

/-- The same by the law, whose premises are computed here: the check passes both, and one
vocabulary holds both. -/
example : quiet.least = read.least :=
  Def.least_eq (whole := wide) (statement := false) (reading := false) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Each header with which the check passes the definition holds the least one. -/
example : quiet.vocabulary.holds read.least.vocabulary = true :=
  Def.least_held (statement := false) (reading := false) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Where a header declares less than the body mentions, the check refuses the definition, and the
least vocabulary is another. -/
def silent : Def := { asksNothing with vocabulary := { wide with operations := [] } }

example : silent.check = .error (.undeclared (.operation ask.key) "signature") ∧
    silent.least ≠ asksNothing.least := by decide +kernel

/-- Two headers that declare one key in two ways: the check passes both, no vocabulary holds both,
and the least vocabularies differ. -/
def plainLetters : Def := { same with vocabulary := ⟨[⟨key% "letter", false⟩], [], [], []⟩ }

example : passed same.check = true ∧ passed plainLetters.check = true ∧
    wide.holds plainLetters.vocabulary = false ∧ plainLetters.least ≠ same.least := by
  decide +kernel

/-- Without a declaration a vocabulary has the others. -/
example : wide.without (.kind riddle.key) = { wide with kinds := [word, wide.kinds[1]] } ∧
    wide.without (.operation ask.key) = { wide with operations := wide.operations.tail } := by
  decide +kernel

/-- What `passesWith` computes, by the laws: the definition passes with its least vocabulary, and
the kind that only a kind mentions cannot be left out. -/
example : asked.least.check = .ok () := Def.least_check (by decide +kernel)
example : ({ asked with vocabulary := asked.least.vocabulary.without (.kind word.key) } :
    Def).check ≠ .ok () :=
  Def.least_erased (statement := false) (by decide +kernel)
    (kept := (.kind word.key, word.mentions)) (by decide +kernel)

/-- **A least vocabulary has no smaller one**: with it each definition is its own least form, and
with the vocabulary that holds them all none is. -/
example : ([same, shaped, chosen, unread, asked, read, asksNothing].map fun definition =>
      (decide (definition.least.least = definition.least),
        decide (definition.least = definition))) = List.replicate 7 (true, false) := by
  decide +kernel

/-- The same by the law, which asks nothing of a definition: here of one that the check refuses. -/
example : silent.least.least = silent.least := Def.least_least _

/-- It is least at what is mentioned. At less, here at one kind and not at the other that mentions
it, the least vocabulary has a smaller one. -/
example : (wide.mentioned [.kind riddle.key]).mentioned [.kind word.key] =
      wide.mentioned [.kind word.key] ∧
    wide.mentioned [.kind word.key] ≠ wide.mentioned [.kind riddle.key] := by decide +kernel

/-- What is mentioned and not declared stays so: the check passes the vocabulary and refuses the
definition, with its least vocabulary too. -/
def undeclared : Def := { read with vocabulary := { wide with operations := [], kinds := [] } }

example : undeclared.vocabulary.check = .ok () ∧
    undeclared.check = .error (.undeclared (.kind word.key) "signature") ∧
    undeclared.least.check = .error (.undeclared (.kind word.key) "signature") := by
  decide +kernel

/-- **With which vocabularies the check passes a definition, by the law**: with one that declares
what the definition mentions, though it is not the least; and with none that leaves out something
mentioned, though it is a vocabulary. -/
def enough : Vocabulary := { wide with
  types := wide.types.tail, functions := wide.functions.take 2, operations := [], kinds := [word] }

example : ({ read with vocabulary := enough } : Def).check = .ok () ∧
    enough ≠ read.least.vocabulary :=
  ⟨(Def.check_iff (statement := false) (by decide +kernel) (by decide +kernel)).mpr
    ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

example : undeclared.check ≠ .ok () := fun passes =>
  absurd ((Def.check_iff (definition := read) (statement := false) (by decide +kernel)
    (by decide +kernel)).mp passes).2 (by decide +kernel)

/-- The check reads a whole vocabulary, also what nothing mentions: an operation on a word is no
operation where no kind of words is declared. With the least vocabulary the definition passes. -/
def spoiled : Def := { same with vocabulary := { wide with kinds := [] } }

example : spoiled.check = .error (.undeclared (.kind word.key) "operation") ∧
    spoiled.least.check = .ok () := by decide +kernel

/-! ## Packages and code in hand -/

/-- A package that answers the choice by what it holds as its state. -/
def choosing : Package where
  vocabulary := wide
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := colour
  uses := ⟨[], []⟩
  operations := [(choose.key,
    .mk [.compute (.tuple [colour, colour]) (.tuple [1, 1])] 0)]

/-- The choice of a letter under the package. -/
def under : Def where
  vocabulary := wide
  families := []
  interfaces := []
  slots := [chosen.signature]
  packages := [choosing.signature]
  signature := ⟨0, [colour, letter], .tuple [.bool, colour], ⟨[], []⟩⟩
  body := .mk [.run (.tuple [.bool, colour]) (.mk [.call .bool 0 [] [0]] 0) 0 [] [] 1] 0

/-- The whole in hand. -/
def whole : Resolved :=
  .mk under 0 [] [] [(.mk chosen 0 [] [] [] [], [])] [(.mk choosing 0 [] [] [] [], [])]

example : whole.checked wide = true ∧ whole.least.checked wide = true := by decide +kernel
example : whole.least.checked wide = true := Resolved.least_checked whole (by decide +kernel)

example : keys choosing.least.vocabulary =
    ([key% "colour", key% "letter"], [], [choose.key], []) := by kernel_rfl

/-- A package passes the check with its least vocabulary, and with no declaration of it left out. -/
example : choosing.least.check = .ok () ∧ ((oneLess choosing.least.vocabulary).any fun vocabulary =>
    passed ({ choosing with vocabulary } : Package).check) = false := by decide +kernel
example : choosing.least.check = .ok () := Package.least_check (by decide +kernel)

/-- The same by the law, of the operation that the package answers. -/
example : ({ choosing with
    vocabulary := choosing.least.vocabulary.without (.operation choose.key) } :
      Package).check ≠ .ok () :=
  Package.least_erased (statement := false) (by decide +kernel)
    (kept := (.operation choose.key, choose.mentions)) (by decide +kernel)

/-- With another vocabulary that declares what the package mentions the check passes it, so that
one holds the least; with one that does not declare the letter it is refused. -/
def colours : Vocabulary := { wide with functions := [], operations := [choose], kinds := [] }

example : ({ choosing with vocabulary := colours } : Package).check = .ok () :=
  (Package.check_iff (statement := false) (by decide +kernel) (by decide +kernel)).mpr
    ⟨by decide +kernel, by decide +kernel⟩

example : colours.holds choosing.least.vocabulary = true ∧
    colours ≠ choosing.least.vocabulary :=
  ⟨Package.least_held (statement := false) (reading := false) (by decide +kernel)
    (by decide +kernel) (by decide +kernel), by decide +kernel⟩

example : ({ choosing with vocabulary := { colours with operations := [] } } : Package).check =
    .error (.undeclared choose.key.mention "signature") := by decide +kernel
example : ({ choosing with vocabulary := { colours with operations := [] } } : Package).check ≠
    .ok () := fun passes =>
  absurd ((Package.check_iff (package := choosing) (statement := false) (by decide +kernel)
    (by decide +kernel)).mp passes).2 (by decide +kernel)
/-- That vocabulary does not hold the least one, which gives the same by another law. -/
example : ({ choosing with vocabulary := { colours with operations := [] } } : Package).check ≠
    .ok () := fun passes =>
  absurd (Package.least_held (package := choosing) (statement := false) (reading := false)
    (by decide +kernel) (by decide +kernel) passes) (by decide +kernel)

/-- The least vocabulary stands at every definition and package of the tree. -/
example : whole.least = .mk under.least 0 [] [] [(.mk chosen.least 0 [] [] [] [], [])]
    [(.mk choosing.least 0 [] [] [] [], [])] := rfl

/-- Code in hand and its least differ in the headers alone. -/
example : whole.least ≠ whole ∧ whole.least.bare = whole.bare :=
  ⟨by decide +kernel, whole.bare_mapVocabulary _ _⟩

/-- So the two have one least, by the law on code in hand that is checked in one vocabulary. -/
example : whole.least.least = whole.least :=
  Resolved.least_eq (whole := wide) (statement := false) (reading := false) _ _
    (whole.bare_mapVocabulary _ _) (by decide +kernel) (by decide +kernel)

end QuodTests.Datum.Least
