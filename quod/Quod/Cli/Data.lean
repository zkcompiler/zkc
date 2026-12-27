module

public import Quod.Frontend.File
public import Quod.Printer.Source

/-!
# The data that a text gives, as a module of Lean

What proofs speak of is data in a module of Lean, and the text of a protocol is where the data comes
from. `Module.data` gives the declarations of that module (`Quod.Printer.Source`): of a kind
`entries` of oracle message what it is (`entries.kind`); of a text `module sample` the vocabulary
that it is read at (`sample.vocabulary`); of a definition `check` and of a relation its code
(`check.code`), of a protocol `Round` its description (`Round.description`), and of each the same
with everything that it calls (`check.linked`); and of a scheme `Rounds` its stages, its relation,
what it chooses of the deployment and its goals (`Rounds.stages`, `Rounds.relation`,
`Rounds.choices`, `Rounds.goals`), where the goals read numbers beside the static naturals these
numbers (`Rounds.numbers`), and the scheme that is made of them (`Rounds.scheme`). So each name of
the text stands before a second part, and any name of a text can: neither a word of Lean nor another
name of the module is in its way, nor is a name of one part that a module written by hand has in the
same namespace.

A declaration of the text that has no body has no code, and one that calls it is not whole. Neither
has data (`Module.unfinished`). Of the rest of the text the lines with `use` and the names of types
have none: what they give stands in the vocabulary and in the code.

Each function takes what it reads by its parts, so a new part does not compile until it is said here
whether it has data.
-/

namespace Quod.Frontend

open Quod.Datum Quod.Printer

@[expose] public section

/-- A name of a text as it is shown. -/
def shown (name : Key) : String :=
  name.name?.getD ""

/-- The name of a value that a name of a text has, by the part that says which value it is. -/
def leanName (name : Key) (part : String) : Lean.Name :=
  .str (.mkSimple (shown name)) part

/-- The names between two marks, and nothing where there is none. -/
def shownAll (opening closing : String) (names : List Key) : String :=
  if names.isEmpty then "" else opening ++ ", ".intercalate (names.map shown) ++ closing

/-- The data of a name of the text: a value, where the text gives one, and the same with everything
that it calls, where the text gives this. -/
def dataOf (name : Key) (part head : String) (value linked : Option Datum) : List Declaration :=
  (value.map fun value => (⟨leanName name part, head, value⟩ : Declaration)).toList ++
    (linked.map fun linked => (⟨leanName name "linked",
      s!"`{shown name}` with everything that it calls.", linked⟩ : Declaration)).toList

def Definition.data : Definition → List Declaration
  | ⟨name, _, naturals, parameters, _, code, _, linked⟩ =>
    dataOf name "code" (s!"The definition `{shown name}{shownAll "<" ">" naturals}" ++
      s!"({", ".intercalate (parameters.map shown)})`.")
      (code.map .definition) (linked.map .code)

def Relation.data : Relation → List Declaration
  | ⟨protocol, ⟨name, _, _, _, _, code, _, linked⟩⟩ =>
    dataOf name "code" s!"The relation `{shown name}` of `{shown protocol}`."
      (code.map .definition) (linked.map .code)

def ProtocolDefinition.data : ProtocolDefinition → List Declaration
  | ⟨name, _, naturals, roles, ports, _, code, _, _, linked⟩ =>
    dataOf name "description" (s!"The protocol `{shown name}{shownAll "<" ">" naturals}" ++
      s!"({", ".intercalate (ports.map (shown ·.name))})` " ++
      s!"of the {if roles.length = 1 then "role" else "roles"} " ++
      s!"{", ".intercalate (roles.map fun role => s!"`{shown role}`")}.")
      (some (.description code)) (linked.map .protocol)

def SchemeDefinition.data : SchemeDefinition → List Declaration
  | ⟨⟨stages, relation, choices, numbers, goals⟩, name, _, protocol, related, naturals⟩ =>
    let head := s!"the scheme `{shown name}{shownAll "<" ">" naturals}`"
    [⟨leanName name "stages", s!"The stages of {head}, the last of `{shown protocol}`.",
        .stages stages⟩,
      ⟨leanName name "relation", s!"The relation of {head}, `{shown related}`.", .code relation⟩,
      ⟨leanName name "choices", s!"What is chosen of the deployment of {head}.",
        .choices choices⟩] ++
      (if numbers.isEmpty then [] else [⟨leanName name "numbers",
        s!"The numbers that the goals of {head} read after its static naturals.",
        .numbers numbers⟩]) ++
      [⟨leanName name "goals", s!"The goals of {head}.", .goals goals⟩,
        ⟨leanName name "scheme", s!"The scheme `{shown name}{shownAll "<" ">" naturals}`.",
          .scheme ⟨stages, relation, choices, numbers, goals⟩⟩]

/-- The data of a kind of oracle message that a text declares. -/
def kindData (kind : KindDecl) : Declaration :=
  ⟨leanName kind.key "kind",
    s!"The kind of oracle message `{shown kind.key}`, which {written kind.read} reads.",
    .kind kind⟩

/-- **The data that a text gives**, each value under its name. -/
def Module.data : Module → List Declaration
  | ⟨name, _, kinds, vocabulary, _, definitions, protocols, relations, schemes⟩ =>
    kinds.map kindData ++ ⟨leanName name "vocabulary", "What the units in use declare" ++
        (if kinds.isEmpty then "." else ", and the kinds of the text."), .vocabulary vocabulary⟩ ::
      definitions.flatMap (·.data) ++ protocols.flatMap (·.data) ++ relations.flatMap (·.data) ++
      schemes.flatMap (·.data)

/-- The names of the definitions, protocols and relations that are not whole: a body is left out, of
the declaration or of one that it calls. -/
def Module.unfinished (made : Module) : List Key :=
  (made.definitions.filter (·.linked.isNone)).map (·.name) ++
    (made.protocols.filter (·.linked.isNone)).map (·.name) ++
    (made.relations.filter (·.definition.linked.isNone)).map (·.definition.name)

/-- The module of the data that a text gives. The paragraphs say where the text is, and one more
names what has no data. -/
def Module.source (made : Module) (space : Lean.Name) (paragraphs : List String) : Source where
  imports := [`Quod.Description.Scheme]
  title := s!"The data of the text `{shown made.name}`"
  paragraphs := paragraphs ++ if made.unfinished.isEmpty then [] else
    ["Not whole, since a body is left out: " ++
      ", ".intercalate (made.unfinished.map fun name => s!"`{shown name}`") ++ "."]
  space
  declarations := made.data

end

end Quod.Frontend
