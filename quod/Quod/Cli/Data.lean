module

public import Quod.Frontend.File
public import Quod.Printer.Source

/-!
# The data that a text gives, as a module of Lean

What proofs speak of is data in a module of Lean, and the text of a protocol is where the data comes
from. `Module.data` gives the declarations of that module (`Quod.Printer.Source`): of a text
`module sample` the vocabulary that it is read at (`sample.vocabulary`); of a definition `check` and
of a relation its code (`check.code`), of a protocol `Round` its description (`Round.description`),
and of each the same with everything that it calls (`check.linked`); and of a scheme `Rounds` its
stages, its relation, what it chooses of the deployment and its goals (`Rounds.stages`,
`Rounds.relation`, `Rounds.choices`, `Rounds.goals`). So each name of the text stands before a
second part, and any name of a text can: neither a word of Lean nor another name of the module is in
its way, nor is a name of one part that a module written by hand has in the same namespace.

A declaration of the text that has no body has no code, and one that calls it is not whole. Neither
has data (`Module.unfinished`).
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

/-- The data of a definition, which the text calls so. -/
def Definition.data (definition : Definition) (head : String) : List Declaration :=
  (definition.code.map fun code =>
      (⟨leanName definition.name "code", head, .definition code⟩ : Declaration)).toList ++
    (definition.linked.map fun code => (⟨leanName definition.name "linked",
      s!"`{shown definition.name}` with everything that it calls.", .code code⟩
        : Declaration)).toList

def ProtocolDefinition.data (protocol : ProtocolDefinition) : List Declaration :=
  let head := s!"The protocol `{shown protocol.name}{shownAll "<" ">" protocol.naturals}" ++
    s!"({", ".intercalate (protocol.ports.map (shown ·.name))})` " ++
    s!"of the {if protocol.roles.length = 1 then "role" else "roles"} " ++
    s!"{", ".intercalate (protocol.roles.map fun role => s!"`{shown role}`")}."
  ⟨leanName protocol.name "description", head, .description protocol.code⟩ ::
    (protocol.linked.map fun linked => (⟨leanName protocol.name "linked",
      s!"`{shown protocol.name}` with everything that it calls.", .protocol linked⟩
        : Declaration)).toList

def SchemeDefinition.data (scheme : SchemeDefinition) : List Declaration :=
  let name := leanName scheme.name
  let head := s!"the scheme `{shown scheme.name}{shownAll "<" ">" scheme.naturals}`"
  [⟨name "stages", s!"The stages of {head}, the last of `{shown scheme.protocol}`.",
      .stages scheme.stages⟩,
    ⟨name "relation", s!"The relation of {head}, `{shown scheme.related}`.",
      .code scheme.relation⟩,
    ⟨name "choices", s!"What is chosen of the deployment of {head}.",
      .choices scheme.deployment⟩,
    ⟨name "goals", s!"The goals of {head}.", .goals scheme.goals⟩]

/-- **The data that a text gives**, each value under its name. -/
def Module.data (made : Module) : List Declaration :=
  ⟨leanName made.name "vocabulary", "What the units in use declare.",
      .vocabulary made.vocabulary⟩ ::
    made.definitions.flatMap (fun definition => definition.data
      (s!"The definition `{shown definition.name}{shownAll "<" ">" definition.naturals}" ++
        s!"({", ".intercalate (definition.parameters.map shown)})`.")) ++
    made.protocols.flatMap ProtocolDefinition.data ++
    made.relations.flatMap (fun relation => relation.definition.data
      s!"The relation `{shown relation.definition.name}` of `{shown relation.protocol}`.") ++
    made.schemes.flatMap SchemeDefinition.data

/-- The names of the definitions, protocols and relations that are not whole: a body is left out, of
the declaration or of one that it calls. -/
def Module.unfinished (made : Module) : List Key :=
  (made.definitions.filter (·.linked.isNone)).map (·.name) ++
    (made.protocols.filter (·.linked.isNone)).map (·.name) ++
    (made.relations.filter (·.definition.linked.isNone)).map (·.definition.name)

/-- The module of the data that a text gives. The paragraphs say where the text is, and one more
names what has no data. -/
def Module.source (made : Module) (space : Lean.Name) (paragraphs : List String) : Source where
  imports := [`Quod.Datum.Deployment, `Quod.Datum.Scheme, `Quod.Description.Linked]
  title := s!"The data of the text `{shown made.name}`"
  paragraphs := paragraphs ++ if made.unfinished.isEmpty then [] else
    ["Not whole, since a body is left out: " ++
      ", ".intercalate (made.unfinished.map fun name => s!"`{shown name}`") ++ "."]
  space
  declarations := made.data

end

end Quod.Frontend
