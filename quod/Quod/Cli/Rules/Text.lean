module

public import Quod.Cli.Rules.Outside
public import Quod.Frontend.File

/-!
# The functions and the protocols of a text

`readText` takes from what the front end makes of a text what the printed modules are made of: each
function and each relation as a `Function`, and each protocol with the code of its decision and the
checks that the text writes in place, each as a function with names for what it is given
(`Protocol`). It says of the rest why it has no typed code.
-/

namespace Quod.Cli.Rules

open Quod.Datum Quod.Frontend

public section

variable [algebra : Algebra]

/-- How nodes start: whether at a coin, at some sizes, and whether they may end with nothing said or
drawn. -/
structure Opening where
  atCoin : Bool := false
  silent : Bool := true
  deriving Inhabited

/-- A protocol that is called: its name, of each of its roles whether it verifies, and how it
starts. -/
structure Callee where
  name : String
  verifies : List Bool := []
  opening : Opening := {}
  deriving Inhabited

/-- A protocol of a text. -/
structure Protocol where
  name : String
  /-- Its description with everything that it calls. -/
  linked : ResolvedDescription
  naturals : List String
  /-- What the text writes in place for its checks, each with its slot. -/
  checks : List (Nat × Function)
  /-- What it calls, by slot. -/
  calls : List Callee
  opening : Opening
  /-- The code of its decision, as projection gives it. -/
  decision : Resolved
  /-- The letters of the types of the unit that stand in the function of its decision
  (`Text.lettered`). -/
  letters : List String := []
  /-- Those that stand in what its speaking roles owe (`Text.voiced`). -/
  voiced : List String := []
  /-- Whether these roles pass by the law of the unit, at a step of its own or at one of what it
  calls (`Text.voiced`). -/
  lawful : Bool := false

/-- What is printed of a text: its functions and its protocols, and why each other declaration is
not. -/
structure Text where
  functions : List Function := []
  protocols : List Protocol := []
  refused : List (String × String) := []

/-- The code in the slots of a description. -/
def fillers : ResolvedDescription → List (Resolved × List Size)
  | .mk _ _ _ _ slots _ _ => slots

/-- The protocols in the slots of a description. -/
def protocolsOf : ResolvedDescription → List (ResolvedDescription × List Size)
  | .mk _ _ _ _ _ _ protocols => protocols

/-- The roles that verify, of each role whether it is one of them. -/
def verifying (one : ResolvedDescription) : List Bool :=
  let signature := one.source.signature
  (List.range signature.roles.length).map signature.verifiers.contains

/-- How nodes start, from how the protocols start that they call. A loop may have no round. -/
def openingOf (callee : Nat → Opening) : List LayoutNode → Opening
  | [] => {}
  | .node step _ _ blocks :: rest =>
    let first : Opening := match step, blocks with
      | .coin _ _, _ => ⟨true, false⟩
      | .send _ _ _, _ | .sendTo _ _ _ _, _ | .sendOracle _ _ _ _, _ => ⟨false, false⟩
      | .invoke slot _ _ _ _ _ _ _, _ => callee slot
      | .loop _ _ _ _, [.mk nodes _] => { openingOf callee nodes with silent := true }
      | _, _ => {}
    let after := openingOf callee rest
    ⟨first.atCoin || (first.silent && after.atCoin), first.silent && after.silent⟩

/-- The names of the naturals of a check: those of the protocol, and of each loop around the check,
the innermost first, the round and how many rounds come after it. -/
def checkNaturals (naturals : List String) (check : Resolved) : List String :=
  (List.range (check.signature.naturals - naturals.length)).foldl (init := naturals)
    fun names place => names ++ [unused names (if place % 2 = 0 then "i" else "later")]

/-- The names of what the check in a slot is given, where the public view of a protocol first reads
it: the claim, what is said, coins, what a protocol that is called gives, and in a loop the carried
values. -/
def givenAt (slot : Nat) : List Local → List String → Option (List String)
  | [], _ => none
  | step :: rest, scope =>
    let named (positions : List Nat) := positions.map (scope.getD · "value")
    let one (name : String) := unused scope name :: scope
    match step with
    | .check found _ positions =>
      if found = slot then some (named positions) else givenAt slot rest scope
    | .shared (.call _ found _ positions) =>
      if found = slot then some (named positions) else givenAt slot rest (one "value")
    | .shared (.compute _ _) => givenAt slot rest (one "value")
    | .hear _ => givenAt slot rest (one "message")
    | .given _ | .draw _ => givenAt slot rest (one "coin")
    | .invoke _ _ _ _ _ _ _ _ results =>
      let heard := unused scope "said" :: scope
      let after := unused heard "output" :: heard
      givenAt slot rest (List.replicate results.length "result" ++ after)
    | .loop _ carried over (.mk inner _) =>
      let items := over.foldl (fun names _ => unused names "item" :: names) scope
      let held := carried.foldl (fun names _ => unused names "state" :: names) items
      let after := carried.foldl (fun names _ => unused names "last" :: names) scope
      givenAt slot inner held <|> givenAt slot rest (unused after "said" :: after)
    | .branch _ _ _ results _ =>
      givenAt slot rest (List.replicate results.length "result" ++ scope)
    | _ => givenAt slot rest (one "value")

namespace Text

/-- With a declaration that is not printed. -/
def refuse (text : Text) (name reason : String) : Text :=
  { text with refused := text.refused ++ [(name, reason)] }

/-- Why something whose name is a word of the printer or of Lean is not printed. -/
def wordTaken : String :=
  "its name is a word of the printed terms"

/-- Why something that calls these names is not printed. -/
def without (text : Text) (names : List Key) : Option String :=
  names.findSome? fun name =>
    (text.refused.find? (·.1 = shown name)).map fun _ => s!"it calls `{shown name}`"

def withDefinition (text : Text) (made : Definition) : Text :=
  let name := shown made.name
  match made.linked with
  | none => text.refuse name "it has no body"
  | some linked =>
    let named := if algebra.termNames.contains name then some wordTaken else none
    match named <|> codeOutside false linked <|> text.without made.calls with
    | some reason => text.refuse name reason
    | none =>
      -- Of the names of the printer a function has the letters and that of an interpretation.
      let names := renamed (algebra.letters ++ "I" :: algebra.termNames)
        ((made.naturals ++ made.parameters).map shown)
      let (naturals, parameters) := names.splitAt made.naturals.length
      let one : Function := { name, linked, naturals, parameters }
      { text with functions := text.functions ++ [one.marked text.functions] }

def withProtocol (vocabulary : Vocabulary) (text : Text) (made : ProtocolDefinition) : Text :=
  let name := shown made.name
  match made.linked with
  | none => text.refuse name "it has no body"
  | some linked =>
    match linked.program? vocabulary .decide, linked.source.view [] with
    | none, _ => text.refuse name "it has no decision"
    | _, .error _ => text.refuse name "it has no public view"
    | some decision, .ok view =>
      let named := made.slots.filterMap fun
        | .named name => some name
        | .made _ _ => none
      let inUse := "round" :: algebra.ownNames ++ algebra.termNames
      let naturals := renamed inUse (made.naturals.map shown)
      let written := (made.slots.zip (fillers linked)).zipIdx.filterMap fun
        | ((.named _, _), _) => none
        | ((.made _ _, filler, _), slot) => some (slot, filler)
      let checks := written.zipIdx.map fun ((slot, filler), number) =>
        let title := if written.length = 1 then s!"{name}.check" else s!"{name}.check{number + 1}"
        (slot, givenAt slot view.body.steps ["claim"],
          ({ name := title, linked := filler, naturals := checkNaturals naturals filler
             parameters := [] } : Function))
      let unseen :=
        if checks.all fun (_, given, _) => given.isSome then none else some "a check in a branch"
      let inside := checks.findSome? fun (_, _, check) =>
        (codeOutside false check.linked).map fun reason => s!"a check has {reason}"
      let checks := checks.map fun (slot, given, check) =>
        (slot, { check with parameters := given.getD [] }.marked text.functions)
      let calls := (made.calls.zip (protocolsOf linked)).map fun (called, child, _) =>
        let opening := (text.protocols.find? (·.name = shown called)).map (·.opening)
        ({ name := shown called, verifies := verifying child, opening := opening.getD {} } : Callee)
      let opening := match linked.source.layout with
        | .ok ⟨_, .mk nodes _⟩ => openingOf (fun slot => (calls.getD slot default).opening) nodes
        | .error _ => {}
      -- No constant has the name of a protocol alone, so a constant of the unit may have it.
      let own := if isOwn algebra.ownNames name || termWords.contains name then some wordTaken
        else none
      match own <|> codeOutside true decision <|> text.without named <|> text.without made.calls <|>
          unseen <|> inside with
      | some reason => text.refuse name reason
      | none =>
        { text with protocols := text.protocols ++ [{
            name, linked, naturals, checks, calls, opening, decision }] }

/-- The functions of the text and, behind them, the checks of its protocols. -/
def called (text : Text) : List Function :=
  text.functions ++ text.protocols.flatMap fun one => one.checks.map (·.2)

end Text

/-- What is printed of a text that the front end has read. -/
def readText (made : Frontend.Module) : Text :=
  let definitions := made.definitions ++ made.relations.map (·.definition)
  made.protocols.foldl (Text.withProtocol made.vocabulary)
    (definitions.foldl Text.withDefinition {})

end

end Quod.Cli.Rules
