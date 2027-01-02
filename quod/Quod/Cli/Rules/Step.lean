module

public import Quod.Cli.Rules.Decision

/-!
# The steps that everyone takes, where a protocol runs

The rule of a protocol walks over the steps of its description. A step that everyone takes computes
a value, calls a function or tells a check, and what it gives is a fact of its own (`R.step1_2` at
the third step in the loop that is the second one): of values with their types, by the functions
that are read. So the rule has at each step a term with one name in it.

In a round `i` of a loop over `n` the description has two naturals, `i` and what is left, and a type
that goes over the whole loop is of the length `i + left + 1` there. An author writes `n` for it. A
fact whose types have such a length takes what is left as a number of its own, `later`, and that
`n = i + later + 1`; its proof puts this in the place of `n` (`Said`).
-/

namespace Quod.Cli.Rules

open Quod.Datum Quod.Printer

public section

variable [algebra : Algebra]

/-- A value in scope: its name, its type and whether everyone holds it. -/
structure Held where
  name : String
  type : Ty
  known : Bool

/-- A step of a description: its place, that of the outermost loop first, the names of the naturals
there, what is in scope before it, and what it binds. -/
structure Taken where
  path : List Nat
  here : Here
  scope : List Held
  step : Step
  binds : List Bound

/-! ## Scopes -/

def isKnown : Holders → Bool
  | .everyone => true
  | .roles _ => false

/-- A scope with a value of a name that differs from those in it. -/
def hold (scope : List Held) (name : String) (type : Ty) (known : Bool) : List Held :=
  ⟨unused (scope.map (·.name)) name, type, known⟩ :: scope

/-- The names of what a step binds, the latest first. -/
def namesOf (step : Step) (count : Nat) : List String :=
  match step with
  | .shared _ => ["value"]
  | .own _ _ | .perform _ _ _ _ _ => ["own"]
  | .send _ _ _ => ["message"]
  | .coin _ _ => ["coin"]
  | .invoke _ _ _ _ _ _ _ _ => List.replicate (count - 2) "result" ++ ["output", "said"]
  | .loop _ _ _ _ => "said" :: List.replicate (count - 1) "last"
  | _ => List.replicate count "value"

def bound (scope : List Held) (step : Step) (binds : List Bound) : List Held :=
  (binds.zip (namesOf step binds.length)).reverse.foldl (init := scope) fun scope (one, name) =>
    hold scope name one.type (isKnown one.holders)

/-- The scope in a loop: the items of the sequences that it reads, and what it carries. -/
def inLoop (scope : List Held) (carried : List Carried) (over : List Nat) : List Held :=
  let around := scope.map fun one => { one with type := one.type.lift 2 0 }
  let items := over.foldl (init := around) fun inner position =>
    match scope[position]? with
    | some ⟨_, .sequence item _, known⟩ => hold inner "item" item known
    | _ => ⟨nothing.text, .bool, false⟩ :: inner
  carried.foldl (init := items) fun scope one =>
    hold scope "state" one.type.atCarried (isKnown one.holders)

mutual

/-- The steps of nodes, in their order, each with what is around it. -/
def takenBy (path : List Nat) (here : Here) :
    List Held → Nat → List LayoutNode → List Taken
  | _, _, [] => []
  | scope, place, .node step binds _ blocks :: rest =>
    let inside := match step, blocks with
      | .loop bounds carried over _, [.mk nodes _] =>
        takenBy (path ++ [place]) (here.inRound (here.size bounds) here.index)
          (inLoop scope carried over) 0 nodes
      | _, _ => []
    ⟨path ++ [place], here, scope, step, binds⟩ :: inside ++
      takenBy path here (bound scope step binds) (place + 1) rest

end

namespace Protocol

/-- The names of the naturals where the protocol runs. -/
def here (one : Protocol) : Here :=
  { elements := .meant, naturals := one.naturals.map word }

/-- What is in scope at the start: the claim, and before it what its speaking role holds. -/
def start (layout : Layout) : List Held :=
  layout.start.zipIdx.map fun (one, position) =>
    let name := if position + 1 = layout.start.length then "claim" else s!"witness{position}"
    ⟨name, one.type, isKnown one.holders⟩

/-- The steps of a protocol. -/
def taken (one : Protocol) : List Taken :=
  match one.linked.source.layout with
  | .error _ => []
  | .ok ⟨scope, .mk nodes _⟩ => takenBy [] one.here (start ⟨scope, .mk nodes []⟩) 0 nodes

end Protocol

/-! ## How a fact says the public naturals -/

/-- The positions that an expression reads, each once. -/
def positionsOf : Expression → List Nat
  | .function _ _ arguments => arguments.eraseDups
  | .tuple items | .sequence items => items.eraseDups
  | .project whole _ => [whole]
  | .inject _ payload => [payload]
  | .handleName handle => [handle]
  | .namedHandle _ _ name => [name]
  | _ => []

/-- An expression over the values at some positions alone. -/
def alone (positions : List Nat) (value : Expression) : Expression :=
  value.rename (m := Id) fun position => positions.idxOf position

/-- Whether one of some types or sizes is written with the count of a loop in the place of a round
and what is left after it. -/
def Here.gathers (here : Here) (types : List Ty) (sizes : List Size) : Bool :=
  types.any (fun type => (here.ground type).text != (here.plain.ground type).text) ||
    sizes.any fun size => (here.size size).text != (here.plain.size size).text

/-- How a fact says the public naturals. The statement is at the names `here` and has these
`binders`, for which it is applied to `given`. The proof is at the names `inside`: `proved` gives
its lines from the names of what the fact reads and from the proof in one line. -/
structure Said where
  here : Here
  binders : String
  given : List String
  inside : Here
  proved : List String → String → List String

/-- What is left of the innermost loop as a number of its own, where the statement has the count of
that loop. -/
def saidBy (naturals : List String) (here : Here) (gathers : Bool) : Said :=
  let rounds := ((here.indices.filter (·.rank = .word)).map (·.text)).reverse
  let names := naturals ++ rounds
  let plain : Said := ⟨here, binder names "Nat", names, here, fun _ proof => [s!"  {proof}"]⟩
  match gathers, here.indices with
  | true, round :: left :: others =>
    match left.whole with
    | none => plain
    | some (whole, _) =>
      let later := word "later"
      let count := (round.toPhrase.plus later).plus (number 1)
      { here := { here with indices := round :: { left with toPhrase := later } :: others }
        binders := binder (names ++ [later.text]) "Nat" ++
          binder ["count"] (whole.equals count).text
        given := names ++ ["_", s!"(count_of_below {atDepth "below" (here.depth - 1)})"]
        inside := { here with
          naturals := naturals.map fun name => if name = whole.text then count else word name
          indices := round :: (later : Index) :: others }
        proved := fun read proof =>
          [s!"  match {", ".intercalate ([whole.text, "count"] ++ read)} with",
            s!"  | {", ".intercalate (["_", "rfl"] ++ read)} => {proof}"] }
  | _, _ => plain

/-- How the fact of a step says the public naturals, from the types of the values in scope. -/
def saidAt (naturals : List String) (here : Here) (scope : List Ty) (step : Step) : Said :=
  let read (positions : List Nat) : List Ty := positions.map (scope.getD · .bool)
  let action : Action → Bool
    | .compute type value => here.gathers (type :: read (positionsOf value)) []
    | .call type _ static positions => here.gathers (type :: read positions) static
  saidBy naturals here (match step with
    | .shared one | .own _ one => action one
    | .tell _ static positions => here.gathers (read positions) static
    | _ => false)

/-! ## The facts -/

mutual

/-- A value as a function of the places of its type. -/
def Known.sized (value : Known) : Ty → Phrase
  | .sequence item _ =>
    let name := placeOf fun place => ((value.item place).sized item).text
    let inner := ((value.item (word name)).sized item).text
    function (orBlank inner name) inner
  | .tuple items => Rules.tuple (value.sizedParts 0 items)
  | _ => value.phrase
termination_by structural type => type

def Known.sizedParts (value : Known) (position : Nat) : List Ty → List String
  | [] => []
  | item :: rest =>
    ((value.part position).sized item).text :: value.sizedParts (position + 1) rest
termination_by structural items => items

end

mutual

/-- What is known of a value at the lengths of its type: a tuple is known by its parts, and a
sequence is a function of all naturals. -/
def Known.ofSized (value : Phrase) : Ty → Known
  | .tuple items => .tuple (Known.partsOfSized value 0 items)
  | type => .term (unsized value type)
termination_by structural type => type

def Known.partsOfSized (value : Phrase) (position : Nat) : List Ty → List Known
  | [] => []
  | item :: rest =>
    .ofSized (value.part position) item :: Known.partsOfSized value (position + 1) rest
termination_by structural items => items

end

/-- A name without the number behind it. -/
def baseName (name : String) : String :=
  String.ofList (name.toList.reverse.dropWhile (·.isDigit)).reverse

/-- Names of values with no more numbers than it takes to tell them apart. -/
def renumbered (names : List String) : List String :=
  let bases := names.map baseName
  bases.zipIdx.map fun (base, position) =>
    if bases.count base = 1 then base else s!"{base}{(bases.take position).count base + 1}"

namespace Taken

/-- The place in words: `1.2` for the third step in the loop that is the second one. -/
def spot (one : Taken) : String :=
  ".".intercalate (one.path.map toString)

/-- The name of the fact of a step. -/
def title (one : Taken) (protocol : String) : String :=
  s!"{protocol}.step{"_".intercalate (one.path.map toString)}"

/-- The values at some positions, with names. -/
def read (one : Taken) (positions : List Nat) : List (String × Ty) :=
  let found := positions.map fun position =>
    match one.scope[position]? with
    | some held => (held.name, held.type)
    | none => (nothing.text, .bool)
  (renumbered (found.map (·.1))).zip (found.map (·.2))

end Taken

/-- The function in a slot, by its name in the text. -/
def Protocol.function (one : Protocol) (text : Text) (slot : Nat) : Option Function :=
  (fillers one.linked)[slot]?.bind fun (filler, _) =>
    text.called.find? fun made => lineOf made.linked = lineOf filler

/-- The meanings of what a protocol calls, and its naturals. -/
def Protocol.bench (one : Protocol) : String :=
  s!"(benchOf I {one.name}.linked {listed one.naturals})"

/-- What stands before the statement of a fact: the naturals and the values that it reads. -/
def Said.typed (said : Said) (read : List (String × Ty)) : String :=
  said.binders ++ String.join (read.map fun (name, type) =>
    binder [name] (said.here.valueType type).text)

/-- That the values at some positions of the scope are these. -/
def readingPremise (here : Here) (positions : List Nat) (read : List (String × Ty)) : List String :=
  let held := "    {held : List (Val I.carrier)}"
  if positions.isEmpty then [held ++ " :"] else
    [held, s!"    (values : valuesAt held {positions} = some {
      listed (read.map fun (name, type) => here.encoded type name)}) :"]

/-- The proof of that premise, where a fact is used. -/
def readingProof (positions : List Nat) : String :=
  if positions.isEmpty then "rfl" else "values"

/-- How the code reads some values: a value at the lengths of its type, or a function at the places
of its type, for which `free` stands. -/
def waysOf (free : List Bool) : String :=
  free.foldr (init := ".nil") fun one rest => s!"({if one then ".loose rfl" else ".typed"} {rest})"

/-- The law for an expression that puts values together or takes one apart, and nothing for any
other. A fact reads a value once that the expression has twice. -/
def structureProof : Expression → Option String
  | .tuple [] => some "computed_tuple rfl"
  | .tuple items => some s!"computed_tuple {found items}"
  | .project _ _ => some "computed_part values rfl"
  | .sequence items => some s!"computed_list {found items}"
  | _ => none
where
  found (items : List Nat) : String :=
    let once := items.eraseDups
    if once = items then "values" else s!"(valuesAt_again values {items.map once.idxOf})"

/-- What such an expression gives, from values at the lengths of their types. A list has its type
said: from a function of places alone Lean does not find how many there are. -/
def structured (here : Here) (values : List Known) (type : Ty) (value : Expression) : Known :=
  let made := expression here values value
  match value with
  | .sequence (_ :: _ :: _) => .term (ofType (made.sized type).text (here.valueType type).text)
  | _ => made

namespace Said

/-- What an action means at the values that are held. -/
def actionMeans (said : Said) (protocol : Protocol) (action : Action) (type : Ty) (value : String) :
    List String :=
  [s!"    actionMeaning {protocol.bench} {listed (said.here.indices.map (·.text))} held {
      (Prints.written action).inLine true} =",
    s!"      pure ({said.here.encoded type value}) :="]

/-- That a check which is told passes just where a function gives true. -/
def checkMeans (said : Said) (protocol : Protocol) (slot : Nat) (static : List Size)
    (positions : List Nat) (value : Phrase) : List String :=
  [s!"    judgedBy I known (callMeaning {protocol.bench}.environment {protocol.bench}.naturals {
      listed (said.here.indices.map (·.text))} held {slot} {sizeList static} {
      positions} >>= checked) = pure () ↔",
    s!"      {value.text} = true :="]

/-- An expression as typed code, with the check that it is this one in the text. `read` are the
types of the values at the positions that it reads. -/
def codeMeans (said : Said) (protocol : Protocol) (read : List Ty) (type : Ty)
    (value : Expression) : String :=
  let positions := positionsOf value
  let moved := alone positions value
  let shapes := read.map shape
  let shapeList (all : List Phrase) : String := listed (all.map (·.text))
  let which := match moved with
    | .function called _ arguments =>
      s!"(one := ⟨{keyOf called}, {shapeList (arguments.map (shapes.getD · nothing))}, {
        (shape type).text}⟩) "
    | _ => ""
  let types := listed (read.map fun type => (typeWritten type).inLine false)
  s!"(expression := ({typedExpression which moved} : Expr primitives {shapeList shapes} {
      (shape type).argument})) (naturals := {listed (said.inside.naturals.map (·.text))}) " ++
    s!"(indices := {listed (said.here.indices.map (·.text))}) " ++
    s!"(show Expr.computes _ {Algebra.named "vocabulary"} {protocol.naturals.length} {
      said.here.indices.length} {positions} {types} {(typeWritten type).inLine true} {
      (Prints.written value).inLine true} = true by decide +kernel) rfl rfl"

/-- The sizes of a call, as a proof says them. -/
def sizes (said : Said) (static : List Size) : List Phrase :=
  static.map said.inside.size

/-- What the laws of a call ask of the function in its slot, with `more` before the sizes. -/
def slotRead (said : Said) (protocol : Protocol) (made : Function) (slot : Nat)
    (static : List Size) (more read : String) : String :=
  s!"Declared.holds {algebra.lawful}.agree (missing := past I) (show {
    made.said}.typed.fills {Algebra.named "vocabulary"} {protocol.name}.linked {
    slot} = true by decide +kernel){more} (sizes := {
    listed ((said.sizes static).map (·.text))}) (sizes_tidy rfl) rfl {read}"

/-- That a call has the value of the function in its slot. -/
def slotGives (said : Said) (protocol : Protocol) (made : Function) (slot : Nat)
    (static : List Size) (read : String) : String :=
  s!"Function.called_eq {said.slotRead protocol made slot static "" read}"

/-- That a told check passes just where the function in its slot is true. -/
def slotPasses (said : Said) (protocol : Protocol) (made : Function) (slot : Nat)
    (static : List Size) (read : String) : String :=
  s!"Function.passes_iff {said.slotRead protocol made slot static " known" read} rfl"

/-- That an expression has the value of its typed code. -/
def codeGives (said : Said) (protocol : Protocol) (types : List Ty) (type : Ty)
    (value : Expression) (read : String) : String :=
  s!"Expr.computed_eq Declared.holds {algebra.lawful}.agree (missing := past I) {
    said.codeMeans protocol types type value} {read}"

/-- The lines of a proof, from the names of what the fact reads. -/
def provedOf (said : Said) (positions : List Nat) (read : List String) (proof : String) :
    List String :=
  said.proved (read ++ if positions.isEmpty then [] else ["values"]) proof

end Said

namespace Taken

/-- The value that everyone computes, from the names of what the step reads. -/
def computedValue (one : Taken) (said : Said) (type : Ty) (value : Expression) : Phrase :=
  let positions := positionsOf value
  let read := one.read positions
  let moved := alone positions value
  if (structureProof value).isSome then
    (structured said.here (read.map fun (name, _) => .term (word name)) type moved).phrase
  else
    let made := expression said.here
      (read.map fun (name, type) => .term (unsized (word name) type)) moved
    ofType (atBounds type (made.sized type)).text (said.here.valueType type).text

/-- The function that a step calls, at the values that it reads. -/
def calledValue (said : Said) (made : Function) (static : List Size) (read : List (String × Ty)) :
    Phrase :=
  apply (made.atTypes .meant) (static.map said.here.size ++
    read.map fun (name, type) => unsized (word name) type)

/-- The fact of a step that everyone takes. -/
def fact (text : Text) (protocol : Protocol) (one : Taken) : List Declaration :=
  let said := saidAt protocol.naturals one.here (one.scope.map (·.type)) one.step
  let spot := s!"At place {one.spot} of `{protocol.name}`"
  let title := one.title protocol.name
  -- The values that the step reads, where they stand, and that the code reads each at its lengths.
  let given (positions : List Nat) (read : List (String × Ty)) : String :=
    s!"{(tuple (read.map (·.1))).text} {readingProof positions} {
      waysOf (read.map fun _ => false)}"
  match one.step with
  | .shared action@(.compute type value) =>
    let positions := positionsOf value
    let read := one.read positions
    let names := read.map (·.1)
    let result := one.computedValue said type value
    let (unread, proof) := match structureProof value with
      | some proof => (leavingOut (Assumption.ofMeaning result.text), proof)
      | none => ([], said.codeGives protocol (read.map (·.2)) type value (given positions read))
    [unread ++ [doc s!"{spot} everyone computes a value.", s!"theorem {title}{said.typed read}"] ++
      readingPremise said.here positions read ++
      said.actionMeans protocol action type result.argument ++
      said.provedOf positions names proof]
  | .shared action@(.call type slot static positions) =>
    match protocol.function text slot with
    | none => [[nothing.text]]
    | some made =>
      let read := one.read positions
      [[doc s!"{spot} everyone calls `{made.name}`.", s!"theorem {title}{said.typed read}"] ++
        readingPremise said.here positions read ++
        said.actionMeans protocol action type
          (sized (calledValue said made static read) type).argument ++
        said.provedOf positions (read.map (·.1))
          (said.slotGives protocol made slot static (given positions read))]
  | .tell slot static positions =>
    match protocol.function text slot with
    | none => [[nothing.text]]
    | some made =>
      let read := one.read positions
      [[doc s!"{spot} the check passes just where the function is true.",
          s!"theorem {title} (known : Known I){said.typed read}"] ++
        readingPremise said.here positions read ++
        said.checkMeans protocol slot static positions (calledValue said made static read) ++
        said.provedOf positions (read.map (·.1))
          (said.slotPasses protocol made slot static (given positions read))]
  | _ => []

end Taken

/-- The facts of the steps that everyone takes in the protocols of a text. -/
def Text.stepTheorems (text : Text) : List Declaration :=
  text.protocols.flatMap fun one => one.taken.flatMap (Taken.fact text one)

/-- The text without the protocols of which a theorem has no word, on what they decide or on a step
that everyone takes, and without those that call one. -/
def Text.worded (text : Text) : Text :=
  text.protocols.foldl (init := { text with protocols := [] }) fun before one =>
    let whole := { before with protocols := before.protocols ++ [one] }
    let called := one.calls.findSome? fun called =>
      (before.refused.find? (·.1 = called.name)).map fun _ => s!"it calls `{called.name}`"
    let said := one.decisionFacts whole ++ one.taken.flatMap (Taken.fact whole one)
    match called <|> lacking said.flatten with
    | some reason => before.refuse one.name reason
    | none => whole

end

end Quod.Cli.Rules
