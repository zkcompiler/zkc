module

public import Quod.Cli.Rules.Soundness
public import Quod.Cli.Rules.SpokenStep

/-!
# That the roles which speak pass

`P.Spoken` says that the roles of a protocol that speak pass, from a claim and from what they know:
their run is accepted, and a relation holds of what it gives. Its rule `P.spoken` has as premises
what an author owes at the nodes (`Due`): that each told check is true, at every coin before it and
at every value that a role sampled for itself; of a call that the roles of the protocol that is
called pass, with what is owed after it as the relation of what that gives; of a loop an invariant
that each round keeps; and at the end the relation itself.

`P.Passes` says the same over any types with the operations of the unit, and by the functions of the
text alone. So an author proves it with no word of an interpretation or of a run, and
`P.Passes.spoken` takes it to `P.Spoken`.
-/

namespace Quod.Cli.Rules

open Quod.Datum

public section

variable [algebra : Algebra]

/-! ## What is owed -/

/-- A value that a call or a loop gives to what stands in it or after it: its name and its type, in
the text and in words of Lean there. -/
structure Gained where
  name : String
  type : Ty
  said : String

/-- A call of a protocol in which roles speak. -/
structure SpokenCall where
  /-- The name of what is asked of it. -/
  name : String
  callee : String
  /-- That its roles pass, but for the relation of what it gives. -/
  passes : Phrase

/-- A loop in which roles speak. -/
structure SpokenLoop where
  /-- The invariant, and its type. -/
  kept : String
  type : String
  /-- The name of what is asked of a round. -/
  name : String
  index : String
  /-- The name for that a round is below the count. -/
  below : String
  count : Phrase
  /-- What the law of loops takes of each carried value and of each sequence that the loop reads. -/
  ways : List String
  readings : List String
  /-- The values before the first round, as arguments and as the items of a tuple. -/
  starts : List String
  initial : List String
  /-- The carried values in a round and after the last one. -/
  states : List Gained
  lasts : List Gained

/-- What roles that speak owe before some nodes, in the words of an author, with what the proof
that walks over the nodes says at each. -/
inductive Due where
  /-- The end: what is owed there, if anything, and the last line from a proof of it. -/
  | ended (owed : Option Phrase) (line : String → String)
  /-- A node that asks nothing and reads no value. -/
  | line (text : String) (rest : Due)
  /-- A step that asks nothing. -/
  | step (one : SpokenStep) (rest : Due)
  | check (owed : Phrase) (one : SpokenStep) (rest : Due)
  /-- A value that is drawn, a coin of a verifier or what a role samples for itself (`isOwn`): its
  name and its type, and the line from the name that the rest has for it. -/
  | drawn (isOwn : Bool) (one : Typed) (taking : String → String) (rest : Due)
  /-- A call that gives nothing, and the relation that is said of it, where one is. -/
  | quiet (one : SpokenCall) (relation : Option Phrase) (rest : Due)
  | call (one : SpokenCall) (output : Gained) (results : List Gained) (rest : Due)
  | loop (one : SpokenLoop) (body rest : Due)

/-- For all values that are drawn. Each has its type there: Lean does not find it where a value is
read by a check alone, or by an operation between two types. One that is not read is a blank. -/
def forDrawn (drawn : List Typed) (says : Phrase) : Phrase :=
  match drawn with
  | [] => says
  | (_, type) :: _ =>
    let name (one : Typed) : String := orBlank says.text one.1
    let binders := if drawn.all (·.2 = type) then s!"{" ".intercalate (drawn.map name)} : {type}"
      else " ".intercalate (drawn.map fun one => s!"({name one} : {one.2})")
    ⟨s!"∀ {binders}, {says.text}", .free⟩

/-- That two propositions hold. -/
def Phrase.and (one other : Phrase) : Phrase :=
  ⟨s!"{one.at .relation} ∧ {other.text}", .joined⟩

/-- A proof that two propositions hold. -/
def pair (one other : Phrase) : Phrase :=
  word s!"⟨{one.text}, {other.text}⟩"

namespace SpokenCall

/-- That the roles of a protocol pass that gives nothing, and what is owed after it. -/
def owed (one : SpokenCall) (relation rest : Option Phrase) : Phrase :=
  match relation, rest with
  | none, none => one.passes
  | none, some rest => one.passes.and rest
  | some relation, none => one.passes.atLast relation
  | some relation, some rest =>
    (⟨s!"{one.passes.text} {relation.argument}", .application⟩ : Phrase).and rest

/-- That its roles pass, from a proof that its steps do. -/
def passed (one : SpokenCall) (proof : Phrase) : Phrase :=
  (word s!"{one.callee}.Passes.spoken answers").atNames [proof.argument]

end SpokenCall

namespace SpokenLoop

/-- The invariant at a round and at values. -/
def keptAt (one : SpokenLoop) (round : String) (values : List String) : String :=
  " ".intercalate (one.kept :: round :: values)

/-- That a round keeps the invariant, from what is owed in it. -/
def owedInRound (one : SpokenLoop) (body : Phrase) : String :=
  let states := one.states.map (·.name)
  s!"∀ {one.index}, {one.index} < {one.count.text} → {forAll states}{
    one.keptAt one.index states} → {body.text}"

/-- What is owed after the last round, from the invariant there. -/
def owedAfter (one : SpokenLoop) (rest : Phrase) : String :=
  let lasts := one.lasts.map (·.name)
  s!"{forAll lasts}{one.keptAt one.count.argument lasts} → {rest.text}"

def owed (one : SpokenLoop) (body rest : Option Phrase) : Phrase :=
  let after := (rest.map fun rest => s!" ∧ {one.owedAfter rest}").getD ""
  ⟨s!"∃ {one.kept} : {one.type}, {one.keptAt "0" one.starts} ∧ ({
    one.owedInRound (body.getD (word "True"))}){after}", .free⟩

/-- Whether the relation `holds` at the values after the last round is what is owed there. Then the
invariant is that relation. -/
def isLeft (one : SpokenLoop) (rest : Option Phrase) : Bool :=
  rest.map (·.text) = some (" ".intercalate ("holds" :: one.lasts.map (·.name)))

/-- A proof of what is owed after the last round, or of a round, at the names there. -/
def endedAt (one : SpokenLoop) (known : String) : Phrase :=
  (word "ended").atNames (one.lasts.map (·.name) ++ [known])

/-- That what is left at the end is so, from the invariant after the last round. -/
def leftFrom (one : SpokenLoop) (invariant : String) : String :=
  let lasts := one.lasts.map (·.name)
  s!"({invariant}).mono fun {lasts.headD "_"} ⟨{", ".intercalate (lasts.tail ++ ["_"])}⟩ => {
    ((word "ended").atNames lasts).text}"

/-- The names in a round. -/
def roundNames (one : SpokenLoop) (known : String) : List String :=
  [one.index, one.below] ++ one.states.map (·.name) ++ [known]

/-- The line that takes a proof of what a loop owes apart. -/
def opened (one : SpokenLoop) (kept : String) (rest : Option Phrase) (proof : Phrase) : String :=
  s!"have ⟨{kept}, starts, {one.name}{if rest.isSome then ", ended" else ""}⟩ := {proof.argument}"

end SpokenLoop

namespace Due

/-- What is owed, where something is. -/
def owed : Due → Option Phrase
  | .ended owed _ => owed
  | .line _ rest | .step _ rest => rest.owed
  | .check owed _ rest => some ((rest.owed.map owed.and).getD owed)
  | .drawn _ one _ rest => rest.owed.map (forDrawn [one])
  | .quiet one relation rest => some (one.owed relation rest.owed)
  | .call one output results rest =>
    let relation := under (output.name :: results.map (·.name)) (rest.owed.getD (word "True"))
    some (one.passes.atLast relation)
  | .loop one body rest => some (one.owed body.owed rest.owed)

/-- The steps whose facts are not among those of the steps that everyone takes. -/
def steps : Due → List SpokenStep
  | .ended _ _ => []
  | .line _ rest | .drawn _ _ _ rest | .quiet _ _ rest | .call _ _ _ rest => rest.steps
  | .step one rest | .check _ one rest => if one.isShared then rest.steps else one :: rest.steps
  | .loop _ body rest => body.steps ++ rest.steps

/-- Whether a protocol is called on the way. -/
def calls : Due → Bool
  | .ended _ _ => false
  | .line _ rest | .step _ rest | .check _ _ rest | .drawn _ _ _ rest => rest.calls
  | .quiet _ _ _ | .call _ _ _ _ => true
  | .loop _ body rest => body.calls || rest.calls

/-- Whether something is owed at a coin, or at what a role samples for itself (`own`), outside a
loop and before a call. -/
def draws (own : Bool) : Due → Bool
  | .ended _ _ | .call _ _ _ _ | .loop _ _ _ => false
  | .line _ rest | .step _ rest | .check _ _ rest | .quiet _ _ rest => rest.draws own
  | .drawn isOwn _ _ rest => (isOwn = own && rest.owed.isSome) || rest.draws own

end Due

/-! ## The walk over the nodes -/

/-- What proves what is owed: the premises of the rule by their names, at what is drawn before them,
or one term. -/
inductive Hand where
  | premises (names drawn : List String)
  | term (one : Phrase)

namespace Hand

/-- The proof of all that is owed. -/
def whole : Hand → Phrase
  | .premises names drawn => (word (names.headD nothing.text)).atNames drawn
  | .term one => one

/-- The proof of what is owed first, and what proves the rest, if there is one. -/
def next (hand : Hand) (rest : Option Phrase) : Phrase × Hand :=
  match hand with
  | .premises names drawn => (hand.whole, .premises names.tail drawn)
  | .term one => (if rest.isSome then one.first else one, .term one.second)

/-- The same after a value is drawn. -/
def draw (hand : Hand) (one : String) : Hand :=
  match hand with
  | .premises names drawn => .premises names (drawn ++ [one])
  | .term proof => .term (proof.atNames [one])

end Hand

/-- A name for what is known after a call or in a loop, by how many of them stand before. -/
def knownAt (depth : Nat) : String :=
  if depth = 0 then "known" else s!"known{depth + 1}"

/-- The names of values in a pattern, a blank for one that some lines have no use of. -/
def patternIn (lines : List String) (one : Gained) : String :=
  let reading := lines.filter (uses · one.name)
  if reading.isEmpty then "_" else binderOf one.name one.said one.type (" ".intercalate reading)

/-- The pattern of a tuple of the library. -/
def tuplePattern (items : List String) : String :=
  if items.all (· = "_") then "_" else s!"⟨{", ".intercalate (items ++ ["_"])}⟩"

/-- **The proof that the roles pass**: a line for each node. -/
def Due.walk (depth : Nat) (hand : Hand) : Due → List String
  | .ended owed last => [last (if owed.isSome then hand.whole.argument else "trivial")]
  | .line text rest => text :: rest.walk depth hand
  | .step one rest =>
    s!"{if one.isOwn then ".own rfl rfl" else ".shared rfl"} ({one.term}) <|" ::
      rest.walk depth hand
  | .check _ one rest =>
    let (proof, hand) := hand.next rest.owed
    s!".tell rfl (({one.term}).mpr {proof.argument}) <|" :: rest.walk depth hand
  | .drawn _ one taking rest =>
    let after := rest.walk depth (hand.draw one.1)
    taking (if after.any (uses · one.1) then one.1 else "_") :: after
  | .quiet _ _ rest =>
    let (proof, hand) := hand.next rest.owed
    s!"{called} {proof.argument} fun _ _ _ _ =>" :: rest.walk depth hand
  | .call _ output results rest =>
    let known := knownAt depth
    let after := rest.walk (depth + 1) (.term (word known))
    s!"{called} {hand.whole.argument} fun _ {patternIn after output} {
      tuplePattern (results.map (patternIn after))} {
      if after.any (uses · known) then known else "_"} =>" :: after
  | .loop one body rest =>
    let known := knownAt depth
    let inside := closed (body.walk (depth + 1)
      (.term ((word one.name).atNames (one.roundNames known))))
    let parts := (List.range one.states.length).map fun place => ((word "current").part place).text
    let pattern (values : List Gained) (lines : List String) : String :=
      tuplePattern (values.map (patternIn lines))
    -- The premises of the rule have names, and one term is taken apart.
    let (opened, left) := match hand with
      | .premises _ [] =>
        ([], if one.isLeft rest.owed then word known else one.endedAt known)
      | _ => ([one.opened one.kept rest.owed hand.whole], one.endedAt known)
    let after := rest.walk (depth + 1) (.term left)
    opened ++
      [s!".rounds (count := {one.count.text}) rfl rfl rfl rfl rfl {listed one.ways} {
          listed one.readings} rfl",
        s!"  (fun {one.index} {if parts.isEmpty then "_" else "current"} => {
          one.keptAt one.index parts}) {(tuple one.initial).text} rfl starts",
        s!"  (fun {one.index} {if inside.any (uses · one.below) then one.below else "_"} {
          pattern one.states inside} {known} =>"] ++
      inside.map ("    " ++ ·) ++
      [s!"  fun _ {pattern one.lasts after} {if rest.owed.isSome then known else "_"} =>"] ++ after
where
  called : String :=
    ".called long rfl rfl (sizes_tidy rfl) rfl rfl rfl rfl rfl"
  closed (lines : List String) : List String :=
    lines.dropLast ++ [lines.getLastD "" ++ ")"]

/-! ## The premises -/

/-- **That the roles pass where the steps do**, of what is owed: the same with the protocols that
are called, whose steps pass, from a proof that the steps pass. -/
def Due.passed (proof : Phrase) : Due → Phrase
  | .ended _ _ => proof
  | .line _ rest | .step _ rest => rest.passed proof
  | .check _ _ rest =>
    if rest.calls then pair proof.first (rest.passed proof.second) else proof
  | .drawn _ (name, _) _ rest =>
    if rest.calls then under [name] (rest.passed (proof.atNames [name])) else proof
  | .quiet one _ rest =>
    if rest.owed.isNone then one.passed proof
    else pair (one.passed proof.first) (rest.passed proof.second)
  | .call one output results rest =>
    if rest.calls then
      let inner := (rest.passed (word "known")).text
      let results := results.map fun one => orBlank inner one.name
      ⟨s!"({(one.passed proof).text}).mono fun {orBlank inner output.name} {
        tuplePattern results} known => {inner}", .free⟩
    else one.passed proof
  | .loop one body rest =>
    let round := body.passed ((word one.name).atNames (one.roundNames "known"))
    let after := if rest.owed.isNone then "" else
      let names := one.lasts.map (·.name) ++ ["known"]
      s!", {(under names (rest.passed (one.endedAt "known"))).text}"
    ⟨s!"{one.opened "kept" rest.owed proof}; ⟨kept, starts, {
      (under (one.roundNames "known") round).text}{after}⟩", .free⟩

/-- A premise of a rule: its name, what it says, and the proof of it where the steps pass. -/
structure Premise where
  name : String
  says : String
  proof : Phrase

/-- The premises of a rule. -/
structure Premises where
  all : List Premise := []
  /-- The first loop, where nothing is drawn before it. Its invariant is a variable of the rule. -/
  loop : Option SpokenLoop := none
  /-- Whether the invariant after its last round is what is left at the end. -/
  isLeft : Bool := false
  /-- What takes the proof that the steps pass apart, before the premises. -/
  opening : String := ""

/-- What is owed at some values that are drawn, as a premise. -/
def premiseAt (drawn : List Typed) (name : String) (says proof : Phrase) : Premise :=
  { name, says := (forDrawn drawn says).text, proof := under (drawn.map (·.1)) proof }

/-- The premises of the rule, with the names of what is drawn before them, from a proof that the
steps pass. -/
def Due.premises (proof : Phrase) (drawn : List Typed) : Due → Premises
  | .ended owed _ => { all := (owed.map (premiseAt drawn "ended" · proof)).toList }
  | .line _ rest | .step _ rest => rest.premises proof drawn
  | .drawn _ one _ rest => rest.premises (proof.atNames [one.1]) (drawn ++ [one])
  | .check owed _ rest =>
    let (own, later) := if rest.owed.isNone then (proof, proof) else (proof.first, proof.second)
    let others := rest.premises later drawn
    { others with all := premiseAt drawn "passes" owed own :: others.all }
  | .quiet one relation rest =>
    let (own, later) := if rest.owed.isNone then (proof, proof) else (proof.first, proof.second)
    let others := rest.premises later drawn
    { others with
      all := premiseAt drawn one.name (one.owed relation none) (one.passed own) :: others.all }
  | .call one output results rest =>
    let due : Due := .call one output results rest
    { all := [premiseAt drawn one.name (due.owed.getD nothing) (due.passed proof)] }
  | .loop one body rest =>
    let due : Due := .loop one body rest
    if !drawn.isEmpty then
      { all := [premiseAt drawn "rounds" (due.owed.getD nothing) (due.passed proof)] }
    else
      let names := one.lasts.map (·.name) ++ ["known"]
      let round (body' : Phrase) : Premise :=
        { name := one.name, says := one.owedInRound body'
          proof := under (one.roundNames "known")
            (body.passed ((word one.name).atNames (one.roundNames "known"))) }
      let ended (rest' : Phrase) : Premise :=
        { name := "ended", says := one.owedAfter rest'
          proof := under names (rest.passed (one.endedAt "known")) }
      { all := [⟨"starts", one.keptAt "0" one.starts, word "starts"⟩] ++
          (body.owed.map round).toList ++
          if one.isLeft rest.owed then [] else (rest.owed.map ended).toList
        loop := some one, isLeft := one.isLeft rest.owed
        opening := s!"{one.opened "_" rest.owed proof};⏎" }

/-- **That the steps pass with a relation that says less**, by `weaker` at `count` values, from a
proof that they pass. -/
def Due.weakened (count : Nat) (proof : Phrase) : Due → Phrase
  | .ended _ _ => (word "weaker").atNames (List.replicate count "_" ++ [proof.argument])
  | .line _ rest | .step _ rest => rest.weakened count proof
  | .check _ _ rest | .quiet _ _ rest => pair proof.first (rest.weakened count proof.second)
  | .drawn _ (name, _) _ rest =>
    ⟨s!"fun {name} => {(rest.weakened count (proof.atNames [name])).text}", .free⟩
  | .call one _ results rest =>
    let blanks := String.join (results.map fun _ => "_ ")
    ⟨s!"{one.callee}.Passes.mono {proof.argument} fun _ {blanks}known => {
      (rest.weakened count (word "known")).text}", .free⟩
  | .loop one _ rest =>
    ⟨s!"{one.opened "kept" rest.owed proof}; ⟨kept, starts, {one.name}, fun {
      " ".intercalate (one.lasts.map (·.name))} known => {
      (rest.weakened count (one.endedAt "known")).text}⟩", .free⟩

/-! ## The roles that speak -/

namespace Protocol

/-- The roles of the protocol that speak. -/
def speakers (one : Protocol) : List Nat :=
  let source := one.linked.source.signature
  (List.range source.roles.length).filter (!source.verifiers.contains ·)

/-- A type of each of them. -/
def ofSpeakers (one : Protocol) (type : Role → Ty) : List Ty :=
  one.speakers.map fun role => (one.linked.source.signature.roles[role]?.map type).getD .bool

/-- Whether something is left at the end, of which a relation is said. -/
def leaves (one : Protocol) : Bool :=
  !(isEmpty one.linked.source.signature.output && (one.ofSpeakers (·.result)).all isEmpty)

/-- What its speaking roles owe by the functions of the text, with those types of the unit alone
that Lean does not find from the claim and from what the roles know. -/
def passesAt (one : Protocol) (elements : Elements) : String :=
  let given := one.linked.source.signature.claim :: one.ofSpeakers (·.witness)
  s!"{one.name}.Passes{elements.named (one.voiced.filter (Algebra.hidden given).contains)}"

end Protocol

/-! ## The nodes -/

/-- The roles of a protocol that speak, with names for what they know at the start and for what they
have at the end. What is owed is said of their runs, or by the functions of the text alone, over any
types with the operations of the unit (`byLetters`). -/
structure Speaking where
  text : Text
  protocol : Protocol
  byLetters : Bool
  speakers : List Nat
  witnesses : List (String × Ty)
  results : List (String × Ty)

/-- The roles of a protocol that is called that speak. -/
def Callee.speakers (one : Callee) : List Nat :=
  (List.range one.verifies.length).filter fun role => !one.verifies.getD role true

/-- A value as an author has it: at its lengths where everyone holds it. -/
def Voiced.given (one : Voiced) (isKnown : Bool) : Phrase :=
  if isKnown then one.sized else one.unsized.phrase

/-- The type of a value as an author has it. -/
def Here.givenType (here : Here) (isKnown : Bool) (type : Ty) : Phrase :=
  if isKnown then here.valueType type else functionType here.elements type

/-- A value as an item of a tuple, with its type said where Lean does not find it. -/
def Voiced.item (one : Voiced) (isKnown : Bool) (here : Here) (type : Ty) : String :=
  match one.name with
  | some name => name
  | none =>
    if isEmpty type then "()"
    else (ascribed (one.given isKnown) (here.givenType isKnown type).text).text

/-- That nothing is said of an output and of results. -/
def nothingSaid (results : Nat) : Phrase :=
  under (List.replicate (results + 1) "_") (word "True")

/-- A value of which roles that speak see nothing, or that they do not read. -/
def unseen (title : String) : Voiced :=
  { type := .bool, known := .none, free := true, title }

/-- A loop, with what stands in its body and after it. -/
structure SpokenBody where
  loop : SpokenLoop
  here : Here
  scope : List Voiced
  finish : List Voiced → Due
  after : List Voiced

namespace Speaking

/-- The names where the protocol runs. -/
def here (one : Speaking) : Here :=
  if one.byLetters then { one.protocol.here with elements := .letters } else one.protocol.here

/-- What says that the roles of a protocol that is called pass. -/
def passes (one : Speaking) (callee : String) : String :=
  if one.byLetters then
    match one.text.protocols.find? (·.name = callee) with
    | some found => found.passesAt .letters
    | none => nothing.text
  else s!"{callee}.Spoken answers"

/-- A loop: `scope` is what stands before it, `taken` are the names in use, and `lasts` the types of
what it gives. -/
def enter (here : Here) (scope : List Voiced) (taken : List String) (name : String) (size : Size)
    (carried : List Carried) (over results : List Nat) (lasts : List Ty) : SpokenBody :=
  let count := here.size size
  let index := here.index
  let inner := here.inRound count index
  let kept := unused taken "kept"
  let known := carried.map fun one => isKnown one.holders
  let named (here : Here) (title : String) (types : List Ty) : List Gained :=
    ((unusedNames taken title carried.length).zip (known.zip types)).map
      fun (name, isKnown, type) => ⟨name, type, (here.givenType isKnown type).text⟩
  let states := named inner "state" (carried.map (·.type.atCarried))
  let last := named here "last" lasts
  let values (title : String) (named : List Gained) : List Voiced :=
    ((known.zip named).map fun (isKnown, { name, type, .. }) =>
      { type, known := .term (word name), free := !isKnown, title, name := some name }).reverse
  -- A type at each round.
  let byRound (here : Here) (type : Ty) : String :=
    (function (orBlank (here.ground type).text index.text) (here.ground type).text).text
  let kinds := (known.zip carried).map fun (isKnown, one) =>
    ((here.between count index).givenType isKnown one.type).at .joined
  let read := over.map fun position =>
    let value := scope.getD position default
    (value.unsized, match value.type with
      | .sequence item _ => item
      | _ => .bool)
  let items : List Voiced := read.map fun (sequence, type) =>
    { type, known := sequence.item index, free := true, title := "item" }
  let start := (known.zip carried).map fun (isKnown, one) =>
    (isKnown, one.type, scope.getD one.initial default)
  let item (done : Phrase) : Bool × Ty × Voiced → String := fun (isKnown, type, value) =>
    value.item isKnown (here.between count done) type
  let next := index.plus (number 1)
  let loop : SpokenLoop := {
    kept, name, index := index.text, below := atDepth "below" here.depth, count, states
    lasts := last
    type := s!"({index.text} : Nat) → {" → ".intercalate (kinds ++ ["Prop"])}"
    ways := (known.zip carried).map fun (isKnown, one) =>
      if isKnown then s!".typed {byRound (here.between count index) one.type}"
      else s!".loose {(shape one.type).argument}"
    readings := read.map fun (sequence, type) =>
      s!"⟨{(shape type).text}, {byRound inner type}, {sequence.phrase.text}⟩"
    starts := start.map fun (isKnown, _, value) => (value.given isKnown).argument
    initial := start.map (item (number 0)) }
  { loop, here := inner
    scope := values "state" states ++ items.reverse ++
      scope.map fun one => { one with type := one.type.lift 2 0 }
    finish := fun scope =>
      let given := ((known.zip carried).zip results).map fun ((isKnown, one), position) =>
        (isKnown, one.type, scope.getD position default)
      let shown := given.map fun (isKnown, _, value) => (value.given isKnown).argument
      .ended (some ⟨loop.keptAt next.argument shown, .application⟩) fun proof =>
        s!".done ⟨{(tuple (given.map (item next))).text}, rfl, {proof}⟩"
    after := unseen "said" :: values "last" last ++ scope }

/-- What is owed before some nodes. `taken` are the names in use, and `finish` says what is owed
after the nodes, from what is in scope there. -/
def due (one : Speaking) (path : List Nat) (here : Here) (taken : List String)
    (finish : List Voiced → Due) (place : Nat) (scope : List Voiced) : List LayoutNode → Due
  | [] => finish scope
  | .node step binds _ blocks :: rest =>
    let next (scope : List Voiced) (taken : List String) : Due :=
      one.due path here taken finish (place + 1) scope rest
    let taking : SpokenStep :=
      { text := one.text, protocol := one.protocol, path := path ++ [place], here, scope, step }
    let refused : Due := .ended (some nothing) fun _ => nothing.text
    let supported := s!"({one.protocol.name}.exported (v := v)).supported"
    let drawing (isOwn : Bool) (law title : String) (type : Ty) : Due :=
      let name := unused taken title
      let value : Voiced :=
        { type, known := .term (word name), free := false, title, name := some name }
      let values := (here.valueType type).text
      .drawn isOwn (name, values) (fun name =>
          s!"{law} {supported} rfl rfl rfl rfl rfl fun {(ofType name values).text} =>")
        (next (value :: scope) (name :: taken))
    match step with
    | .shared _ => .step taking (next (taking.gives :: scope) taken)
    | .own role _ =>
      if one.speakers.contains role then .step taking (next (taking.gives :: scope) taken)
      else .line ".other rfl rfl fun _ =>" (next (unseen "other" :: scope) taken)
    | .send sender _ value =>
      if one.speakers.contains sender then
        let said := { scope.getD value default with title := "message", name := none }
        .line s!".said {supported} rfl rfl rfl rfl rfl rfl <|" (next (said :: scope) taken)
      else refused
    | .coin verifier type =>
      if one.speakers.contains verifier then refused else drawing false ".given" "coin" type
    | .perform role type key _ _ =>
      -- What a role samples for itself is as a coin of it alone. No other operation has a law.
      if key = Core.sample.key && one.speakers.contains role then drawing true ".sample" "own" type
      else refused
    | .tell slot static _ => .check (taking.called slot static).holds taking (next scope taken)
    | .invoke slot sizes players claim witnesses output results _ =>
      let callee := one.protocol.callee slot
      let mine := (List.range players.length).filter fun role =>
        one.speakers.contains (players.getD role 0)
      let known := mine.map fun role => scope.getD (witnesses.getD role 0) default
      let types := mine.map (results.getD · .bool)
      let name := unused taken (one.protocol.premiseName slot)
      let outputName := unused taken "output"
      let resultNames := unusedNames (outputName :: taken) "result" mine.length
      let call : SpokenCall := {
        name, callee := callee.name
        passes := apply (one.passes callee.name) (sizes.map here.size ++
          (scope.getD claim default).sized :: known.map (·.unsized.phrase)) }
      let gives (title : String) (free : Bool) (name : String) (type : Ty) : Voiced :=
        { type, known := .term (word name), free, title, name := some name }
      let given (role : Nat) : Voiced :=
        match mine.idxOf? role with
        | some place => gives "result" true (resultNames.getD place nothing.text)
            (types.getD place .bool)
        | none => unseen "result"
      let after (results : List Voiced) (output : Voiced) : List Voiced :=
        results ++ [output, unseen "said"] ++ scope
      if mine != callee.speakers || known.any (!·.direct) then refused
      else if isEmpty output && types.all isEmpty then
        let empty (_ : Nat) : Voiced :=
          { type := .tuple [], known := .tuple [], free := true, title := "value" }
        .quiet call (if one.byLetters then none else some (nothingSaid mine.length))
          (next (after ((List.range players.length).map empty) (empty 0)) (name :: taken))
      else .call call ⟨outputName, output, (here.valueType output).text⟩
        ((resultNames.zip types).map fun (name, type) =>
          ⟨name, type, (functionType here.elements type).text⟩)
        (next (after ((List.range players.length).reverse.map given)
          (gives "output" false outputName output)) (outputName :: resultNames ++ taken))
    | .loop size carried over _ =>
      match blocks with
      | [.mk nodes results] =>
        let stops := one.protocol.stopNames nodes
        let name := unused taken (if stops.length = 1 then stops.headD "step" else "step")
        let body := enter here scope taken name size carried over results
          ((binds.drop 1).reverse.map (·.type))
        .loop body.loop
          (one.due (path ++ [place]) body.here
            (body.loop.kept :: body.loop.states.map (·.name) ++ taken) body.finish 0 body.scope
            nodes)
          (next body.after (body.loop.lasts.map (·.name) ++ taken))
      | _ => refused
    | _ => refused

/-! ## The statements -/

/-- What is owed before the first node. -/
def start (one : Speaking) : Due :=
  match one.protocol.linked.source.layout with
  | .error _ => .ended (some nothing) fun _ => nothing.text
  | .ok ⟨_, .mk nodes places⟩ =>
    let source := one.protocol.linked.source.signature
    let named (isKnown : Bool) (name : String) (type : Ty) : Voiced :=
      { type, known := .term (word name), free := !isKnown, title := name, name := some name }
    let knows (role : Nat) : Voiced :=
      match one.speakers.idxOf? role with
      | some place => (one.witnesses[place]?.map fun (name, type) => named false name type).getD
          default
      | none => unseen "witness"
    let scope := (List.range source.roles.length).reverse.map knows ++
      [named true "claim" source.claim]
    let finish (scope : List Voiced) : Due :=
      let at_ (place : Nat) : Voiced := scope.getD (places.getD place 0) default
      let results := (one.speakers.zip one.results).map fun (role, _, type) =>
        (at_ (role + 1), type)
      let holds : Phrase := (word "holds").atNames
        ((at_ 0).sized.argument :: results.map fun (value, _) => value.unsized.phrase.argument)
      .ended (if one.protocol.leaves then some holds else none) fun proof =>
        s!".done ⟨{(at_ 0).item true one.here source.output}, {(tuple (results.map
          fun (value, type) => value.item false one.here type)).text}, rfl, rfl, {proof}⟩"
    one.due [] one.here ("claim" :: one.witnesses.map (·.1)) finish 0 scope nodes

/-- The claim and what the roles know, each with its type. -/
def given (one : Speaking) : List Typed :=
  ("claim", (one.here.valueType one.protocol.linked.source.signature.claim).text) ::
    one.witnesses.map fun (name, type) => (name, (functionType one.here.elements type).text)

/-- The type of a relation of the output and of what the roles have at the end. -/
def relationType (one : Speaking) : String :=
  " → ".intercalate (one.here.beforeArrow one.protocol.linked.source.signature.output ::
    one.results.map (fun (_, type) => (functionType one.here.elements type).at .application) ++
    ["Prop"])

end Speaking

namespace Protocol

/-- The roles of the protocol that speak, with names for what they have. -/
def speaking (one : Protocol) (text : Text) (byLetters : Bool) : Speaking :=
  let named (name : String) (types : List Ty) : List (String × Ty) :=
    (distinct (types.map fun _ => name)).zip types
  { text, protocol := one, byLetters, speakers := one.speakers
    witnesses := named "witness" (one.ofSpeakers (·.witness))
    results := named "result" (one.ofSpeakers (·.result)) }

/-- What the roles pass that speak. -/
def spokenStatement (one : Protocol) (speaking : Speaking) : Declaration :=
  let source := one.linked.source.signature
  let ground (type : Ty) : String := (one.here.ground type).text
  let types (values : List (String × Ty)) (write : Ty → String) : String :=
    listed (values.map fun (_, type) => write type)
  let results := (List.range speaking.results.length).map fun place =>
    ((word "result").part place).text
  [doc <| s!"**What the speaking roles of `{one.name}` pass** at a claim and at what they know: " ++
      "their run is accepted, with no error, with an output and results of which `holds` holds.",
    s!"abbrev {one.name}.Spoken{binder one.naturals "Nat"}{String.join (speaking.given.map
      fun (name, type) => binder [name] type)}{binder ["holds"] speaking.relationType} : Prop :=",
    s!"  Law.Spoken answers {one.name}.exported {listed one.naturals} (claimType := {
        ground source.claim}) (outputType := {ground source.output}) (shapes := {
        types speaking.witnesses (shape · |>.text)}) (others := {
        types speaking.results (shape · |>.text)}) {types speaking.witnesses ground} {
        types speaking.results ground} claim {(tuple (speaking.witnesses.map (·.1))).text} " ++
      s!"fun output result => {" ".intercalate ("holds output" :: results)}"]

/-- That the roles which speak see the nodes, and that a protocol without calls has none. -/
def viewedTheorems (one : Protocol) : List Declaration :=
  let name := one.name
  [[doc s!"The nodes of `{name}` are seen by the roles that speak.",
      s!"theorem {name}.viewed : ({name}.linked.source.view (Demonstrandum.Source.Round.speakers {
        name}.linked)).isOk = true := by decide +kernel"]] ++
    if !one.calls.isEmpty then [] else
      let none (vocabulary : String) : String := s!"([] : List (Exported {vocabulary} × List Nat))"
      [leavingOut Assumption.ofMeaning ++ [doc s!"`{name}` calls no protocol.",
        s!"theorem {name}.quiet : acceptsLinked {none "v"} {name}.linked = true :=",
        s!"  (acceptsLinked_congr (one := {none "v"}) (other := {
          none (Algebra.named "vocabulary")}) rfl {name}.linked).trans (by decide +kernel)"]]

/-- The premises of the rule of the roles that speak. -/
def spokenPremises (premises : Premises) : List String :=
  ((distinct (premises.all.map (·.name))).zip premises.all).map fun (name, one) =>
    s!"    ({name} : {one.says})"

/-- The proof of that rule: a line for each node. -/
def spokenWalk (due : Due) (premises : Premises) : List String :=
  (due.walk 0 (.premises (distinct (premises.all.map (·.name))) [])).map ("      " ++ ·)

/-- The assumptions that the rule has no use of. It has one of an assumption where one of the facts
has that it reads. -/
def spokenUnread (one : Protocol) (due : Due) (premises : Premises) : List Assumption :=
  let meant := one.readsMeaning (" ".intercalate (spokenWalk due premises))
  let asked := computedBy (" ".intercalate (spokenPremises premises))
  let read (assumed : Assumption) : Bool :=
    meant || due.steps.any (!·.unread.contains assumed)
  Assumption.classedBut ((List.range algebra.classes.length).filter fun one =>
    read (.classed one) || asked.contains one) ++ if read .lawful then [] else [.lawful]

/-- **The rule of the roles that speak.** -/
def spokenTheorem (one : Protocol) (speaking : Speaking) (due : Due) (premises : Premises) :
    Declaration :=
  let name := one.name
  let given := speaking.given
  let walk := spokenWalk due premises
  let invariant := (premises.loop.map fun loop => implicit [loop.kept] loop.type).getD ""
  let holds := if one.leaves && !premises.isLeft then
    implicit ["holds"] speaking.relationType else ""
  let relation := if !one.leaves then (nothingSaid speaking.results.length).text else
    match premises.loop, premises.isLeft with
    | some loop, true => s!"({loop.keptAt loop.count.argument []})"
    | _, _ => "holds"
  let called := if one.calls.isEmpty then
      s!".nil (fun _ member => nomatch member) {name}.quiet"
    else s!"({consed (one.calls.map fun _ => "⟨rfl, rfl⟩")}) ({name}.callees answers) {
      name}.accepted"
  leavingOut (one.spokenUnread due premises) ++
    [doc s!"**The speaking roles of `{name}` pass**, from what an author owes at its nodes.",
      s!"theorem {name}.spoken{binder one.naturals "Nat"}{String.join (given.map
        fun (name, type) => binder [name] type)}{invariant}{holds}"] ++ spokenPremises premises ++
    [s!"    : {name}.Spoken answers{arguments (one.naturals ++ given.map (·.1))} {relation} :=",
      s!"  .of_nodes rfl rfl {called} {name}.viewed rfl fun _ {
        orBlank (" ".intercalate walk) "long"} =>"] ++ walk

/-- What `Passes` takes, and what it says: that the steps of the protocol pass by the functions of
the text. -/
def passesStatement (one : Protocol) (speaking : Speaking) : String × String :=
  let owed := (speaking.start.owed.getD (word "True")).text
  let binders := String.join (speaking.given.map fun (name, type) =>
      binder [orBlank owed name] type) ++
    if one.leaves then binder ["holds"] speaking.relationType else ""
  (binder (one.naturals.map (orUnused s!"{binders} {owed}")) "Nat" ++ binders, owed)

/-- In words, what the statement of `Passes` is for all of: the coins, and what the roles sample,
where something is owed at them. -/
def whatever (due : Due) : String :=
  match due.draws false, due.draws true with
  | true, true => ", whatever the coins are and whatever the roles sample"
  | true, false => ", whatever the coins are"
  | false, true => ", whatever the roles sample"
  | false, false => ""

/-- That the steps pass by the functions of the text, over any types with the operations of the
unit; that the roles pass then; and that what is left may say less. -/
def passesTheorems (one : Protocol) (spoken loose : Speaking) (due : Due) (premises : Premises) :
    List Declaration :=
  let name := one.name
  let leaves := one.leaves
  let (binders, owed) := one.passesStatement loose
  let holds := if leaves then " holds" else ""
  let given := arguments (one.naturals ++ spoken.given.map (·.1))
  let types := Elements.anyTypes one.voiced
  let implicits (speaking : Speaking) : String := implicit one.naturals "Nat" ++
    String.join (speaking.given.map fun (name, type) => implicit [name] type)
  let words := s!"**The steps of `{name}` pass**, over {algebra.words.any} and by the functions " ++
    s!"of the text alone: from a claim and what the speaking roles know, each check is true{
      if leaves then " and `holds` holds of what is left" else ""}{whatever due}.{
      if one.calls.isEmpty then "" else " A protocol that it calls passes in the same words."}{
      if premises.loop.isNone then ""
      else " A loop passes by what is kept between its rounds."}"
  -- A class of which the rule has no use stands perhaps in the statement of `Passes`. And what the
  -- protocol calls passes perhaps by the law of the unit, which is over all classes.
  let unread := (one.spokenUnread due premises).filter fun
    | .classed position => !(one.lawful || (Algebra.classesOver one.voiced).contains position)
    | .lawful => !one.lawful
    | _ => true
  let rule := s!"{name}.spoken answers{given}{arguments (premises.all.map (·.proof.argument))}"
  let rule := match premises.loop, premises.isLeft with
    | some loop, true => loop.leftFrom rule
    | _, _ => rule
  let proof := s!"{premises.opening}{rule}"
  let left := " ".intercalate ("output" :: spoken.results.map (·.1))
  [[doc words, s!"abbrev {name}.Passes{types}{binders} : Prop :=",
      s!"  {(owed.replace " ∧ " " ∧⏎").replace "→ Prop, " "→ Prop,⏎"}"],
    leavingOut unread ++
    [doc <| s!"Where the steps of `{name}` pass by the functions of the text, its speaking " ++
        "roles pass.",
      s!"theorem {name}.Passes.spoken{implicits spoken}{
        if leaves then implicit ["holds"] spoken.relationType else ""}",
      s!"    ({orBlank proof "passes"} : {one.passesAt .meant}{given}{holds}) :⏎{
        name}.Spoken answers{given} {
        if leaves then "holds" else (nothingSaid spoken.results.length).text} :=",
      s!"  {proof}"]] ++
    if !leaves then [] else
      [[doc "What is left may say less.",
        s!"theorem {name}.Passes.mono{types}{implicits loose}{
          implicit ["holds", "less"] loose.relationType}",
        s!"    (passes : {one.passesAt .letters}{given} holds) (weaker : ∀ {left}, holds {
          left} → less {left}) :⏎{one.passesAt .letters}{given} less :=",
        s!"  {(due.weakened (spoken.results.length + 1) (word "passes")).text}"]]

end Protocol

/-- What is printed of the roles of a protocol that speak: the steps whose facts the rule takes, and
the rule with what an author has of it. -/
def Protocol.spokenRule (text : Text) (one : Protocol) : List SpokenStep × List Declaration :=
  let spoken := one.speaking text false
  let due := spoken.start
  let premises := due.premises (word "passes") []
  (due.steps, one.spokenTheorem spoken due premises ::
    one.passesTheorems spoken (one.speaking text true) due premises)

namespace Text

/-- The text with what is read from what the speaking roles of each protocol owe: which letters
stand in it, and whether they pass by the law of the unit. A protocol stands behind those that it
calls. -/
def voiced (text : Text) : Text :=
  text.protocols.foldl (init := { text with protocols := [] }) fun before one =>
    let whole := { before with protocols := before.protocols ++ [one] }
    let (binders, owed) := one.passesStatement (one.speaking whole true)
    let voiced := Algebra.lettersIn s!"{binders} {owed}"
    let due := (one.speaking whole false).start
    let lawful := !(one.spokenUnread due (due.premises (word "passes") [])).contains .lawful ||
      before.protocols.any fun called => called.lawful && one.calls.any (·.name = called.name)
    { before with protocols := before.protocols ++ [{ one with voiced, lawful }] }

/-- The protocols of a text that have no speaking rule. Of a protocol that calls others the rule
asks what a caller of it would take. -/
def unvoiced (text : Text) : List (String × String) :=
  let unlinked := text.unlinked
  text.leftOut fun one =>
    (if one.calls.isEmpty && one.takesLoops then none else unlinked.lookup one.name) <|>
      let (steps, rule) := one.spokenRule text
      lacking (rule ++ steps.map (·.fact)).flatten

/-- The facts of the steps of roles that speak. -/
def spokenSteps (text : Text) : List Declaration :=
  let unvoiced := text.unvoiced
  (text.protocols.filter fun one => (unvoiced.lookup one.name).isNone).flatMap fun one =>
    one.heading :: one.viewedTheorems ++ (one.spokenRule text).1.map (·.fact)

/-- What the roles that speak pass, of each protocol of a text, and its speaking rule, or why it has
none. -/
def spokenRules (text : Text) : List Declaration :=
  let unvoiced := text.unvoiced
  text.protocols.flatMap fun one =>
    [one.heading, one.spokenStatement (one.speaking text false)] ++
      match unvoiced.lookup one.name with
      | some reason => [one.withoutRule "speaking rule" reason]
      | none => (one.spokenRule text).2

end Text

end

end Quod.Cli.Rules
