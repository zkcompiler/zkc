module

public import Quod.Cli.Rules.Step

/-!
# The relation before the nodes of a protocol

An author of a proof gives a relation of the claim of each call, and of each loop an invariant. What
the output of a call has to reach is computed from what the description does after it: the checks
that are told, and the next relation at the values that everyone computes. `Ruled.run` goes over the
nodes from the relation after them to the one before them. On its way it leaves the calls and the
loops (`Stop`), each with what an author owes there, and with the steps from what a law of the nodes
gives to that (`Owes`).

The steps are lines of a proof. A term says with `valuesAt_more` and with `at_x` where the values
that it reads stand in a scope.
-/

namespace Quod.Cli.Rules

open Quod.Datum

public section

variable [algebra : Algebra]

/-! ## Scopes, relations and stops -/

/-- A value in scope for an author. -/
structure Stands where
  type : Ty
  /-- What it is, where everyone holds it. -/
  value : Option Known := none
  /-- The term that says that it stands at its position. -/
  proof : String := nothing.text
  /-- The name of the variable that it is, where it is one. -/
  name : Option String := none
  /-- Whether that is a variable of the scope around the innermost loop. -/
  outer : Bool := false

/-- A variable of an author where a rule stands: its type and the names of the naturals there, the
scope that it stands in and its position in it. -/
structure Variable where
  name : String
  type : Ty
  here : Here
  scope : String
  position : Nat

/-- Whether a variable stands around the innermost loop. -/
def Variable.isOuter (one : Variable) : Bool :=
  one.scope = "outer"

/-- A relation before nodes: the lines from the relation that a law gives to it, its parts, each
with the term that proves it, and the words of the values that the lines read. -/
structure Owes where
  lines : List Line := []
  parts : List (Phrase × String) := []
  reads : List String := []
  deriving Inhabited

namespace Owes

def relation (owes : Owes) : Phrase :=
  conjunction (owes.parts.map (·.1))

def proof (owes : Owes) : Phrase :=
  match owes.parts with
  | [] => word "trivial"
  | [(_, proof)] => proofOf proof
  | parts => proofOf s!"⟨{", ".intercalate (parts.map (·.2))}⟩"
where
  -- A name, or a law at arguments.
  proofOf (text : String) : Phrase :=
    ⟨text, if text.contains ' ' then .application else .word⟩

/-- Whether a variable stands in the relation or is read on the way to it. -/
def needs (owes : Owes) (name : String) : Bool :=
  owes.reads.contains name || owes.parts.any fun (part, _) => uses part.text name

end Owes

/-- A loop around a node: the name of its round, and its count. -/
abbrev Rounds :=
  List (String × Phrase)

/-- A call among the nodes of a protocol, with what an author owes there. -/
structure Call where
  name : String
  callee : String
  /-- Whether what is called starts at a coin. -/
  drawn : Bool
  sizes : List Phrase
  path : List Nat
  here : Here
  rounds : Rounds
  /-- The relation of the claim. It has a name of its own (`own`) where it is no invariant. -/
  valid : Phrase
  own : Option String
  claim : Ty
  output : Ty
  /-- The variables that the relations read. -/
  reads : List Variable
  /-- The name of the output, and what is owed after it, with the lines to that. -/
  made : String
  after : Owes
  first : List Line

/-- A loop among the nodes of a protocol, with what an author owes there. -/
structure Loop where
  name : String
  /-- The name of the invariant. -/
  kept : String
  path : List Nat
  here : Here
  index : String
  count : Phrase
  rounds : Rounds
  /-- The values that it carries and everyone holds, by place, and how many it carries. -/
  held : List (Nat × Ty)
  carried : Nat
  /-- The variables around it that the invariant reads. -/
  reads : List Variable
  /-- The names of the values that everyone holds, at the start of the body and after the loop. -/
  states : List String
  lasts : List String
  /-- What is owed there, with the lines to that. -/
  before : Owes
  after : Owes
  first : List Line
  second : List Line
  /-- Whether what is owed at the start of the body is the invariant itself, and whether what is
  owed after the loop is the relation at the end of the protocol. -/
  same : Bool
  ended : Bool

/-- An invariant at a round and at values. Before these it takes the rounds of the loops around its
own and the variables that it reads. -/
def invariantAt (title : String) (rounds : Rounds) (reads : List Variable) (round : Phrase)
    (values : List String) : Phrase :=
  apply title (rounds.map (word ·.1) ++ reads.map (word ·.name) ++ round :: values.map word)

/-- The invariant of a loop at a round and at values. -/
def Loop.keptAt (one : Loop) (round : Phrase) (values : List String) : Phrase :=
  invariantAt one.kept one.rounds one.reads round values

/-- A call or a loop, and in a loop those of its body. -/
inductive Stop where
  | call (one : Call)
  | loop (one : Loop) (inside : List Stop)

/-! ## Values in scope -/

def valueAt (scope : List Stands) (position : Nat) : Option Known :=
  (scope[position]?).bind (·.value)

/-- The value at a position as an argument. -/
def argumentAt (scope : List Stands) (position : Nat) : String :=
  ((valueAt scope position).map (·.phrase.argument)).getD nothing.text

def proofAt (scope : List Stands) (position : Nat) : String :=
  ((scope[position]?).map (·.proof)).getD nothing.text

/-- The variable at a position, or a blank. -/
def nameAt (scope : List Stands) (position : Nat) : String :=
  ((scope[position]?).bind (·.name)).getD "_"

/-- The term for the values at some positions of a scope. -/
def valuesTerm (scope : List Stands) (positions : List Nat) : String :=
  positions.foldr (init := "rfl") fun position rest =>
    s!"(valuesAt_more {proofAt scope position} {rest})"

/-- The words of the values at some positions. -/
def wordsAt (scope : List Stands) (positions : List Nat) : List String :=
  positions.flatMap fun position =>
    match valueAt scope position with
    | some value => words value.phrase.text
    | none => []

/-- The variables of a scope, the oldest first. -/
def variablesOf (here : Here) (scope : List Stands) : List Variable :=
  (scope.zipIdx.filterMap fun (one, position) =>
    if one.outer then none
    else one.name.map fun name => ⟨name, one.type, here, "scope", position⟩).reverse

/-- What stands behind values that come before a scope: its variables, each by the name of its
fact. Of a variable around a loop no law says that it stands there, where `place` is, in words. -/
def olderOf (place : String) (scope : List Stands) : List Stands :=
  let unread := (wordless s!"{place} it reads a value from before the loop").text
  scope.map fun one =>
    match one.name with
    | some name => { one with proof := if one.outer then unread else s!"at_{name}" }
    | none => { one with value := none, proof := nothing.text }

/-- Variables, each with where it stands, as arguments. -/
def givenAs (scope : List Stands) (reads : List Variable) : String :=
  arguments (reads.flatMap fun one =>
    [one.name, if one.isOuter then s!"here_{one.name}" else proofAt scope one.position])

/-- The line that a variable stands somewhere, from where it stood. -/
def standing (name proof : String) : Line :=
  ⟨s!"at_{name}", s!"({proof}).trans here_{name}", s!"at_{name}"⟩

mutual

/-- A value as a function takes it. A function of places has its type said, since Lean does not find
from it alone how many places there are. -/
def Known.unsized (here : Here) (value : Known) : Ty → Phrase
  | .tuple items => Rules.tuple (value.unsizedParts here 0 items)
  | type =>
    let phrase := value.phrase
    let typed := if phrase.rank = .free then ofType phrase.text (here.valueType type).text
      else phrase
    Rules.unsized typed type
termination_by structural type => type

def Known.unsizedParts (here : Here) (value : Known) (position : Nat) : List Ty → List String
  | [] => []
  | item :: rest =>
    ((value.part position).unsized here item).text :: value.unsizedParts here (position + 1) rest
termination_by structural items => items

end

/-- A value of a scope as a function takes it. -/
def unsizedAt (here : Here) (scope : List Stands) (position : Nat) : Phrase :=
  match scope[position]? with
  | some { type, value := some value, .. } => value.unsized here type
  | _ => nothing

/-! ## Steps -/

/-- What of a protocol its rule reads, with the number of its calls and of its loops. -/
structure Ruled where
  text : Text
  protocol : Protocol
  calls : Nat
  loops : Nat

namespace Ruled

/-- The function in a slot at sizes and at values in scope. -/
def applied (rule : Ruled) (here : Here) (scope : List Stands) (slot : Nat)
    (static : List Size) (positions : List Nat) : Phrase :=
  match rule.protocol.function rule.text slot with
  | none => nothing
  | some made =>
    apply (made.atTypes .meant)
      (static.map here.size ++ positions.map (unsizedAt here scope))

/-- What a shared action gives, as a value of an author. -/
def gives (rule : Ruled) (here : Here) (scope : List Stands) : Action → Known
  | .compute type value =>
    if (structureProof value).isSome then
      structured here (scope.map (·.value.getD .none)) type value
    else
      let read := (List.range scope.length).map fun position =>
        .term (unsizedAt here scope position)
      .term (ofType ((expression here read value).sized type).text (here.valueType type).text)
  | .call type slot static positions =>
    .term (sized (rule.applied here scope slot static positions) type)

/-- The fact of a step at the values in scope. That a check passes is said for a verifier that knows
some interpretation. -/
def fact (rule : Ruled) (path : List Nat) (here : Here) (told : Bool) (scope : List Stands)
    (step : Step) (positions : List Nat) : String :=
  let title := s!"{rule.protocol.name}.step{"_".intercalate (path.reverse.map toString)}"
  let said := saidAt rule.protocol.naturals here (scope.map (·.type)) step
  let values := if positions.isEmpty && !told then [] else [valuesTerm scope positions]
  " ".intercalate ([title, "I"] ++ (if told then ["_"] else []) ++ said.given ++
    positions.map (nameAt scope) ++ values)

end Ruled

/-! ## The nodes from the last to the first -/

/-- Where nodes stand. -/
structure Spot where
  /-- The places of the loops around, that of the innermost first. -/
  path : List Nat := []
  here : Here
  /-- The loops around, the outermost first. -/
  rounds : Rounds := []
  /-- The variables around the innermost loop that the relations in it read. -/
  around : List Variable := []
  /-- What is owed after the last node, at a scope and from a term for what a law gives there. -/
  finish : List Stands → String → Owes

/-- The name of the relation of an author at a call or at a loop: `one` where there is one such, and
else with the name of the call or of the loop behind it. -/
def relationName (one : String) (count : Nat) (name : String) : String :=
  if count = 1 then one else s!"{one}{capital name}"
where
  capital (name : String) : String :=
    match name.toList with
    | first :: rest => String.ofList (first.toUpper :: rest)
    | [] => name

/-- The variables of a scope that has values of these types behind the innermost: the carried
values of a loop, the last nearest. `named` has the names of those that everyone holds, by place. -/
def entered (named : List (Nat × String)) (types : List Ty) : List Stands :=
  (types.zipIdx.map fun (type, place) =>
    match named.lookup place with
    | some name =>
      { type, value := some (.term (word name)), proof := s!"at_{name}", name := some name }
    | none => { type }).reverse

/-- Names for the values that a loop carries and everyone holds, each by its place. -/
def carriedNames (scope : List Stands) (places : List Nat) (name : String) : List (Nat × String) :=
  places.zipIdx.map fun (place, number) =>
    (place, unused (scope.filterMap (·.name)) (if number = 0 then name else s!"{name}{number + 1}"))

mutual

/-- The names of the calls and of the loops among nodes, in their order: a loop, then those in it.
`callee` has the name of a call. -/
def stopNames (callee : Nat → String) : List LayoutNode → List String
  | [] => []
  | .node step _ _ blocks :: rest =>
    (match step with
      | .invoke slot _ _ _ _ _ _ _ => [callee slot]
      | .loop _ _ _ _ => ["loop"]
      | _ => []) ++ stopNamesIn callee blocks ++ stopNames callee rest

def stopNamesIn (callee : Nat → String) : List LayoutBlock → List String
  | [] => []
  | .mk nodes _ :: rest => stopNames callee nodes ++ stopNamesIn callee rest

end

namespace Protocol

/-- What the protocol calls at a slot. -/
def callee (one : Protocol) (slot : Nat) : Callee :=
  one.calls.getD slot { name := nothing.text }

/-- The name of what is asked of the protocol that is called at a slot. -/
def premiseName (one : Protocol) (slot : Nat) : String :=
  unused (algebra.ownNames ++ algebra.termNames ++ "i" :: placeLetters ++ one.naturals ++
    one.name :: one.calls.map (·.name)) (lowered (one.callee slot).name)

/-- The names of its calls and loops. -/
def stopNames (one : Protocol) (nodes : List LayoutNode) : List String :=
  Rules.stopNames one.premiseName nodes

end Protocol

mutual

/-- **The relation before nodes, from the relation after them**, with the calls and the loops among
them. `names` are the names that these take, `related` is the term for what a law gives, and
`invariant` is a relation that the first call takes a variable by. -/
def Ruled.run (rule : Ruled) (spot : Spot) (invariant : Option (String × Phrase)) :
    List String → Nat → String → List Stands → List LayoutNode → Owes × List Stop
  | _, _, related, scope, [] => (spot.finish scope related, [])
  | names, place, related, scope, .node step binds _ blocks :: rest =>
    let path := place :: spot.path
    let bound (position : Nat) : Ty := ((binds[position]?).map (·.type)).getD .bool
    let refused : Owes × List Stop := ({ parts := [(nothing, nothing.text)] }, [])
    match step with
    | .own _ _ | .perform _ _ _ _ _ =>
      let law := match step with
        | .own _ _ => "of_own"
        | _ => "of_perform"
      rule.run spot invariant names (place + 1) s!"({law} {related})"
        ({ type := bound 0, proof := "rfl" } :: scope) rest
    | .shared action =>
      let positions := match action with
        | .compute _ value => positionsOf value
        | .call _ _ _ positions => positions
      let given := rule.gives spot.here scope action
      let (owes, stops) := rule.run spot invariant names (place + 1) "related"
        ({ type := bound 0, value := some given, proof := "rfl" } :: scope) rest
      let fact := rule.fact path spot.here false scope step positions
      ({ owes with
          lines := { name := "related", value := s!"of_shared {related} ({fact})" } :: owes.lines
          reads := wordsAt scope positions ++ owes.reads }, stops)
    | .tell slot static positions =>
      let check := (rule.applied spot.here scope slot static positions).holds
      let (owes, stops) := rule.run spot invariant names (place + 1) s!"{related}.2" scope rest
      let fact := rule.fact path spot.here true scope step positions
      ({ lines := { name := s!"passes{place}", value := s!"({fact}).mp {related}.1" } :: owes.lines
         parts := (check, s!"passes{place}") :: owes.parts
         reads := wordsAt scope positions ++ owes.reads }, stops)
    | .invoke slot sizes _ claimAt _ _ _ _ =>
      let callee := rule.protocol.callee slot
      let results := List.range callee.verifies.length
      let name := names.headD "call"
      let output := unused (scope.filterMap (·.name)) "output"
      let after := (results.map fun position =>
          ({ type := bound position, proof := s!"at_result{position}" } : Stands)) ++
        entered [(1, output)] [.bool, bound results.length] ++
        olderOf "behind a call in a loop" scope
      let (owes, stops) := rule.run spot none names.tail (place + 1) "related" after rest
      -- A relation of the claim reads every variable in scope, and the claim itself where what is
      -- owed of the output reads it.
      let claimName := (scope[claimAt]?).bind (·.name)
      let inner := (variablesOf spot.here scope).filter fun one =>
        some one.name != claimName || owes.needs one.name
      let reads := spot.around ++ inner
      let played := s!"(played := {callee.verifies})"
      let first := ((variablesOf spot.here scope).map fun one =>
          let position := one.position + results.length + 2
          standing one.name
            s!"calledScope_older {played} (position := {position}) rfl scope packet") ++
        [{ name := s!"at_{output}", value :=
            s!"(calledScope_output {played} rfl scope packet).trans (congrArg some same)" }] ++
        results.map fun position =>
          { name := s!"at_result{position}", pattern := s!"⟨_, at_result{position}⟩", value :=
              s!"calledScope_result {played} (position := {position}) (by decide) scope packet" }
      let title := relationName "valid" rule.calls name
      let own : Phrase := apply title ((spot.around.map (·.name) ++ spot.rounds.map (·.1) ++
        inner.map (·.name)).map word)
      let (valid, isOwn) := match invariant with
        | some (state, relation) =>
          if some state = claimName && inner.isEmpty then (relation, false) else (own, true)
        | none => (own, true)
      let claim := argumentAt scope claimAt
      let taken := s!"of_invoke {related} {proofAt scope claimAt}{givenAs scope reads}"
      ({ parts := [(⟨s!"{valid.text} {claim}", .application⟩, s!"reads_at ({taken})")]
         reads := words claim },
        .call {
          name, callee := callee.name, drawn := callee.opening.atCoin
          sizes := sizes.map spot.here.plain.size, path
          here := spot.here, rounds := spot.rounds, valid, own := if isOwn then some title else none
          claim := ((scope[claimAt]?).map (·.type)).getD .bool, output := bound results.length
          reads, made := output, after := owes, first } :: stops)
    | .loop size carried over _ =>
      match blocks with
      | [.mk nodes results] =>
        -- No law says in an inner loop where a value from before the outer one stands.
        if !spot.around.isEmpty then
          let reason := "the invariant of a loop with a loop in it reads a value from before it"
          ({ parts := [(wordless reason, nothing.text)] }, [])
        else rule.loop spot names place related scope binds (spot.here.size size) carried over nodes
          results rest
      | _ => refused
    | _ => refused
termination_by _ _ _ _ nodes => sizeOf nodes

/-- The relation before a loop: its invariant at the values that it starts from. -/
def Ruled.loop (rule : Ruled) (spot : Spot) (names : List String) (place : Nat) (related : String)
    (scope : List Stands) (binds : List Bound) (count : Phrase) (carried : List Carried)
    (over : List Nat) (nodes : List LayoutNode) (results : List Nat) (rest : List LayoutNode) :
    Owes × List Stop :=
  let path := place :: spot.path
  let index := spot.here.index
  let name := names.headD "loop"
  let title := relationName "kept" rule.loops name
  let size := carried.length
  let known := carried.zipIdx.filter fun (one, _) => isKnown one.holders
  let places := known.map (·.2)
  let states := carriedNames scope places "state"
  let lasts := carriedNames scope places "last"
  let stands (named : List (Nat × String)) : List Line := named.map fun (place, name) =>
    standing name
      s!"carried_at (position := {size - 1 - place}) (place := {place}) long rfl"
  let inside := (rule.protocol.stopNames nodes).length
  let (after, others) := rule.run spot none (names.drop (inside + 1)) (place + 1) "related"
    ({ type := .bool, proof := "rfl" } ::
      entered lasts ((binds.drop 1).reverse.map (·.type)) ++
        olderOf "behind a loop in a loop" scope) rest
  let kept := invariantAt title spot.rounds
  -- Between the carried values and the scope around the loop stand the items of what it reads, the
  -- last nearest. No law says of them what they are.
  let items := (over.map fun position =>
    match (scope[position]?).map (·.type) with
    | some (.sequence item _) => ({ type := item } : Stands)
    | _ => { type := .bool }).reverse
  let body (reads : List Variable) : Owes × List Stop :=
    let around := reads.map fun one => { one with scope := "outer" }
    let finish (held : List Stands) (related : String) : Owes :=
      let next := places.map fun place => results[place]?.getD 0
      { parts := [(kept reads (index.plus (number 1)) (next.map (argumentAt held)),
          s!"of_carried {related} {valuesTerm held results} rfl{givenAs held around}{
            arguments (next.flatMap fun position => [nameAt held position, "rfl"])}")]
        reads := wordsAt held results }
    let invariant := match states with
      | [(_, state)] => some (state, kept reads index [])
      | _ => none
    let inner : Spot := {
      path, around, finish
      here := spot.here.inRound count index
      rounds := spot.rounds ++ [(index.text, count)] }
    rule.run inner invariant (names.tail.take inside) 0 "related"
      (entered states (carried.map (·.type.atCarried)) ++ items ++
        (olderOf "in a loop in a loop" scope).map fun one =>
          { one with outer := true, type := one.type.lift 2 0 }) nodes
  -- An invariant reads the variables around the loop that what is in it or after it reads.
  let variables := variablesOf spot.here scope
  let first := (body (variables.filter (after.needs ·.name))).1
  let reads := variables.filter fun one => after.needs one.name || first.needs one.name
  let (before, stops) := body reads
  let behind := reads.map fun one =>
    let around := s!"around_at (position := {one.position + over.length + size}) (place := {
      one.position + over.length}) long rfl"
    let proof := if over.isEmpty then around else
      s!"({around}).trans ((around_at (place := {
        one.position}) (itemsOf_length _ _ _) rfl).trans here_{one.name})"
    if over.isEmpty then standing one.name proof
    else { name := s!"at_{one.name}", value := proof }
  let positions := carried.map (·.initial)
  let initials := known.map fun (one, _) => one.initial
  ({ lines := [{ name := "related", value := s!"of_loop {related} {valuesTerm scope positions}" }]
     parts := [(kept reads (number 0) (initials.map (argumentAt scope)),
      s!"related rfl{givenAs scope reads}{
        arguments (initials.flatMap fun position => [nameAt scope position, "rfl"])}")]
     reads := wordsAt scope positions },
    .loop {
      name, kept := title, path, here := spot.here, index := index.text, count
      rounds := spot.rounds, held := known.map fun (one, place) => (place, one.type)
      carried := size, reads, states := states.map (·.2), lasts := lasts.map (·.2), before, after
      first := stands states ++ behind
      second := stands lasts ++ (reads.map fun one => standing one.name
        s!"around_at (position := {one.position + size}) (place := {one.position}) long rfl")
      same := before.parts.map (·.1.text) = [(kept reads index (states.map (·.2))).text]
      ended := path.length = 1 && reads.isEmpty && lasts.length = 1 &&
        after.parts.map (·.1.text) = [" ".intercalate ("ended" :: lasts.map (·.2))] } stops ::
      others)
termination_by 1 + sizeOf nodes + sizeOf rest

end

/-! ## The rule of a protocol -/

/-- How a protocol is ruled: the relation before its first node, and the calls and the loops among
its nodes. -/
structure Rule where
  before : Owes
  stops : List Stop
  /-- The position of the claim at the start, and of the output at the end. -/
  claimAt : Nat
  outputAt : Nat
  /-- The relation of the output. -/
  ended : Phrase

/-- Whether everyone holds a value without a witness: the empty tuple. -/
def isEmpty : Ty → Bool
  | .tuple [] => true
  | _ => false

/-- The rule of a protocol: with the invariant of its last loop as the relation of the output, where
what the loop gives is the output. -/
def Protocol.rule (text : Text) (one : Protocol) : Option Rule :=
  match one.linked.source.layout with
  | .error _ => none
  | .ok ⟨start, .mk nodes results⟩ =>
    let names := one.stopNames nodes
    let loops := names.count "loop"
    let output := results.headD 0
    let type := one.linked.source.signature.output
    let finish (scope : List Stands) (related : String) : Owes :=
      if isEmpty type then {} else
        { parts := [(apply "ended" [word (argumentAt scope output)],
            s!"of_output {related} {proofAt scope output}")]
          reads := wordsAt scope [output] }
    let begun := start.zipIdx.map fun (held, position) =>
      if position + 1 = start.length then
        ({ type := held.type, value := some (.term (word "claim")), proof := "at_claim"
           name := some "claim" } : Stands)
      else { type := held.type, proof := s!"at_witness{position}" }
    let (before, stops) :=
      (⟨text, one, names.length - loops, loops⟩ : Ruled).run { here := one.here, finish } none
        (distinct names) 0 "related" begun nodes
    let last := stops.findSome? fun
      | .loop loop _ => if loop.ended then some (apply loop.kept [loop.count]) else none
      | .call _ => none
    some {
      before, stops, claimAt := start.length - 1, outputAt := output
      ended := if isEmpty type then ⟨"fun _ => True", .free⟩ else last.getD (word "ended") }

end

end Quod.Cli.Rules
