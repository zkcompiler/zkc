module

public import Quod.Cli.Rules.Relation

/-!
# The rules at the nodes of a protocol

`P.nodes_sound` says that a protocol keeps the relations of an author at its nodes, from what the
laws of the nodes leave open: at a call the evidence of the protocol that is called and the step
from what is asked after it, and at a loop the two steps of its invariant. What each law leaves open
is a premise with a name (`Asked`), and the laws in turn are one term (`listTerm`).

Beside it stands what a caller takes of a protocol (`P.called`), and that its interaction is inside
the whole of its nodes (`P.inside`).

A block of coins ends where a message is heard. So the first coins of a part that starts at one
stand in the block of the coins before it, and the law at such a node is another: the errors of the
rounds of a loop add. The printed term has it at one node, and before it only nodes that lose
nothing.
-/

namespace Quod.Cli.Rules

open Quod.Datum

public section

variable [algebra : Algebra]

/-! ## The laws at nodes -/

/-- What a law leaves open: a name, what is asked, and its proof where every relation is true. -/
structure Asked where
  name : String
  type : String
  always : String

/-- The premise that bounds what the errors of the rounds of a loop add up to. It stands after all
others. -/
def roundsName : String :=
  "rounds"

/-- A count as a number that multiplies a bound. -/
def factor (count : Phrase) : String :=
  if count.rank = .word then s!"({count.text} : ENNReal)" else s!"(({count.text} : Nat) : ENNReal)"

/-- What the errors of the rounds of a loop add up to is within the bound. -/
def roundsWithin (count : Phrase) : String :=
  s!"{factor count} * each ≤ largest"

/-- The law at a node: its term, whether a coin stands first in the node or in a call in it, and
whether it loses nothing. -/
structure Ruling where
  term : String
  drawn : Bool := false
  free : Bool := false

/-- **The laws at nodes in turn as one term.** Of nodes that start at no coin it is of `NodesSound`,
and else of `NodesOwed`. -/
def listTerm : List Ruling → String
  | [] => ".nil"
  | one :: rest =>
    if !rest.any (·.drawn) then s!".cons ({one.term}) ({listTerm rest})"
    else if one.free then s!".consFree (NodeSound{one.term}).owed ({listTerm rest})"
    else (wordless "a call or a loop stands in it before one that starts at a coin").text

/-- A loop around nodes, by the names that a law gives there: the scope before the loop, the round,
that it is below the count, and that in words. -/
structure Enclosing where
  outer : String
  index : String
  below : String
  bound : String

/-- Where a list of nodes stands. -/
structure Around where
  /-- The places of the loops around, that of the innermost first. -/
  path : List Nat := []
  here : Here
  /-- The term for the nodes. -/
  nodes : String
  loops : List Enclosing := []
  /-- The relation after the nodes, at a scope. -/
  after : String → String
  /-- The author's part, and whether it is chosen at the scope around the loop. -/
  author : String := "author"
  within : Bool := false
  /-- The name of what bounds the error of what is called here. -/
  largest : String := "largest"

namespace Around

/-- For all rounds of the loops around: with the scopes before the loops or without them, and with a
name for what bounds a round or without one. -/
def bind (around : Around) (scopes named : Bool) (says : String) : String :=
  around.loops.foldr (init := says) fun one says =>
    let scope := if scopes || around.within then s!"({orBlank says one.outer} : Scope I Unit) "
      else ""
    let bound := if named then s!" ({one.below} : {one.bound}), " else s!", {one.bound} → "
    s!"∀ {scope}({one.index} : Nat){bound}{says}"

/-- The names of `bind`. -/
def names (around : Around) (scopes : Bool) : List String :=
  around.loops.flatMap fun one =>
    (if scopes || around.within then [one.outer] else []) ++ [one.index, one.below]

end Around

/-- A name at arguments, in brackets. -/
def called (name : String) (arguments : List String) : String :=
  (apply name (arguments.map word)).argument

/-- A proof that does not read its arguments: those of the loops around and some more. -/
def ignoring (names : List String) (count : Nat) (proof : String) : String :=
  s!"fun {" ".intercalate (names.map (fun _ => "_") ++ List.replicate count "_")} => {proof}"

/-- The law at a call. `after` is the relation after it, at a scope. -/
def callRuling (protocol : Protocol) (around : Around) (place slot claimAt : Nat)
    (sizes : List Size) (name : String) (after : String → String) : Ruling × List Asked :=
  let callee := protocol.callee slot
  let given := listed (sizes.map fun size => (around.here.size size).text)
  let path := toString (place :: around.path)
  let indices := listed (around.here.indices.map (·.text))
  let short := around.names false
  let long := around.names true
  let author := around.author
  let evidence : Asked := {
    name
    type := around.bind false false s!"∀ scope : Scope I Unit, Export ({
      callee.name}.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) {
      given}) (fun claim (_ : Unit) => {author}.valid {path} {
      indices} scope claim) (fun output (_ : Unit) => {author}.holds {path} {
      indices} scope output)"
    always := ignoring short 1 "exportOfAlways _ _ fun _ => trivial" }
  let below : Asked := {
    name := s!"{name}_le"
    type := around.bind false true s!"∀ (scope : Scope I Unit) claim steps, {
      called name (short ++ ["scope"])}.error claim steps ≤ {around.largest}"
    always := ignoring short 3 "le_rfl" }
  let gives : Asked := {
    name := s!"{name}_gives"
    type := around.bind true false <| "∀ (scope : Scope I Unit) (claim : Val I.carrier) " ++
      s!"(packet : Val I.carrier × Unit), scope.1[{claimAt}]? = some claim → {
        after s!"(calledScope {callee.verifies} scope packet)"} → {author}.holds {path} {
        indices} scope (outputOf packet.1, packet.2)"
    always := ignoring long 5 "trivial" }
  let drawn := callee.opening.atCoin
  let (law, hears) := if drawn then ("NodeOwed.invoke", "") else
    (".invoke", s!" ({callee.name}.hears answers _ rfl)")
  let selects := s!"(fun claim => ({callee.name}.called answers _ rfl claim).selects)"
  ({ term := s!"{law} rfl (sizes := {given}) (sizes_tidy rfl) rfl {called name short} {
      called below.name short} {selects}{hears} {called gives.name long}", drawn },
    [evidence, below, gives])

/-- The names of a law in the body of a loop. -/
def Around.enter (around : Around) (count : Phrase) : Enclosing :=
  let depth := around.path.length
  let index := around.here.index.text
  ⟨atDepth "outer" depth, index, atDepth "below" depth, s!"{index} < {count.text}"⟩

/-- The laws at nodes in turn, and what they leave open. `within` are the paths of the loops whose
invariants read what is around them, and the state is the names that are left for calls and
loops. -/
def rulingsOf (protocol : Protocol) (within : List (List Nat)) (site : String) (around : Around)
    (place : Nat) : List LayoutNode → StateM (List String) (List Ruling × List Asked)
  | [] => pure ([], [])
  | .node step _ _ blocks :: rest => do
    let next (default : String) : StateM (List String) String :=
      modifyGet fun names => (names.headD default, names.tail)
    let indices := listed (around.here.indices.map (·.text))
    let after (scope : String) : String :=
      if rest.isEmpty then around.after scope else
        s!"beforeAll {site} {around.author} {around.path} {place + 1} ({around.nodes}.drop {
          place + 1}) {indices} (fun held => {around.after "held"}) {scope}"
    let free (law : String) : Ruling × List Asked := ({ term := s!"{law} rfl", free := true }, [])
    let refused (reason : String) : Ruling × List Asked := ({ term := (wordless reason).text }, [])
    let (ruling, asked) ← show StateM (List String) (Ruling × List Asked) from match step with
      | .shared _ => pure (free ".shared")
      | .own _ _ => pure (free ".own")
      | .perform _ _ _ _ _ => pure (free ".perform")
      | .tell _ _ _ => pure (free ".tell")
      | .invoke slot sizes _ claimAt _ _ _ _ => do
        return callRuling protocol around place slot claimAt sizes (← next "call") after
      | .loop bound _ over _ => do
        let name ← next "loop"
        match blocks with
        | [.mk nodes results] => do
          let count := around.here.size bound
          let path := place :: around.path
          let entered := around.enter count
          let index := entered.index
          let inner := around.here.round count (word index)
          let chosen := within.contains path
          let kept (scope round state : String) : String :=
            s!"{around.author}.kept {path} {indices} {scope} {round} {state}"
          -- In a round the items of what the loop reads stand before the scope around it.
          let scopeIn := if over.isEmpty then "scope.1" else
            s!"((itemsOf scope.1 {over} {index}).reverse ++ scope.1)"
          let body : Around := {
            path, here := inner, nodes := s!"(bodyAt {around.nodes} {place})"
            loops := around.loops ++ [entered]
            after := fun held => kept entered.outer s!"({index} + 1)"
              s!"((valuesAt {held}.1 {results}).getD [], {held}.2)"
            author := if chosen then s!"(within {entered.outer})" else around.author
            within := chosen || around.within, largest := around.largest }
          let drawn := ((rulingsOf protocol within site body 0 nodes).run' []).1.any (·.drawn)
          let (terms, asked) ← rulingsOf protocol within site
            (if drawn then { body with largest := "each" } else body) 0 nodes
          let long := around.names true
          let author := if chosen then "(within scope)" else around.author
          let atEnd := put (body.after "held") entered.outer "scope"
          let steps : Asked := {
            name := s!"{name}_step"
            type := around.bind true false s!"∀ (scope : Scope I Unit) ({
              index} : Nat) (state : Scope I Unit), {entered.bound} → beforeAll {site} {author} {
              path} 0 {body.nodes} {listed (inner.indices.map (·.text))} (fun held => {
              atEnd}) (state.1.reverse ++ {scopeIn}, state.2) → {kept "scope" index "state"}"
            always := ignoring long 5 "trivial" }
          let leaves : Asked := {
            name := s!"{name}_gives"
            type := around.bind true false <| "∀ (scope last : Scope I Unit) " ++
              s!"(fields : List (Val I.carrier)), {
                after "(.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2)"} → {
                kept "scope" count.argument "last"}"
            always := ignoring long 4 "trivial" }
          let term := s!"rfl (sized_tidy rfl) (fun {entered.outer} {index} {entered.below} => {
            listTerm terms}) {called steps.name long} {called leaves.name long}"
          if !drawn then
            let law := if chosen then ".loopWithin within" else ".loop"
            return ({ term := s!"{law} {term}" }, asked ++ [steps, leaves])
          -- Its bound is that of a round as many times as there are rounds.
          else if around.largest = "largest" && around.loops.isEmpty then
            let author := if chosen then "within" else s!"(fun _ => {around.author})"
            let rounds : Asked := ⟨roundsName, roundsWithin count, nothing.text⟩
            return ({ term := s!"NodeOwed.within (NodeOwed.loopAdded {author} {term}) {roundsName}"
                      drawn }, asked ++ [steps, leaves, rounds])
          else
            let reason := wordless "a loop that starts at a coin stands in it in another loop"
            return ({ term := reason.text, drawn }, [])
        | _ => pure (refused "")
      | .send _ _ _ | .coin _ _ =>
        pure (refused "it says or draws something beside a call or a loop")
      | _ => pure (refused "")
    let (rulings, others) ← rulingsOf protocol within site around (place + 1) rest
    return (ruling :: rulings, asked ++ others)

/-- Whether a loop in a protocol reads a variable around it. -/
def Stop.withins : Stop → List (List Nat)
  | .call _ => []
  | .loop one inside =>
    (if one.reads.isEmpty then [] else [one.path]) ++ inside.flatMap Stop.withins

namespace Protocol

/-- The bounds of a rule, the largest error alone where no loop adds up the errors of its rounds. -/
def boundsOf (added : Bool) : String :=
  implicit (if added then ["each", "largest"] else ["largest"]) "ENNReal"

/-- **The laws at the nodes of a protocol**, what they leave open in the order in which it is asked,
and the loops whose invariants read what is around them. -/
def rulings (text : Text) (one : Protocol) : List Ruling × List Asked × List (List Nat) :=
  match one.linked.source.layout with
  | .error _ => ([], [], [])
  | .ok ⟨_, .mk nodes _⟩ =>
    let around : Around :=
      { here := one.here, nodes := s!"{one.name}.nodes", after := fun held => s!"after {held}" }
    let within := ((one.rule text).map (·.stops.flatMap Stop.withins)).getD []
    let site := s!"({one.name}.site answers{arguments one.naturals})"
    let ((terms, asked), _) :=
      (rulingsOf one within site around 0 nodes).run (distinct (one.stopNames nodes))
    let isLate (one : Asked) : Bool := one.name = roundsName
    (terms, asked.filter (!isLate ·) ++ asked.filter isLate, within)

/-! ## What has no rule -/

/-- Whether a loop among nodes reads a sequence that a group holds, from who holds each value in
scope. -/
def readsHeld (has : Nat → Bool) (scope : List Holders) : List LayoutNode → Bool
  | [] => false
  | .node step binds _ blocks :: rest =>
    let holders (position : Nat) : Holders := scope.getD position .everyone
    (match step, blocks with
      | .loop _ carried over _, [.mk nodes _] =>
        over.any (fun position => (holders position).heldBy has) ||
          readsHeld has
            ((carried.map (·.holders)).reverse ++ (over.map holders).reverse ++ scope) nodes
      | _, _ => false) || readsHeld has (binds.map (·.holders) ++ scope) rest

/-- Whether the law of the whole of a protocol takes its loops: it takes none that reads a sequence
which the verifiers hold. -/
def takesLoops (one : Protocol) : Bool :=
  match one.linked.source.layout with
  | .ok ⟨start, .mk nodes _⟩ =>
    !readsHeld one.linked.source.signature.verifiers.contains (start.map (·.holders)) nodes
  | .error _ => false

/-- Whether a protocol has steps alone, with no loop, no branch and no call: a round. -/
def isRound (one : Protocol) : Bool :=
  match one.linked.source.layout with
  | .error _ => false
  | .ok ⟨_, .mk nodes _⟩ => nodes.all fun
    | .node (.loop _ _ _ _) _ _ _ | .node (.branch ..) _ _ _ | .node (.invoke ..) _ _ _ => false
    | _ => true

/-- Why no caller takes the protocol, where none does. The law of the whole of a protocol takes no
loop over a sequence that the verifiers hold, and one that calls nothing is taken as a round. -/
def unlinked (one : Protocol) : Option String :=
  if !one.takesLoops then some "it has a loop over an array that the verifiers hold"
  else if one.calls.isEmpty && !one.isRound then some "it calls nothing and is no round"
  else none

/-- What stands in the place of a rule that is not printed. -/
def withoutRule (one : Protocol) (rule reason : String) : Declaration :=
  [s!"-- `{one.name}` has no {rule} here: {reason}."]

/-! ## The printed module -/

/-- How a proof reads values, and what an oracle answers there. -/
def reading : String :=
  "(decode I.carrier) (fixedAnswers (Val I.carrier) answers)"

/-- What a caller takes of the protocol, with this proof. -/
def calledTheorem (one : Protocol) (proof : String) : Declaration :=
  [doc s!"What a caller takes of `{one.name}`.",
    s!"theorem {one.name}.called (sizes : List Nat) (long : sizes.length = {
      one.naturals.length}) (claim : Val I.carrier × Unit) :",
    s!"    Callee {reading} {one.name}.exported sizes claim :=", s!"  {proof}"]

/-- That the protocol starts at no coin, with the lines of a proof. -/
def hearsTheorem (one : Protocol) (proof : List String) : Declaration :=
  [doc s!"`{one.name}` starts at no coin.",
    s!"theorem {one.name}.hears (sizes : List Nat) (long : sizes.length = {
      one.naturals.length}) (claim : Val I.carrier × Unit) :",
    s!"    (({one.name}.exported.detailedAt I {reading} sizes).hearing claim).atCoin = false :="] ++
    proof

/-- What is printed of a round. -/
def roundModule (one : Protocol) : List Declaration :=
  let name := one.name
  let isRound := s!"theorem {name}.plain : Demonstrandum.Source.Round.isPlain {
    name}.linked = true := by decide +kernel"
  let heard := s!"theorem {name}.heard : opensHeard (Demonstrandum.Source.Round.publicView {
    name}.linked).body.steps = true := by decide +kernel"
  let called := one.calledTheorem s!".of_callableAt (Round.callableAt_of_plain {
    name}.exported long {name}.plain (decode I.carrier) _ claim)"
  if one.opening.atCoin then [[isRound], called] else
    [[isRound], [heard], called, one.hearsTheorem
      [s!"  hears_of_plain (exported := {name}.exported) {name}.plain {name}.heard long claim"]]

/-- A term of `.cons` from its items. -/
def consed (items : List String) : String :=
  items.foldr (init := ".nil") fun item rest =>
    s!".cons {item} {if rest = ".nil" then rest else s!"({rest})"}"

/-- **The rule at the nodes of a protocol** that calls others. -/
def nodesSound (text : Text) (one : Protocol) : Declaration :=
  let name := one.name
  let (terms, asked, within) := one.rulings text
  let chosen := if within.isEmpty then "" else " {within : Scope I Unit → Given I Unit}"
  [doc <| s!"**`{name}` from the rules at its nodes**: what is left to the author are the " ++
      "evidence of what is called and the steps from one relation to the one before it.",
    s!"theorem {name}.nodes_sound{binder one.naturals "Nat"} \{author : Given I Unit}{chosen}{
      boundsOf (asked.any (·.name = roundsName))} \{after : Scope I Unit → Prop}"] ++
    asked.map (fun one => s!"    ({one.name} : {one.type})") ++
    ["    :", s!"    {if terms.any (·.drawn) then "NodesOwed" else "NodesSound"} ({
        name}.site answers{arguments one.naturals}) ({
        name}.children answers) author largest [] 0 {name}.nodes [] after :=",
      s!"  {listTerm terms}"]

/-- That a protocol which calls others starts at no coin, from the rule at its nodes where every
relation is true. -/
def nodesHear (text : Text) (one : Protocol) : Declaration :=
  let name := one.name
  let sizes := listed one.naturals
  let applied := arguments one.naturals
  let (_, asked, within) := one.rulings text
  let trivial := "⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩"
  let chosen := if within.isEmpty then "" else s!" (within := fun _ => {trivial})"
  one.hearsTheorem [
    "  match sizes, long with",
    s!"  | {sizes}, _ => (Exported.detailedAt_atCoin (decode I.carrier) answers {
      name}.exported {sizes} ({name}.inside answers{applied}) claim.1).trans",
    s!"    (({name}.nodes_sound answers{applied} (author := {trivial}){
      chosen} (largest := 0) (after := fun _ => True) {
      " ".intercalate (asked.map fun one => s!"({one.always})")}).2 _)"]

/-- What is printed of a protocol that calls others: what a caller takes of it, and the rule at its
nodes, or why there is none. -/
def nodesModule (text : Text) (unruled : Option String) (one : Protocol) (results : List Nat) :
    List Declaration :=
  let name := one.name
  let sizes := listed one.naturals
  let naturals := binder one.naturals "Nat"
  let applied := arguments one.naturals
  let names := one.calls.map (·.name)
  let links := consed (names.map fun _ => "⟨rfl, rfl⟩")
  let taken := consed (names.map fun name => s!"({name}.called answers)")
  let roles := one.linked.source.signature.roles.length
  let named : List Declaration := [
    [s!"abbrev {name}.nodes : List LayoutNode := {name}.linked.source.nodes"],
    [s!"def {name}.calls : List (Exported v × List Nat) := {
      listed (names.map fun name => s!"({name}.exported, [])")}"],
    [s!"abbrev {name}.children : Children I (Val I.carrier) Unit := childrenOf {reading} {
      name}.calls"],
    [s!"abbrev {name}.site{naturals} : Site I (Val I.carrier) (Val I.carrier) Unit := siteOf I {
      reading} {name}.linked {sizes}"]]
  let calls (table : String) : String := s!"{name}.calls (v := {table})"
  let link : List Declaration := [
    [doc s!"What `{name}` takes of what it calls.",
      s!"theorem {name}.callees : Callees (decode I.carrier) answers {name}.calls := {taken}"],
    [s!"theorem {name}.accepted : acceptsLinked ({calls "v"}) {
      name}.linked = true := (acceptsLinked_congr (one := {calls "v"}) (other := {
      calls (Algebra.named "vocabulary")}) rfl {name}.linked).trans (by decide +kernel)"],
    one.calledTheorem s!"Whole.callee_quiet (decode I.carrier) answers (exported := {
      name}.exported) long rfl ({links}) ({name}.callees answers) {name}.accepted claim",
    [doc s!"The root link of `{name}`: its interaction is inside the whole of its nodes.",
      s!"theorem {name}.inside{naturals} :",
      s!"    ({name}.exported.interaction I (decode I.carrier) answers {
        sizes}).Inside (Whole.plain (meaningAll ({name}.site answers{applied}) ({
        name}.children answers) {name}.nodes []) {roles} {results.headD 0}) :=",
      s!"  Whole.inside_accepted (decode I.carrier) answers (exported := {
        name}.exported) (given := {sizes}) rfl rfl ({links}) ({name}.callees answers) {
        name}.accepted"]]
  named ++ link ++
    match unruled with
    | some reason => [one.withoutRule "rule" reason]
    | none =>
      [["section"], ["variable [∀ type, SampleableType (CoinOf I type)]"], one.nodesSound text] ++
        (if one.opening.atCoin then [] else [one.nodesHear text]) ++ [["end"]]

/-- The heading of what is printed of a protocol. -/
def heading (one : Protocol) : Declaration :=
  [s!"/-! ## `{one.name}` -/"]

end Protocol

namespace Text

/-- The protocols of a text of which a part is left out, each with why: for a reason of its own, or
since it calls one of them. A protocol stands behind those that it calls. -/
def leftOut (text : Text) (own : Protocol → Option String) : List (String × String) :=
  text.protocols.foldl (init := []) fun out one =>
    let reason := own one <|> one.calls.findSome? fun called =>
      (out.lookup called.name).map fun _ => s!"it calls `{called.name}`"
    out ++ (reason.map (one.name, ·)).toList

/-- The protocols that no caller takes. -/
def unlinked (text : Text) : List (String × String) :=
  text.leftOut Protocol.unlinked

/-- The protocols that have no rule of soundness. -/
def unruled (text : Text) : List (String × String) :=
  text.leftOut fun one => one.unlinked <|>
    if one.calls.isEmpty then none else lacking (one.nodesSound text)

/-- What each protocol of a text has as one that is called, and, where it calls others, the rule at
its nodes. -/
def nodes (text : Text) : List Declaration :=
  let unlinked := text.unlinked
  let unruled := text.unruled
  text.protocols.flatMap fun one =>
    [one.heading, [s!"def {one.name}.exported : Exported v := ⟨{
        one.name}.linked, .of_holds Declared.holds (by decide +kernel)⟩"]] ++
      match unlinked.lookup one.name, one.linked.source.layout with
      | some reason, _ => [one.withoutRule "rule" reason]
      | none, .error _ => [[nothing.text]]
      | none, .ok ⟨_, .mk _ results⟩ =>
        if one.calls.isEmpty then one.roundModule
        else one.nodesModule text (unruled.lookup one.name) results

end Text

end

end Quod.Cli.Rules
