module

public import Quod.Cli.Rules.Node

/-!
# The rule of a protocol

`P.sound` is evidence of a protocol, at relations of a claim and of an output, from the evidence of
what it calls. For it an author gives a relation of the claim of each call (`valid`) and of each
loop an invariant (`kept`), and what is left to prove is of mathematics alone: `P.sound` has no word
of a position, of a scope or of a step.

Between it and the laws of the nodes stand three declarations. `P.given` puts the relations of the
author where the laws ask for them; `P.nodes_given` gives what the laws leave open (`Asked`), from
the premises of `P.sound`; and `P.start` is what stands before the first node.

A round calls nothing. Its rule takes what an author says of a round, and one with a single coin has
beside it a rule from a count of the coins that pass (`P.sound_few`).
-/

namespace Quod.Cli.Rules

open Quod.Datum

public section

variable [algebra : Algebra]

/-! ## The relations of an author -/

/-- A name of a relation, of a premise or of a value, with its type. -/
abbrev Typed :=
  String × String

/-- The type of a relation of variables around a loop, of rounds, of variables, and of values. -/
def relationType (around : List Variable) (rounds : List String) (reads : List Variable)
    (values : List String) : String :=
  let types (all : List Variable) := all.map fun one => one.here.beforeArrow one.type
  " → ".intercalate
    (types around ++ rounds.map (s!"({·} : Nat)") ++ types reads ++ values ++ ["Prop"])

/-- The relations of an author at a stop. -/
def relationsOf : Stop → List Typed
  | .call one =>
    match one.own with
    | none => []
    | some name => [(name, relationType (one.reads.filter (·.isOuter)) (one.rounds.map (·.1))
        (one.reads.filter (!·.isOuter)) [one.here.beforeArrow one.claim])]
  | .loop one inside =>
    let inner := one.here.between one.count (word one.index)
    (one.kept, relationType [] (one.rounds.map (·.1)) one.reads
      (s!"({one.index} : Nat)" :: one.held.map fun (_, type) => inner.beforeArrow type)) ::
        inside.flatMap relationsOf

/-- A name in a binder before some text. It has its type, which is `said` in words of Lean, where it
stands for one number and where the text computes with values of the unit: Lean does so only where a
type says that they are some. -/
def binderOf (name said : String) (type : Ty) (text : String) : String :=
  match type with
  | .primitive _ | .nat => (ofType name said).text
  | _ => if operates text then (ofType name said).text else name

/-- A relation as a function of a name. -/
def functionAt (name : String) (type : Ty) (here : Here) (relation : Phrase) : Phrase :=
  let taken := under [name] relation
  let head := s!"fun {name} =>"
  if taken.text.startsWith head then
    let binder := binderOf name (here.valueType type).text type relation.text
    { taken with text := s!"fun {binder} =>{taken.text.drop head.length}" }
  else taken

/-- A relation at the value that stands at a position of a scope, whose name it has. -/
def heldAt (scope : String) (position : Nat) (type : Phrase) (relation : Phrase) : Phrase :=
  ⟨s!"HeldAt {scope}.1 {position} {type.argument} {relation.text}", .free⟩

/-- A relation at the values of variables that stand in scopes. -/
def whereHeld (reads : List Variable) (relation : Phrase) : Phrase :=
  reads.foldr (init := relation) fun one rest =>
    let name := if !uses rest.text one.name then "_" else
      binderOf one.name (one.here.valueType one.type).text one.type rest.text
    heldAt one.scope one.position (one.here.ground one.type)
      ⟨s!"fun {name} => {rest.text}", .free⟩

/-- What an author gives at the nodes, by what the laws ask for: the invariants of loops, the
relations of claims and those of outputs. -/
structure Cases where
  kept : List String := []
  valid : List String := []
  holds : List String := []

/-- The case of a path and of the rounds there. A round that the relation has no use of is a
blank. -/
def caseAt (path : List Nat) (here : Here) (relation : String) : String :=
  let rounds := here.indices.map fun one =>
    if one.rank = .word then orBlank relation one.text else "_"
  s!"    | {path}, {listed rounds} => {relation}"

/-- What an author gives at a stop. -/
def casesOf : Stop → Cases
  | .call one =>
    let read (type : Ty) (relation : Phrase) : String :=
      caseAt one.path one.here (whereHeld one.reads ⟨s!"Round.reads I {
        (one.here.ground type).argument} {relation.argument} value.1 ()", .application⟩).text
    { valid := [read one.claim one.valid]
      holds := [read one.output (functionAt one.made one.output one.here one.after.relation)] }
  | .loop one inside =>
    let inner := one.here.between one.count (word "round")
    let last := one.keptAt (word "round") one.states
    let body := (one.held.zip one.states).foldr (init := last) fun ((place, type), name) rest =>
      heldAt "held" place (inner.ground type) (word (under [name] rest).argument)
    let whole := s!"held.1.length = {one.carried} → {(whereHeld one.reads body).text}"
    let others := inside.map casesOf
    { kept := caseAt one.path one.here whole :: others.flatMap (·.kept)
      valid := others.flatMap (·.valid), holds := others.flatMap (·.holds) }

/-! ## The premises -/

/-- Whether a stop starts at a coin: it calls what starts at one, or is a loop with such a call. -/
def Stop.drawn : Stop → Bool
  | .call one => one.drawn
  | .loop _ inside => inside.any Stop.drawn

/-- For all rounds of the loops around. -/
def forRounds (rounds : Rounds) : String :=
  String.join (rounds.map fun (index, count) => s!"∀ {index}, {index} < {count.text} → ")

/-- The premises of the rule at a stop: the evidence of what is called, and of a loop the steps
between its invariant and the relations of its body and after it. In a loop that starts at a coin
the bound is that of a round. -/
def premisesOf (largest : String) : Stop → List Typed
  | .call one =>
    let names (outer : Bool) := (one.reads.filter (·.isOuter = outer)).map (·.name)
    [(one.name, forAll (names true) ++ forRounds one.rounds ++ forAll (names false) ++
      s!"{one.callee}.Evidence answers{arguments (one.sizes.map (·.argument))} {
        one.valid.argument} {(under [one.made] one.after.relation).argument} {largest}")]
  | .loop one inside =>
    let largest := if inside.any Stop.drawn then "each" else largest
    let around := forRounds one.rounds
    let reads := one.reads.map (·.name)
    let from_ (owes : Owes) := if owes.parts.isEmpty then "" else s!"{owes.relation.text} → "
    let step := (s!"{one.name}_step", s!"{around}{forAll reads}∀ {one.index}, {
      one.index} < {one.count.text} → {forAll one.states}{from_ one.before}{
      (one.keptAt (word one.index) one.states).text}")
    let gives := (s!"{one.name}_gives", s!"{around}{forAll (reads ++ one.lasts)}{
      from_ one.after}{(one.keptAt one.count one.lasts).text}")
    inside.flatMap (premisesOf largest) ++ (if one.same then [] else [step]) ++
      (if one.ended then [] else [gives])

/-! ## The proofs of what the laws leave open -/

/-- Names, each with where its value stands. -/
def withHere (names : List String) : List String :=
  names.flatMap fun name => [name, s!"here_{name}"]

/-- The names that a law gives for the loops around. -/
def enclosing (rounds : Rounds) : List Enclosing :=
  rounds.zipIdx.map fun ((index, _), depth) =>
    ⟨atDepth "outer" depth, index, atDepth "below" depth, ""⟩

/-- The terms for what the laws leave open at a stop, in their order. `within` are the paths of the
loops whose invariants read what is around them: in these a law gives the scopes around too. -/
def termsOf (within : List (List Nat)) : Stop → List String
  | .call one =>
    let outer := (one.reads.filter (·.isOuter)).map (·.name)
    let inner := (one.reads.filter (!·.isOuter)).map (·.name)
    let around := enclosing one.rounds
    let rounds := around.flatMap fun one => [one.index, one.below]
    let short := if within.any (·.isSuffixOf one.path) then
        around.flatMap fun one => [one.outer, one.index, one.below] else rounds
    let long := around.flatMap fun one => [one.outer, one.index, one.below]
    let evidence := called one.name (outer ++ rounds ++ inner)
    let atReads (law more last : String) : String :=
      one.reads.foldr (init := last) fun read rest =>
        s!"{law} {read.scope}.1 {read.position}{more} fun {orBlank rest read.name} => {rest}"
    let steps := functionOf [one.made, "same"] (one.first ++ one.after.lines) one.after.proof.text
    [functionOf (short ++ ["scope"]) [] (atReads "exportHeldAt" "" s!"{evidence}.called"),
      functionOf (short ++ ["scope", "value", "steps"]) []
        (atReads "exportHeldAt_le" " _ value steps" s!"{evidence}.called_le value steps"),
      functionOf (long ++ ["scope", "_", "packet", "_", "related"] ++
        withHere (one.reads.map (·.name))) [] s!"reads_of {steps}"]
  | .loop one inside =>
    let around := enclosing one.rounds
    let marks := around.flatMap fun one => [one.outer, one.index, one.below]
    let rounds := around.flatMap fun one => [one.index, one.below]
    let reads := one.reads.map (·.name)
    let below := atDepth "below" around.length
    let given (premise : String) (names : List String) (owes : Owes) : String :=
      " ".intercalate (s!"{one.name}_{premise}" :: rounds ++ names ++
        if owes.parts.isEmpty then [] else [owes.proof.argument])
    let step := if one.same then one.before.proof.text else
      given "step" (reads ++ [one.index, below] ++ one.states) one.before
    let leave := if one.ended then one.after.proof.text else
      given "gives" (reads ++ one.lasts) one.after
    inside.flatMap (termsOf within) ++
      [functionOf (marks ++ ["_", one.index, "_", below, "related", "long"] ++
          withHere (reads ++ one.states)) (one.first ++ one.before.lines) step,
        functionOf (marks ++ ["_", "_", "_", "related", "long"] ++ withHere (reads ++ one.lasts))
          (one.second ++ one.after.lines) leave]

/-! ## What a theorem has a use of -/

/-- Whether the fact of a step holds in every interpretation: the step puts values together or takes
one apart. -/
def Taken.free (one : Taken) : Bool :=
  match one.step with
  | .shared (.compute _ value) => (structureProof value).isSome
  | _ => false

/-- Whether a text has the fact of a step in it that reads what the unit means. -/
def Protocol.readsMeaning (one : Protocol) (text : String) : Bool :=
  one.taken.any fun step => !step.free && mentions text (step.title one.name)

/-- The assumptions that a theorem has no use of, by its text and that of what its statement
names. -/
def Protocol.unread (one : Protocol) (text named : String) (drawn : Bool) : List Assumption :=
  let lawful := one.readsMeaning text
  let declared := lawful ||
    [".children", ".exported", ".Evidence"].any fun part => text.contains part
  (if declared then [] else [.declared]) ++
    (if lawful then [] else Assumption.classedBut (computedBy (text ++ named)) ++ [.lawful]) ++
    (if drawn then [] else [.drawn])

namespace Protocol

/-! ## A protocol that calls others -/

/-- A part of what an author gives: by cases, or true everywhere. -/
def givenPart (name : String) (binders cases : List String) : List String :=
  if cases.isEmpty then
    [s!"  {name} {" ".intercalate ("path" :: "indices" :: binders |>.map fun _ => "_")} := True"]
  else
    let text := " ".intercalate cases
    [s!"  {name} path indices {
      " ".intercalate (binders.map (orBlank text))} := match path, indices with"] ++
      cases ++ ["    | _, _ => True"]

/-- The rule of a protocol that calls others, with what stands between it and the laws of its
nodes. -/
def soundFromCalls (one : Protocol) (rule : Rule) : List Declaration :=
  let name := one.name
  let here := one.here
  let source := one.linked.source.signature
  let naturals := binder one.naturals "Nat"
  let applied := arguments one.naturals
  let relations := rule.stops.flatMap relationsOf ++
    if rule.ended.text = "ended" then [("ended", s!"{here.beforeArrow source.output} → Prop")]
    else []
  let rounds : List Typed := rule.stops.filterMap fun
    | .call _ => none
    | .loop loop inside =>
      if (Stop.loop loop inside).drawn then some (roundsName, roundsWithin loop.count) else none
  let premises := rule.stops.flatMap (premisesOf "largest") ++ rounds
  let asked := premises.map fun (title, type) => s!"    ({title} : {type})"
  let bounds := boundsOf !rounds.isEmpty
  let related := String.join (relations.map fun (title, type) => implicit [title] type)
  -- What the author gives.
  let cases := rule.stops.map casesOf
  let fields := givenPart "kept" ["scope", "round", "held"] (cases.flatMap (·.kept)) ++
    givenPart "valid" ["scope", "value"] (cases.flatMap (·.valid)) ++
    givenPart "holds" ["scope", "value"] (cases.flatMap (·.holds))
  let text := " ".intercalate fields
  let loops := rule.stops.flatMap Stop.withins
  let within := !loops.isEmpty
  let used := one.naturals.filter (uses text)
  let taken := relations.filter fun (title, _) => uses text title
  let given := apply s!"{name}.given" ((used ++ taken.map (·.1)).map word)
  let author : Phrase := if within then ⟨s!"{given.text} ([], ())", .application⟩ else given
  let givenPart : Declaration := [doc s!"What an author gives at the nodes of `{name}`.",
    s!"def {name}.given{binder used "Nat"}{
      String.join (taken.map fun (title, type) => binder [title] type)}{
      if within then binder ["outer"] "Scope I Unit" else ""} : Given I Unit where"] ++ fields
  -- The theorems, each without the premises that it has no use of.
  let leaving (head rest : List String) (drawn : Bool) : Declaration :=
    leavingOut (one.unread (" ".intercalate (head ++ rest)) text drawn) ++ head ++ rest
  let site := s!"({name}.site answers{applied})"
  let after := s!"(fun scope => ∃ output, scope.1[{
    rule.outputAt}]? = some output ∧ Round.reads I {(here.ground source.output).argument} {
    rule.ended.argument} output ())"
  let drawn := rule.stops.any Stop.drawn
  let largest := if rounds.isEmpty then "(largest := largest)"
    else "(each := each) (largest := largest)"
  let nodes := leaving
    [doc <| s!"The nodes of `{name}` at the relations of an author, from the evidence of what " ++
        "is called.",
      s!"theorem {name}.nodes_given{naturals}{bounds}{related}"]
    (asked ++ [s!"    : {if drawn then "NodesOwed" else "NodesSound"} {site} ({
        name}.children answers) {author.argument} largest [] 0 {name}.nodes [] {after} :=",
      s!"  {name}.nodes_sound answers{applied} (author := {author.text}){
        if within then s!" (within := {given.text})" else ""} {largest}"] ++
      (rule.stops.flatMap (termsOf loops)).map (s!"    ({·})") ++ rounds.map (s!"    {·.1}")) true
  let before := rule.before
  let steps := needed before.lines before.proof.text
  let proof := " ".intercalate (steps.map (·.text) ++ [before.proof.text])
  let witnesses := (List.range rule.claimAt).filter fun position =>
    uses proof s!"at_witness{position}"
  let started := String.join ((relations.filter fun (title, _) =>
    uses text title || uses before.relation.text title).map fun (title, type) =>
      implicit [title] type)
  let start := leaving
    [doc s!"What stands before the first node of `{name}`, of its claim.",
      s!"theorem {name}.start{naturals}{started} \{after : Scope I Unit → Prop} {
        "{scope : Scope I Unit}"}{implicit ["claim"] (here.valueType source.claim).text}"]
    ([s!"    (related : beforeAll {site} {author.argument} [] 0 {name}.nodes [] after scope)"] ++
      witnesses.map (fun position => s!"    \{witness{position} : Val I.carrier} (at_witness{
        position} : scope.1[{position}]? = some witness{position})") ++
      [s!"    (at_claim : scope.1[{rule.claimAt}]? = some ({
          here.encoded source.claim "claim"})) :",
        s!"    {before.relation.text} :="] ++
      steps.map (s!"  {·.text}") ++ [s!"  {before.proof.text}"]) false
  let sound : Declaration := [doc s!"**`{name}` from the evidence of what it calls.**",
      s!"noncomputable def {name}.sound{naturals}{bounds}{related}"] ++ asked ++
    [s!"    : {name}.Evidence answers{applied} {(under ["claim"] before.relation).argument} {
        rule.ended.argument} largest :=",
      s!"  .ofNodes ({name}.inside answers{applied}) ({name}.nodes_given answers{applied}{
        arguments (premises.map (·.1))}){if drawn then "" else ".1"} fun _ related => {
        name}.start answers{applied} related{arguments (witnesses.map fun _ => "rfl")} rfl"]
  [givenPart, nodes, start, sound]

/-! ## A round -/

/-- What a decision asks for in turn and what it gives, where it has no loop and calls no
protocol. -/
def straight (calls : List Filler) (here : Here) (values : List Known) :
    List Statement → Nat → Option (List Phrase × Known)
  | [], last => some ([], values.getD last .none)
  | .compute _ value :: rest, last =>
    straight calls here (expression here values value :: values) rest last
  | .call _ slot sizes arguments :: rest, last =>
    match calls.getD slot default with
    | .function one =>
      let given := sizes.map here.size ++
        arguments.map fun position => (values.getD position .none).phrase
      straight calls here (.term (apply (one.atTypes .meant) given) :: values) rest last
    | _ => none
  | .branch _ .boolean position _ :: rest, last => do
    let (asked, value) ← straight calls here (.tuple [] :: values) rest last
    return ((values.getD position .none).phrase :: asked, value)
  | _ :: _, _ => none

/-- The rule of a round that draws one coin: an author counts, for a claim that is not valid, the
coins that pass its checks and give an output claim that holds. Where something is said after the
coin, these are the coins after which something can be said that does so. -/
def soundFromCount (text : Text) (one : Protocol) : Option Declaration := do
  let entries ← one.entries
  let (before, (_, coin) :: after) := entries.span (·.1) | none
  guard (after.all (·.1))
  let name := one.name
  let here := one.here
  let source := one.linked.source.signature
  let names := distinct (entries.map fun (said, _) => if said then "message" else "coin")
  let wire := Known.tuple ((entries.zip names).map fun ((_, type), name) =>
    .ofSized (word name) type)
  let (inner, last) := one.statements
  let (asked, output) ← straight (one.decisionCalls text) here
    [wire, .ofSized (word "claim") source.claim] inner last
  let holds : Phrase := apply "holds" [output.sized source.output]
  let passing := " ∧ ".intercalate (asked.map (·.holds.text) ++ [holds.text])
  let drawn := orUnused passing "coin"
  let naturals := binder one.naturals "Nat"
  let applied := arguments one.naturals
  let type (type : Ty) : String := (here.valueType type).text
  let binders (text : String) (messages : List ((Bool × Ty) × String)) : String :=
    String.join (messages.map fun ((_, one), name) => binder [orUnused text name] (type one))
  let messages := (entries.zip names).take before.length
  let answers := (entries.zip names).drop (before.length + 1)
  let event := if answers.isEmpty then passing else s!"∃{binders passing answers}, {passing}"
  let said := arguments (messages.map (·.2))
  let whatever := if messages.isEmpty then "" else
    if answers.isEmpty then "whatever is said, " else "whatever is said before the coin, "
  let passes := (List.range asked.length).map fun number =>
    if asked.length = 1 then "passes" else s!"passes{number + 1}"
  let gives := s!"({name}.gives I _{applied} claim {(tuple names).text})"
  let steps := passes.zipIdx.map fun (passed, place) =>
    s!"⏎have ⟨{passed}, gives⟩ := of_demand {if place = 0 then gives else "gives"} gave"
  let finished := s!"(of_finish {if passes.isEmpty then gives else "gives"} gave held :)"
  let parts := answers.map (·.2) ++ passes
  let last := if parts.isEmpty then s!"⏎{finished})"
    else s!"⏎⟨{", ".intercalate (parts ++ [finished])}⟩)"
  let relation (name : String) (type : Ty) : String :=
    implicit [name] s!"{here.beforeArrow type} → Prop"
  return [
    doc <| s!"**`{name}` from a count of its coins**: where the claim is not valid, {whatever}" ++
      if answers.isEmpty then
        "no more than `count` coins pass its checks and give an output claim that holds."
      else "there are no more than `count` coins after which something can be said that passes " ++
        "its checks and gives an output claim that holds.",
    s!"noncomputable def {name}.sound_few{naturals}{implicit ["count"] "Nat"}{
      relation "valid" source.claim}{relation "holds" source.output}",
    s!"    (few : ∀{binder ["claim"] (type source.claim)}{binders event messages}, " ++
      s!"¬ valid claim → \{{drawn} : {type coin} | {event}}.ncard ≤ count) :",
    s!"    {name}.Evidence answers{applied} valid holds ((count : ENNReal) / (Nat.card {
      (here.valueType coin).argument} : ENNReal)) :=",
    s!"  .ofFew {name}.plain rfl ({name}.claimType{applied}) ({name}.wireType{applied}) ({
      name}.outputType{applied}) rfl",
    s!"    fun claim{said} => ⟨chance_of_count rfl (fun coin {(tuple (answers.map (·.2))).text
      } ⟨_, gave, held⟩ =>{String.join steps}{last} (few claim{said}), fun _{
      String.join (answers.map fun _ => " _")} => trivial⟩"]

/-- The rule of a round, from what an author says of a round. -/
def soundRound (one : Protocol) : Declaration :=
  let name := one.name
  let source := one.linked.source.signature
  let applied := arguments one.naturals
  let relation (name : String) (type : Ty) : String :=
    implicit [name] s!"{one.here.beforeArrow type} → Prop"
  [doc s!"**`{name}` from an author's part of a round**: it calls nothing.",
    s!"noncomputable def {name}.sound{binder one.naturals "Nat"}{relation "valid" source.claim}{
      relation "holds" source.output}{implicit ["largest"] "ENNReal"}",
    s!"    (argument : Round.Argument (.fixed answers) {name}.linked {
      listed one.naturals} (Round.along ({name}.claimType{applied}) valid) (Round.along ({
      name}.outputType{applied}) holds))",
    s!"    (within : Law.Within argument largest) : {name}.Evidence answers{
      applied} valid holds largest :=",
    s!"  .ofArgument {name}.plain rfl ({name}.claimType{applied}) ({name}.outputType{
      applied}) argument within"]

/-! ## The printed module -/

/-- Evidence of the protocol, at types as an author writes them. -/
def evidence (one : Protocol) : Declaration :=
  let source := one.linked.source.signature
  let relation (name : String) (type : Ty) : String :=
    binder [name] s!"{one.here.beforeArrow type} → Prop"
  [doc s!"Evidence of `{one.name}` at sizes, at types as an author writes them.",
    s!"abbrev {one.name}.Evidence{binder one.naturals "Nat"}{relation "valid" source.claim}{
      relation "holds" source.output} (largest : ENNReal) :=",
    s!"  Law.Evidence (I := I) answers {one.name}.exported {listed one.naturals} {
      (one.here.ground source.claim).argument} {
      (one.here.ground source.output).argument} valid holds largest"]

/-- The rule of a protocol: evidence of it, at relations that an author gives, from the evidence of
what it calls. -/
def soundness (text : Text) (one : Protocol) : List Declaration :=
  if one.calls.isEmpty then one.soundRound :: (one.soundFromCount text).toList
  else match one.rule text with
    | none => [[nothing.text]]
    | some rule =>
      let declarations := one.soundFromCalls rule
      match lacking declarations.flatten with
      | some reason => [one.withoutRule "rule" reason]
      | none => declarations

end Protocol

/-- What evidence of each protocol of a text is, and its rule, or why it has none. -/
def Text.soundness (text : Text) : List Declaration :=
  let unruled := text.unruled
  text.protocols.flatMap fun one =>
    [one.heading, one.evidence] ++
      match unruled.lookup one.name with
      | some reason => [one.withoutRule "rule" reason]
      | none => one.soundness text

end

end Quod.Cli.Rules
