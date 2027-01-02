module

public import Quod.Cli.Rules.Completeness

/-!
# The records of a text

A record of a text is a protocol with a relation, a deployment and goals. Of one that is over the
line and the unit of its code is printed how a reader has it (`Recorded.stated`: the types of a
claim and of a witness, and the bound of its goal of soundness); what an author gives for each goal,
at sizes and for a relation in a reader's words (`Recorded.sound`, `Recorded.complete`); and the
statements that are published, in full, from what the author gives by fixed names
(`Recorded.published`).

What is asked of an author is over the types of the unit at any numbers of the kind that its entry
says (`Algebra.numbers`): over the residues of any prime, for one. What is published is at those of
the text. Such a number has the name that the library has for it, or that of its setting behind the
name of the record, and then it is written out once (`Recorded.unnamed`). The other settings of the
unit and the numbers of a bound are the text's. Of the bound only the number of values of a coin
that pass is read. Where a record or a goal is not of these forms, a comment says why (`Refused`).
-/

namespace Quod.Cli.Rules

open Quod.Datum Quod.Frontend

public section

variable [algebra : Algebra]

/-- What is read of a text, or a sentence that says why it is not. -/
abbrev Refused :=
  Except String

/-! ## The numbers of a goal -/

/-- A number. A prime that the library names stands by its name. -/
def valuePhrase (value : Nat) : Phrase :=
  ((algebra.primes.lookup value).map word).getD (number value)

/-- An expression over the naturals of a scheme. -/
def naturalPhrase (naturals : List Phrase) : NatExpr → Option Phrase
  | .literal value => some (valuePhrase value)
  | .parameter position => naturals[position]?
  | .index _ => none
  | .add one other => return (← naturalPhrase naturals one).plus (← naturalPhrase naturals other)
  | .sub one other => return (← naturalPhrase naturals one).minus (← naturalPhrase naturals other)
  | .mul one other => return (← naturalPhrase naturals one).times (← naturalPhrase naturals other)
  | .div one other => return (← naturalPhrase naturals one).over (← naturalPhrase naturals other)
  | .pow base exponent =>
    return (← naturalPhrase naturals base).power (← naturalPhrase naturals exponent)
  | .bitLength value => return apply "bitLength" [← naturalPhrase naturals value]

/-- The same as a number of a bound: a size by its name, and anything else said to be a natural. -/
def boundPhrase (naturals : List Phrase) : NatExpr → Option Phrase
  | .parameter position => naturals[position]?
  | value => return ofType (← naturalPhrase naturals value).text "Nat"

/-- The error of a goal over the queries of a budget. -/
def errorPhrase (naturals : List Phrase) : Error → Option Phrase
  | .ratio top (.literal 1) => boundPhrase naturals top
  | .ratio top bottom => return (← boundPhrase naturals top).over (← boundPhrase naturals bottom)
  | .count queries => some (apply s!"budget {keyOf queries}" [])
  | .add one other => return (← errorPhrase naturals one).plus (← errorPhrase naturals other)
  | .mul one other => return (← errorPhrase naturals one).times (← errorPhrase naturals other)
  | .advantage _ | .squareRoot _ => none

/-- The numbers that stand over a size in an error. -/
def countsOver (size : Nat) : Error → List NatExpr
  | .ratio top (.literal bottom) => if bottom = size then [top] else []
  | .add one other | .mul one other => countsOver size one ++ countsOver size other
  | _ => []

/-! ## Reading a record -/

/-- What a deployment over the line and the unit has: the bytes of a slot of the line, and the
numbers of the settings of the unit. -/
structure OverUnit where
  slot : Nat
  values : List Nat

/-- The unit and the line of a deployment that has nothing else. -/
def overUnit (choices : DeploymentChoices) : Option OverUnit :=
  match choices.carrier, choices.commitments, choices.uses with
  | .line _ transport, [], [one] =>
    match transport.arguments with
    | [slot] =>
      if one.unit = algebra.record.name &&
          one.arguments.length = algebra.record.settings.length then
        some ⟨slot, one.arguments⟩
      else none
    | _ => none
  | _, _, _ => none

namespace OverUnit

/-- The number of a setting. -/
def valueOf (over : OverUnit) (setting : Key) : Nat :=
  ((algebra.record.settings.zip over.values).lookup setting).getD 0

/-- The unit at the numbers over which an author proves. -/
def unit (over : OverUnit) : String :=
  (Algebra.unitAt (Algebra.numberAt over.values)).argument

/-- A setting over which an author proves that is a prime and has no name in the library. -/
def nameless (over : OverUnit) : Option Key :=
  (algebra.numbers.find? fun (setting, kind) =>
    kind = .prime && (algebra.primes.lookup (over.valueOf setting)).isNone).map (·.1)

end OverUnit

/-- A goal of soundness: its position, its bound, and the number that the bound has over the number
of values of a coin. -/
structure SoundGoal where
  position : Nat
  error : Phrase
  count : String

/-- That a goal of a scheme is not printed, and why. -/
def noStatement (one : SchemeDefinition) (goal : Goal Resolved) {Value : Type} (why : String) :
    Refused Value :=
  throw s!"The goal of {shown goal.property} of `{shown one.name}` has no statement here: {why}."

/-- What is read of the goal of a property, at its position, where the scheme states one. A text
states at most one. -/
def goalOf (one : SchemeDefinition) (property : Key) {Value : Type}
    (read : OverUnit → Goal Resolved → Nat → Refused Value) : Refused (Option Value) := do
  let some (goal, position) := one.goals.zipIdx.find? (·.1.property = property) | return none
  unless one.numbers.isEmpty do
    noStatement one goal "the record is over numbers that are measured"
  let some over := overUnit one.choices
    | noStatement one goal "the record is not over the line and one unit that code is over"
  read over goal position

/-- A goal of soundness whose bound has one number over the number of values of a coin. -/
def soundGoal (one : SchemeDefinition) (over : OverUnit) (goal : Goal Resolved) (position : Nat) :
    Refused SoundGoal := do
  let without {Value : Type} : String → Refused Value := noStatement one goal
  let naturals := one.naturals.map (word <| shown ·)
  let count ← match (countsOver (over.valueOf algebra.counted) goal.error).eraseDups with
    | [count] => pure count
    | [] => without "its bound has no number over the number of values of a coin"
    | _ => without "its bound has more than one number over the number of values of a coin"
  let said := match count with
    | .literal value => some (toString value)
    | count => (boundPhrase naturals count).map (·.argument)
  match said, errorPhrase naturals goal.error with
  | some count, some error => return { position, error, count }
  | _, _ => without "its bound is not of the arithmetic that is written here"

/-- A record whose relation and protocol are read here, with the types of a claim and of a witness
and the names of its sizes. -/
structure Recorded where
  name : String
  relation : Function
  protocol : Protocol
  claim : Ty
  witness : Ty
  sizes : List String
  /-- Its goal of soundness, where it states one, with the unit that it is over. -/
  soundness : Refused (Option (OverUnit × SoundGoal))
  /-- The same with the position of its goal of completeness. -/
  completeness : Refused (Option (OverUnit × Nat))

def Text.record (text : Text) (one : SchemeDefinition) : Refused Recorded := do
  if algebra.isTaken (shown one.name) then throw Text.wordTaken
  if let some reason := underscores (shown one.name) then throw reason
  if isOwn algebra.ownNames (shown one.related) then
    throw "the name of its relation is a word of the printed terms"
  let some relation := text.functions.find? (·.name = shown one.related)
    | throw "its relation has no typed code"
  let some protocol := text.protocols.find? (·.name = shown one.protocol)
    | throw "its protocol has no typed code"
  let types := relation.linked.signature.parameters
  return {
    name := shown one.name, relation, protocol
    sizes := renamed algebra.isVariable (one.naturals.map shown)
    claim := types.getD 0 .bool, witness := types.getD 1 .bool
    soundness := goalOf one Property.soundness fun over goal position =>
      return (over, ← soundGoal one over goal position)
    completeness := goalOf one Property.completeness fun over goal position => do
      let .ratio (.literal 0) (.literal 1) := goal.error
        | noStatement one goal "it allows an error"
      let [_] := protocol.speakers
        | noStatement one goal s!"not one role of `{protocol.name}` speaks, and a record knows {
            "one witness"}"
      return (over, position) }

namespace Recorded

/-! ## Types and relations of a record -/

/-- The sizes of the record over some types of the unit. -/
def here (record : Recorded) (elements : Elements) : Here :=
  { elements, naturals := record.sizes.map word }

/-- The types at the numbers over which an author proves. -/
def atNumbers : Elements :=
  .atNumbers (Algebra.numberAt [])

/-- The sizes that a text has a use of. -/
def used (record : Recorded) (text : String) : List String :=
  record.sizes.filter (uses text)

/-- A type of the record by the name that it has there, with the sizes that it has a use of. -/
def named (record : Recorded) (title : String) (type : Ty) : Phrase :=
  apply s!"{record.name}.{title}"
    ((record.used ((record.here .meant).ground type).text).map word)

/-- The definition of that name. -/
def typeNamed (record : Recorded) (title : String) (type : Ty) : Declaration :=
  let ground := ((record.here .meant).ground type).text
  [doc s!"The type of a {title} of `{record.name}`.",
    s!"abbrev {record.name}.{title}{binder (record.used ground) "Nat"} : GroundTy :=",
    s!"  {ground}"]

/-- That the relation of the text holds of a claim and of what is known. -/
def related (record : Recorded) (elements : Elements) : String :=
  let relation := s!"{record.relation.name}{elements.named record.relation.letters}"
  (apply relation (record.sizes.map word ++
    [unsized (word "claim") record.claim, unsized (word "known") record.witness])).holds.text

/-- The unit that the record is over, where a goal of it has a statement here. -/
def over (record : Recorded) : Option OverUnit :=
  match record.soundness, record.completeness with
  | .ok (some (over, _)), _ | _, .ok (some (over, _)) => some over
  | _, _ => none

/-- **The numbers of the text over which its goals are published and for which the library has no
name**, each with its setting. Where a prime has none, nothing is published. -/
def unnamed (record : Recorded) : List (Key × Nat) :=
  match record.over with
  | none => []
  | some over => if over.nameless.isSome then [] else
    (algebra.numbers.map fun (setting, _) => (setting, over.valueOf setting)).filter fun one =>
      (algebra.primes.lookup one.2).isNone

/-- The name of such a number. -/
def numberNamed (record : Recorded) (setting : Key) : String :=
  s!"{record.name}.{Algebra.nameOf setting}"

/-- What an author gives is over the types of the unit at numbers, at sizes, for a relation in a
reader's words. `more` is what else it is over. -/
def binders (record : Recorded) (binder : List String → String → String) (prime : String)
    (more : List Typed) : String :=
  let here := record.here atNumbers
  let relation := s!"{here.beforeArrow record.claim} → {here.beforeArrow record.witness} → Prop"
  let apart := (("relation", relation) :: more).map fun (name, type) =>
    ((binder [name] type).drop 1).toString
  s!"{Algebra.numbersBinder binder prime}{binder record.sizes "Nat"}⏎" ++ "⏎".intercalate apart

/-- What an author gives by a name, at numbers, at sizes and for a relation. -/
def gives (record : Recorded) (title : String) (more : List Typed) : String :=
  s!"{record.name}.{title}{arguments (Algebra.numberNames ++ record.sizes)} relation{
    arguments (more.map (·.1))}"

/-- What the library asks of the record over the unit, by its name there. `bound` stands after the
relation. -/
def asks (record : Recorded) (title : String) (over : OverUnit) (bound : String) : String :=
  s!"OverLine.{title} {record.name}.scheme {over.slot} {over.unit} {
    listed record.sizes} (claim := {(record.named "claim" record.claim).text}) (witness := {
    (record.named "witness" record.witness).text}) relation{bound}"

/-- That what an author gives for a property is what the library asks for it. -/
def given (record : Recorded) (property : String) (over : OverUnit) (more : List Typed)
    (bound : String) (rest : List String) : Declaration :=
  [doc "It is what a record is asked.",
    s!"noncomputable def {record.name}.{property}.given{record.binders implicit "prime : " more}⏎{
      ""}(author : {record.gives property more}) :",
    s!"    {record.asks property over bound} where",
    s!"  toOverUnit := {record.name}.overUnit author.toSays"] ++ rest

/-- What an author says of the record for either goal: that the relation in a reader's words is what
the text says, over the unit that the text uses; and that the record is one of the library's over
the line and one unit. -/
def says (record : Recorded) (over : OverUnit) : List Declaration :=
  let name := record.name
  let here := record.here atNumbers
  [[doc <| s!"**What an author says of the record `{name}`** at sizes, over {
        algebra.words.atNumbers}: that a relation in a reader's words is what the text says.",
      s!"structure {name}.Says{record.binders binder "" []} : Prop where",
      s!"  same : ∀{binder ["claim"] (here.valueType record.claim).text}{
        binder ["known"] (here.valueType record.witness).text},⏎{
        record.related atNumbers} ↔⏎  relation claim known",
      "  /-- The text uses the unit at these numbers. -/",
      s!"  over : OverLine.overUnit {name}.scheme {over.slot} {
        over.unit} = true := by decide +kernel"],
    [doc s!"The record `{name}` with the relation of an author.",
      s!"def {name}.overUnit{record.binders implicit "prime : " []}⏎(author : {
        record.gives "Says" []}) :",
      s!"    {record.asks "OverUnit" over ""} where",
      "  over := author.over", "  takes := (OverLine.parametersAt_tidy _ _).trans rfl",
      s!"  described := {record.protocol.name}.linked", "  last := rfl",
      s!"  computes together stated known :=⏎({name}.relates (OverLine.meant together){
        arguments record.sizes} stated known).trans (author.same stated known)"]]

/-! ## What is printed -/

/-- How a reader has the record: the types of a claim and of a witness, the numbers that have no
other name, and the bound of its goal of soundness. -/
def stated (record : Recorded) : List Declaration :=
  [record.typeNamed "claim" record.claim, record.typeNamed "witness" record.witness] ++
    (record.unnamed.map fun (setting, value) =>
      [doc s!"The `{Algebra.nameOf setting}` of `{record.name}`, as the text has it.",
        s!"abbrev {record.numberNamed setting} : Nat :=", s!"  {value}"]) ++
    match record.soundness with
    | .error _ | .ok none => []
    | .ok (some (_, goal)) =>
      let error := goal.error.text
      [[doc s!"The bound of the goal of soundness of `{record.name}`, as the text has it.",
        s!"noncomputable def {record.name}.bound{binder (record.used error) "Nat"}{
          binder [orBlank error "budget"] "Budget"} : ENNReal :=", s!"  {error}"]]

/-- What the relation of the record says of typed values. -/
def relatesTheorem (record : Recorded) : Declaration :=
  let here := record.here .meant
  [doc s!"**What the relation of `{record.name}` says of typed values**, wherever {
      algebra.words.unit} is.",
    s!"theorem {record.name}.relates{binder record.sizes "Nat"}{
      binder ["claim"] (here.valueType record.claim).text}{
      binder ["known"] (here.valueType record.witness).text} :",
    s!"    Demonstrandum.relates I {record.name}.relation {listed record.sizes} [encode I.carrier {
      (record.named "claim" record.claim).argument} claim, encode I.carrier {
      (record.named "witness" record.witness).argument} known] ↔",
    s!"      {record.related .meant} :=",
    s!"  OverLine.relates_of_means ({Algebra.named "means"} I (function := {
      record.relation.name}.typed) (program := {record.relation.name}.linked) (by decide +kernel) {
      listed record.sizes} rfl (claim, known, ()) {waysOf [false, false]}) ({
      record.relation.valuedSaid} I{arguments record.sizes} _ _)"]

/-- All interpretations where an author proves: those that have the unit, with what an author has of
its types, and with `more`. -/
def whereMeant (more : String) : String :=
  s!"∀ \{v : Vocabulary} {Assumption.declared.text} \{I : Interpretation v} {
    Elements.meant.assumptions (isGiven := true)} {Assumption.lawful.text}{more} {
    Assumption.drawn.text} (answers : QueryImpl (Asks I) Id)"

/-- What an author gives for the soundness of the record: evidence of its protocol for the claims
that have a witness. -/
def sound (record : Recorded) : List Declaration :=
  let name := record.name
  let protocol := record.protocol
  record.relatesTheorem :: ((record.over.map record.says).getD []) ++
    match record.soundness with
    | .error reason => [[s!"-- {reason}"]]
    | .ok none => []
    | .ok (some (over, _)) =>
      let count : List Typed := [("count", "Nat")]
      let here := record.here .meant
      let related := record.related .meant
      let coin := (Elements.meant.type Algebra.coin).argument
      let (valid, held) := if isEmpty record.witness then
          (related, "⟨(), (author.same stated ()).mp related⟩")
        else (s!"∃ known : {(here.valueType record.witness).text}, {related}",
          "related.imp fun known holds => (author.same stated known).mp holds")
      let output := here.ground protocol.linked.source.signature.output
      let words := s!"**What an author gives for the soundness of `{name}`**: that the relation " ++
        s!"leaves some claim without a witness, and evidence of `{protocol.name}` wherever {
          algebra.words.unit} is, for the claims that the text relates, with a number of " ++
        s!"elements of the {Algebra.nameOf Algebra.coin} that pass at each coin."
      [[doc words, s!"structure {name}.Soundness{record.binders binder "" count}⏎extends {
            record.gives "Says" []} where",
          "  unrelated : ∃ claim, ∀ known, ¬ relation claim known",
          s!"  proof : {whereMeant s!" [Finite {coin}]"},⏎{protocol.name}.Evidence answers{
              arguments record.sizes} (fun claim => {valid})⏎  (fun _ => True) " ++
            s!"((count : ENNReal) / (Nat.card {coin} : ENNReal))"],
        record.given "Soundness" over count s!" (count / {Algebra.nameOf algebra.counted})"
          [s!"  output := {output.text}",
            "  proof together _ _ := ((author.proof (OverLine.noAnswers together)).change⏎" ++
              s!"(fun stated related => {held}) fun _ held => held).mono⏎" ++
              "(OverLine.share together _).le",
            "  unrelated := author.unrelated"]]

/-- What an author gives for the completeness of the record: that the roles which speak pass at a
claim and a witness that the text relates. -/
def complete (record : Recorded) : List Declaration :=
  let name := record.name
  let protocol := record.protocol
  match record.completeness with
  | .error reason => [[s!"-- {reason}"]]
  | .ok none => []
  | .ok (some (over, _)) =>
    let here := record.here .meant
    let witness := record.witness
    let known := if isEmpty witness then "" else binder ["known"] (here.valueType witness).text
    let at_ := if plain witness then "rfl"
      else s!"(Shape.encode_loosen (past _) (shape := {(shape witness).text}) (type := {
        (here.ground witness).text}) {(fits witness).argument} known)"
    let words := s!"**What an author gives for the completeness of `{name}`**: that the " ++
      s!"relation gives some claim a witness, and that the speaking roles of `{protocol.name}` " ++
      s!"pass wherever {algebra.words.unit} is, at a claim and a witness that the text relates."
    [[doc words, s!"structure {name}.Completeness{record.binders binder "" []} : Prop⏎extends {
          record.gives "Says" []} where",
        "  related : ∃ claim known, relation claim known",
        s!"  proof : {whereMeant ""}⏎{
          ((binder ["claim"] (here.valueType record.claim).text).drop 1)}{known},⏎{
            record.related .meant} →⏎{protocol.name}.Spoken answers{
            arguments record.sizes} claim {
            (unsized (word "known") witness).argument} fun _ _ => True"],
      record.given "Completeness" over [] ""
        ["  silent := by decide +kernel",
          "  spoken together _ _ stated known related :=⏎have passed := author.proof " ++
            "(I := OverLine.meant together) (OverLine.noAnswers together) stated" ++
            (if isEmpty witness then "" else " known") ++
            s!"⏎(passed ((author.same stated known).mpr related)).at_record {at_}",
          "  related := author.related"]]

/-! ## What is published -/

/-- The instance that the record makes, with its prover. -/
def made (record : Recorded) : String :=
  s!"({record.name}.scheme.made {listed record.sizes} catalogue provers)"

/-- What stands for each setting of the unit in a published statement: the text's number by its
name. -/
def publishedAt (record : Recorded) (over : OverUnit) : Refused (Key → Phrase) := do
  if let some setting := over.nameless then
    throw s!"The library names no prime for the `{Algebra.nameOf setting}` of `{record.name}`."
  return fun setting =>
    if record.unnamed.any (·.1 = setting) then word (record.numberNamed setting)
    else valuePhrase (over.valueOf setting)

/-- The statements that are published of the record, from what an author gives by the names
`Related`, `soundness` and `completeness` of the record. -/
def published (record : Recorded) : List Declaration :=
  let name := record.name
  let sizes := binder record.sizes "Nat"
  let made := s!"({record.made}.get made)"
  let makes := s!"(made : {record.made}.isSome = true)"
  let author (what : String) : String :=
    (apply s!"Author.{name}.{what}" (record.sizes.map word)).argument
  -- What a property of the instance is over: the types of the unit, those of the record, and the
  -- relation.
  let reads (number : Key → Phrase) : String :=
    s!"{(apply (Algebra.named "carrier") (algebra.carried number)).argument} {
      (record.named "claim" record.claim).argument} {
      (record.named "witness" record.witness).argument}⏎(Author.{name}.Related{
      (Elements.atNumbers number).named record.relation.letters}{arguments record.sizes})"
  -- The position of a goal, and that the goal there is of its property and names nothing else.
  let place (position : Nat) : String := s!"⟨{position}, by decide⟩ (by decide +kernel)"
  let sound : Refused (List Declaration) := do
    let some (over, goal) ← record.soundness | return []
    let number ← record.publishedAt over
    let bound := apply s!"{name}.bound" ((record.used goal.error.text).map word)
    let premises := s!"{sizes} {makes}⏎(covered : OverLine.covers {name}.scheme {
      listed record.sizes} ({goal.count} / {(number algebra.counted).text})⏎  {name}.goals[{
      goal.position}].error = true)"
    return [[doc <| s!"**The instance of `{name}` is sound** at all sizes at which the record " ++
          "makes one and the numbers of the goal cover its protocol; a program decides both. " ++
          "The bound is the one of the text.",
        s!"theorem {name}.sound{premises} :",
        s!"    {made}.1.Sound catalogue⏎{reads number} {bound.argument} :=",
        s!"  {author "soundness"}.given.sound made {place goal.position} covered fun _ => rfl"],
      [doc s!"**The goal of soundness of `{name}` is published** of the instance.",
        s!"theorem {name}.sound_goal{premises} (prover : Resolved) :",
        s!"    GoalPublished catalogue {made}.1 prover {name}.relation {name}.goals[{
          goal.position}] :=",
        s!"  {author "soundness"}.given.published made {place goal.position} covered prover"]]
  let complete : Refused (List Declaration) := do
    let some (over, position) ← record.completeness | return []
    let number ← record.publishedAt over
    return [[doc <| s!"**The instance of `{name}` is complete** with the prover that the record " ++
          "makes, with no error, at all sizes at which it makes them.",
        s!"theorem {name}.complete{sizes} {makes} :",
        s!"    {made}.1.Complete catalogue {made}.2⏎{reads number} fun _ => 0 :=",
        s!"  {author "completeness"}.given.complete made {place position} (by decide +kernel)"],
      [doc <| s!"**The goal of completeness of `{name}` is published** of the instance and its " ++
          "prover.",
        s!"theorem {name}.complete_goal{sizes} {makes} :",
        s!"    GoalPublished catalogue {made}.1 {made}.2 {name}.relation {name}.goals[{
          position}] :=",
        s!"  {author "completeness"}.given.published made {place position} (by decide +kernel)"]]
  let orWhy : Refused (List Declaration) → List Declaration
    | .ok declarations => declarations
    | .error reason => [[s!"-- {reason}"]]
  orWhy sound ++ orWhy complete

end Recorded

/-- What the relations of the records are as functions, each once. That of a function by which a
decision checks stands with the decisions. -/
def Text.related (text : Text) (schemes : List SchemeDefinition) : List Declaration :=
  let named := (schemes.map (shown ·.related)).eraseDups.filter fun name =>
    !text.checking.any (·.name = name)
  named.filterMap fun name => (text.functions.find? (·.name = name)).map (·.valueTheorem)

/-- What is printed of the records of a text, each under a heading. -/
def Text.records (text : Text) (schemes : List SchemeDefinition)
    (print : Recorded → List Declaration) : List Declaration :=
  schemes.flatMap fun one =>
    match text.record one with
    | .error reason => [[s!"-- Nothing is printed of the record `{shown one.name}`: {reason}."]]
    | .ok record =>
      [s!"/-! ## The record `{record.name}` of `{record.protocol.name}` -/"] :: print record

end

end Quod.Cli.Rules
