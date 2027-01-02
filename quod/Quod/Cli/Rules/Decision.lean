module

public import Quod.Cli.Rules.Text

/-!
# What a protocol decides, to be read

The decision of a protocol is code too, and it calls the checks and the decisions of the protocols
that are called. Its typed code is `R.judged`, and the function that is read is `R.decision`: at a
claim and at what is on the wire it gives the output claim, or none where it rejects. The theorems
say that the two are the same (`R.judged_value`), that the typed code is what projection gives
(`R.judged_is`), and so what the protocol decides (`R.decided`). A round that commits to nothing and
draws no row has beside them the types that an author reads it at (`R.gives`).
-/

namespace Quod.Cli.Rules

open Quod.Datum Quod.Printer

public section

variable [algebra : Algebra]

/-- What a slot of a decision holds: a function, or the decision of a protocol that is called. -/
inductive Filler where
  | function (one : Function)
  | decision (one : Protocol)
  /-- Neither of a function nor of a protocol of the text. -/
  | other
  deriving Inhabited

namespace Protocol

/-- The letters that stand in the function of its decision and in no type of a claim or a wire. -/
def hidden (one : Protocol) : List String :=
  one.letters.filter (Algebra.hidden one.decision.signature.parameters).contains

/-- That function with those types alone that Lean does not find from its arguments. -/
def decisionApplied (one : Protocol) (elements : Elements) : String :=
  s!"{one.name}.decision{elements.named one.hidden}"

/-- The statements of the decision, and the position of what it gives. -/
def statements (one : Protocol) : List Statement × Nat :=
  match one.decision with
  | .mk code _ _ _ _ _ =>
    let .mk inner last := code.body
    (inner, last)

/-- What the slots of the decision hold. -/
def decisionCalls (text : Text) (one : Protocol) : List Filler :=
  match one.decision with
  | .mk _ _ _ _ slots _ => slots.map fun (filler, _) =>
    let line := lineOf filler
    match text.called.find? (fun one => lineOf one.linked = line),
        text.protocols.find? (fun one => lineOf one.decision = line) with
    | some found, _ => .function found
    | none, some found => .decision found
    | none, none => .other

/-! ## The decision -/

/-- The decision as typed code. -/
def judged (calls : List Filler) (one : Protocol) : Declaration :=
  let (inner, last) := one.statements
  let call (slot : Nat) : String := match calls.getD slot default with
    | .function one => s!".call {one.said}.typed.body"
    | .decision one => s!".ask {one.name}.judged.body"
    | .other => nothing.text
  [doc s!"The decision of `{one.name}` as typed code.",
      s!"def {one.name}.judged : Judgement primitives where"] ++ typedHead one.decision.signature ++
    typedBlock call "    " inner last

end Protocol

/-- What a decision gives, or none where it rejects. `finish` says what is given at the end. -/
def decided (calls : List Filler) (here : Here) (values : List Known) (finish : Known → Phrase) :
    List Statement → Nat → Make Phrase
  | [], last => return finish (values.getD last .none)
  | .compute _ value :: rest, last =>
    decided calls here (expression here values value :: values) finish rest last
  | .call _ slot sizes arguments :: rest, last => do
    let given := sizes.map here.size ++
      arguments.map fun position => (values.getD position .none).phrase
    match calls.getD slot default with
    | .function one =>
      let value := apply (one.applied here.elements) given
      decided calls here (.term value :: values) finish rest last
    | .decision one =>
      let out ← fresh here ["out", "next", "last"]
      let after ← decided calls here (.term (word out) :: values) finish rest last
      let asked := (apply (one.decisionApplied here.elements) given).text
      return ⟨s!"({asked}).bind fun {orBlank after.text out} => {after.text}", .free⟩
    | .other => return nothing
  | .branch _ .boolean position _ :: rest, last => do
    let after ← decided calls here (.tuple [] :: values) finish rest last
    let test := (values.getD position .none).phrase
    return ⟨s!"if {test.text} then {after.text} else none", .free⟩
  | .loop _ bound carried initial over _ (.mk inner given) :: rest, last => do
    let count := here.size bound
    let index := here.index
    let state := here.state
    let items := over.reverse.map fun position => (values.getD position .none).item index
    let body ← decided calls ((here.withValue state).round count index)
      (.term (word state) :: items ++ values) (fun made => apply "some" [(made.part 0).phrase])
      inner given
    let out ← fresh here ["out", "next", "last"]
    let after ← decided calls here
      (.tuple [.term (word out), .sequence fun _ => .tuple []] :: values) finish rest last
    let binder := if appliesPart body.text state then
        (ofType state (functionType here.elements carried).text).text
      else orBlank body.text state
    let round := s!"fun {orBlank body.text index.text} {binder} => {body.text}"
    let run := apply "passAt" [word s!"({round})", (values.getD initial .none).phrase, count]
    return ⟨s!"({run.text}).bind fun {orBlank after.text out} => {after.text}", .free⟩
  | _ :: _, _ => return nothing

namespace Protocol

/-- The decision as a function, over any types with the operations. -/
def decisionFunction (calls : List Filler) (one : Protocol) : Declaration :=
  let (inner, last) := one.statements
  let here : Here := { elements := .letters, naturals := one.naturals.map word }
  let values := [Known.term (word "wire"), .term (word "claim")]
  let whole := ((decided calls here values
    (fun value => apply "some" [value.phrase]) inner last).run []).1.text
  let signature := one.decision.signature
  let typed := (["claim", "wire"].zip signature.parameters).map fun (name, type) =>
    binder [orUnused whole name] (functionType here.elements type).text
  let title := s!"{one.name}{Function.naturalsSaid one.naturals}"
  [doc <| s!"**What `{title}` decides** at a claim and what is on its wire: the output claim, " ++
      "or none where it rejects.",
    s!"def {one.name}.decision{binder (one.naturals.map (orUnused whole)) "Nat"}{
      String.join typed} : {
      (apply "Option" [functionType here.elements signature.result]).text} :=",
    s!"  {whole}"]

/-! ## What the theorems say -/

/-- The types of the entries of the wire of a round, and of each whether it is said, where each step
is one of a round that commits to nothing and draws no row. -/
def entries (one : Protocol) : Option (List (Bool × Ty)) :=
  match one.linked.source.view [] with
  | .error _ => none
  | .ok view => (view.body.steps.mapM fun
      | Local.hear type => some [(true, type)]
      | Local.given type => some [(false, type)]
      | Local.shared _ | Local.check _ _ _ => some []
      | _ => none).map List.flatten

/-- The functions whose truth values the statements of a decision check: each is called right before
its check. -/
def checkedBy (calls : List Filler) : List Statement → List String
  | .call _ slot _ _ :: .branch _ _ _ _ :: rest =>
    match calls.getD slot default with
    | .function one => one.said :: checkedBy calls rest
    | _ => checkedBy calls rest
  | .loop _ _ _ _ _ _ (.mk inner _) :: rest => checkedBy calls inner ++ checkedBy calls rest
  | _ :: rest => checkedBy calls rest
  | [] => []

/-- A number of arguments that Lean finds. -/
def found (count : Nat) : String :=
  " ".intercalate (List.replicate count "_")

/-- The proof that the value of typed code is the function, from the equations of what it calls: a
lemma for each call of a decision, for each check and for each loop, and `rfl` for the rest. -/
def agreement (calls : List Filler) : List Statement → String
  | .call _ slot sizes arguments :: .branch _ _ _ _ :: rest =>
    let after := agreement calls rest
    let same := match calls.getD slot default with
      | .function one =>
        s!"({one.valuedSaid} I {found (sizes.length + arguments.length)})"
      | _ => nothing.text
    s!"demand_eq rfl rfl {same} {if after = "rfl" then after else s!"({after})"}"
  | .call _ slot sizes _ :: rest =>
    match calls.getD slot default with
    | .decision one =>
      let same := s!"({one.name}.judged_value I {found (sizes.length + 2)})"
      s!"ask_eq rfl rfl {same} fun _ => {agreement calls rest}"
    | _ => agreement calls rest
  | .branch _ _ _ _ :: _ => nothing.text
  | .loop _ _ _ _ _ _ (.mk inner _) :: rest =>
    s!"loop_eq rfl rfl rfl rfl (fun _ _ => {agreement calls inner}) fun _ => {
      agreement calls rest}"
  | _ :: rest => agreement calls rest
  | [] => "rfl"

/-- The functions that the decision checks by, each once. -/
def checksIn (calls : List Filler) (one : Protocol) : List String :=
  (checkedBy calls one.statements.1).eraseDups

end Protocol

/-- The proof of an equation that holds by unfolding. It is in brackets, so Lean does not ask in
addition whether `dsimp` may rewrite with the theorem. Of code that calls other code that question
goes deeper than Lean's bound on recursion, where the proof does not. -/
def unfolded : String :=
  "(rfl)"

/-- That the value of a function as typed code is the function. -/
def Function.valueTheorem (one : Function) : Declaration :=
  let typed := (one.parameters.zip one.linked.signature.parameters).map fun (name, type) =>
    binder [name] (functionType .meant type).text
  leavingOut [.declared, .lawful] ++
  [doc s!"The value of `{one.name}` as typed code is its function.",
    s!"theorem {one.valued}{binder one.naturals "Nat"}{String.join typed} :",
    s!"    {one.name}.typed.value ({algebra.operations} I.carrier) I.equal {listed one.naturals} {
      (tuple one.parameters).text} = {one.name}{Elements.meant.named one.hidden} {
      " ".intercalate (one.naturals ++ one.parameters)} :=",
    s!"  {unfolded}"]

namespace Protocol

/-- What the theorems on a decision have in common. -/
structure Deciding where
  here : Here
  signature : DescriptionSignature
  /-- The naturals as a list, as arguments and before a statement. -/
  sizes : String
  applied : String
  naturals : String
  /-- The claim and the wire before a statement. -/
  given : String
  /-- The decision at the claim and at the wire. -/
  value : String
  /-- That the value of the typed code there is the decision. -/
  known : String

def deciding (one : Protocol) : Deciding :=
  let here : Here := { elements := .meant, naturals := one.naturals.map word }
  let signature := one.linked.source.signature
  let applied := arguments one.naturals
  { here, signature, applied
    sizes := listed one.naturals
    naturals := binder one.naturals "Nat"
    given := binder ["claim"] (here.valueType signature.claim).text ++
      binder ["wire"] (here.valueType signature.transcript).text
    value := (apply s!"{one.name}.decision{Elements.meant.named one.letters}" <| here.naturals ++
      [unsized (word "claim") signature.claim,
        unsized (word "wire") signature.transcript]).text
    known := s!"({one.name}.judged_value I{applied} _ _)" }

/-- What the value of typed code is found from: that the vocabulary has the unit, that the functions
of the unit are the operations, and what stands past the end of a sequence. -/
def meaningFrom : String :=
  s!"Declared.holds {algebra.lawful}.agree (past I)"

/-- Where what a protocol decides is a function of the operations. -/
def whereLawful : String :=
  s!"wherever {algebra.words.unit} is {algebra.words.lawful}"

/-- That the typed code has the value of the function, that it is the decision that projection
gives, and so what the protocol decides. -/
def decisionTheorems (calls : List Filler) (one : Protocol) : List Declaration :=
  let name := one.name
  let { here, signature, sizes, applied, naturals, given, value, known } := one.deciding
  let isRound := one.entries.isSome
  let test := if isRound then "decidesRound" else "decides"
  let isDecision := if isRound then s!"(Bool.and_eq_true_iff.mp {name}.judged_is).2"
    else s!"{name}.judged_is"
  let output := (sized (word "out") signature.output).argument
  let claim := here.encoded signature.claim "claim"
  let wire := here.encoded signature.transcript "wire"
  let agrees := agreement calls one.statements.1
  [leavingOut [.declared, .lawful] ++
    [doc s!"The value of the decision of `{name}` as typed code is its function.",
      s!"theorem {name}.judged_value{naturals}{
        binder ["claim"] (functionType .meant signature.claim).text}{
        binder ["wire"] (functionType .meant signature.transcript).text} :",
      s!"    {name}.judged.value ({algebra.operations} I.carrier) I.equal {sizes} (claim, wire, {
        ""}()) = {one.decisionApplied .meant}{applied} claim wire :=",
      s!"  {if agrees = "rfl" then unfolded else agrees}"],
    [doc s!"The typed code is the decision that projection gives for `{name}`.",
      s!"theorem {name}.judged_is : {name}.judged.{test} {Algebra.named "vocabulary"} {
        name}.linked = true := by decide +kernel"],
    [doc s!"**What `{name}` decides**, at every size and {whereLawful}.",
      s!"theorem {name}.decided (known : Known I){naturals}{given} :",
      s!"    judgedBy I known (linkedDecision I {name}.linked {sizes} ({claim}) ({wire})) =",
      s!"      OptionT.mk (some (({value}).map fun out => {
        here.encoded signature.output output})) :=",
      s!"  Judgement.judged_eq {meaningFrom} (judgement := {name}.judged) (root := {
        name}.linked) {isDecision} known (sizes := {sizes}) rfl claim wire {known}"]]

/-- What an author reads a round at: its types as an author writes them, and what it gives there. -/
def roundTheorems (one : Protocol) (entries : List (Bool × Ty)) : List Declaration :=
  let name := one.name
  let { here, signature, sizes, applied, naturals, given, value, known } := one.deciding
  let ground (type : Ty) : Phrase := here.ground type
  let wire := listed (entries.map fun (said, type) =>
    s!"{if said then ".said" else ".drawn"} {(ground type).argument}")
  let written := listed (entries.map fun (said, type) =>
    s!"({said}, {(typeWritten type).inLine false})")
  let tidy (part : String) : String :=
    s!"  (Ty.tidy_eq {sizes} [] {name}.linked.source.signature.{part} []).symm"
  let types := s!"({name}.claimType{applied}) ({name}.wireType{applied}) ({
    name}.outputType{applied})"
  let output := (sized (word "out") signature.output).argument
  [[doc s!"The type of the claim of `{name}`, as an author writes it.",
      s!"theorem {name}.claimType{naturals} : Source.Round.claimType {name}.linked {sizes} = {
        (ground signature.claim).text} :=", tidy "claim"],
    [doc s!"The wire of `{name}`, with its types as an author writes them.",
      s!"theorem {name}.wireType{naturals} : Source.Round.wire {name}.linked {sizes} = {wire} :=",
      s!"  wire_written (root := {name}.linked) (entries := {written}) (by decide +kernel) {
        sizes}"],
    [doc s!"The type of the output claim of `{name}`, as an author writes it.",
      s!"theorem {name}.outputType{naturals} : Source.Round.outputType {name}.linked {sizes} = {
        (ground signature.output).text} :=", tidy "output"],
    [doc <| s!"**What the round `{name}` gives**, at every size and {whereLawful}, at types as " ++
        "an author writes them.",
      s!"theorem {name}.gives \{At : Demonstrandum.OracleLabel → Type} " ++
        s!"(behind : Source.Round.Behind I At){naturals}{given} :",
      s!"    givesAt behind {types} claim wire =",
      s!"      ({value}).map fun out => ({output} : {(here.valueType signature.output).text}) :=",
      s!"  Judgement.gives_eq {meaningFrom} (judgement := {name}.judged) (root := {
        name}.linked) {name}.judged_is behind (sizes := {sizes}) rfl {
        types} claim wire wire rfl {known} _ fun _ _ => rfl"]]

end Protocol

/-- What is said of the decision of a protocol of a text. -/
def Protocol.decisionFacts (text : Text) (one : Protocol) : List Declaration :=
  one.decisionTheorems (one.decisionCalls text) ++ (one.entries.map one.roundTheorems).getD []

/-! ## The two modules -/

namespace Text

/-- The text with what is read from the function of each decision, which letters stand in it. A
protocol stands behind those that it calls. -/
def lettered (text : Text) : Text :=
  text.protocols.foldl (init := { text with protocols := [] }) fun before one =>
    let whole := { before with protocols := before.protocols ++ [one] }
    let function := (one.decisionFunction (one.decisionCalls whole)).drop 1
    let letters := Algebra.lettersIn (" ".intercalate function)
    { before with protocols := before.protocols ++ [{ one with letters }] }

/-- The checks and the decisions, as typed code and as functions. -/
def decisions (text : Text) : List Declaration :=
  text.protocols.flatMap fun one =>
    let calls := one.decisionCalls text
    one.checks.flatMap (fun (_, made) =>
      [made.typed text.called, made.function text.called false]) ++
      [one.judged calls, one.decisionFunction calls]

/-- The functions by which the decisions check, each once. -/
def checking (text : Text) : List Function :=
  (text.protocols.flatMap fun one => one.checksIn (one.decisionCalls text)).eraseDups.filterMap
    fun name => text.called.find? (·.said = name)

/-- What the functions are by which the decisions check, and what the decisions give. -/
def decisionTheorems (text : Text) : List Declaration :=
  text.checking.map (·.valueTheorem) ++ text.protocols.flatMap (·.decisionFacts text)

end Text

end

end Quod.Cli.Rules
