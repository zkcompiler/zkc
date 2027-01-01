module

import Demonstrandum.Semantics.Checked.Law
import Demonstrandum.Semantics.Checked.Reads
import Demonstrandum.Semantics.Checked.Safe
import Demonstrandum.Semantics.Least
public import Demonstrandum.Text.Meaning
public import DemonstrandumTests.Support.KernelCases.Calls

/-!
What a line of a text says of a call of its subject.

A line says that code means what the text says of a subject (`Demonstrandum.Text.Names.Says`). Where
another declaration calls this subject, the text has what the declaration of it says there, and the
code of the other declaration has this code in a slot. By the two laws here there is a function for
the one and a function for the other, and the two do the same (`KernelCases.Alike`). So another line
can be proved at variables for both, with nothing in it of what they are.

- `called_definition` is of a definition. What the text says of it has the signature of the code
  (`definedOver`), and at values of these types it gives what the code gives.
- `called_protocol` is of a program of a protocol: what some roles do together, or the decision
  (`Program`). What the text says of the protocol has the head that is written there (`headed`), and
  it runs from a state to a state. At the side that the program is, that run is the function for the
  text (`Program.asked`). The code gives of the state after it what the line says that it gives
  (`Program.answered`). A state after it has a value of its type for each result that the side holds
  (`Program.after`), since what checked code gives has its type.

A call at another side is no call of the program, and `calledAs` says nothing of it: where a call
gives roles to roles of other names, the side is another function of the names, though it does the
same.

The last part takes a line apart in this way. What code means is a function of what is meant by the
code in its slots (`meaningOver`), it passes its check where these pass theirs
(`checked_of_fillers`), and a line holds where what the text says meets what the code means, each
with other things in the place of what is called (`says_of`).
-/

namespace DemonstrandumTests.Text

open Demonstrandum Demonstrandum.Text
open Quod.Datum hiding Holders
open Quod.Frontend
open KernelCases (Alike calledAt)

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## Processes -/

/-- A process of which each value is one that `made` gives is made of a process that gives what
`made` is given. -/
private theorem exists_process {α β : Type} (made : β → α) (process : Process I α)
    (each : ∀ value ∈ support process, ∃ answer, made answer = value) :
    ∃ before : Process I β, process = made <$> before := by
  induction process using OracleComp.inductionOn with
  | pure value =>
    obtain ⟨answer, is⟩ := each value ((mem_support_pure_iff _ _).mpr rfl)
    exact ⟨pure answer, by rw [map_pure, is]⟩
  | query_bind node next held =>
    have before reply := held reply fun value there => each value
      ((mem_support_bind_iff _ _ _).mpr ⟨reply, by simp, there⟩)
    choose before is using before
    exact ⟨liftM (OracleSpec.query node) >>= before, by rw [map_bind, funext is]⟩

/-- Each value of a safe process is a good one. -/
private theorem good_of_safe {α : Type} {allowed : Operation I → Prop} {good : α → Prop}
    {process : Process I α} (safe : Safe I allowed good process) :
    ∀ value ∈ support process, good value := by
  induction process using OracleComp.inductionOn with
  | pure value => intro other there; rw [(mem_support_pure_iff _ _).mp there]; exact safe
  | query_bind node next held =>
    intro value there
    obtain ⟨reply, -, there⟩ := (mem_support_bind_iff _ _ _).mp there
    cases node with
    | inl operation => exact held reply (safe.2 reply) value there
    | inr which => exact nomatch reply

/-- What the meaning of checked code gives at written values reads at the type of its result. -/
private theorem reads_of_meaning {code : Resolved} (checked : code.checked vocabulary = true)
    {numbers : List Nat} (counted : numbers.length = code.signature.naturals)
    (arguments : ElAll I.carrier (parametersAt code numbers)) :
    ∀ value ∈ support (meaning I code numbers (encodeAll I.carrier _ arguments)),
      Reads I (code.signature.result.eval numbers [] []) value :=
  good_of_safe
    (meaning_safe I false code checked numbers _ counted (readsAll_encodeAll I _ arguments))

/-- A value that reads is what is read, written. -/
private theorem written_of_reads {type : GroundTy} {value : Val I.carrier}
    (reads : Reads I type value) : ∃ typed, encode I.carrier type typed = value := by
  obtain ⟨typed, read⟩ := Option.isSome_iff_exists.mp reads
  exact ⟨typed, encode_of_decode I.carrier type value typed read⟩

/-- Values that read are what is read, written. -/
private theorem writtenAll_of_reads {types : List GroundTy} {values : List (Val I.carrier)}
    (reads : ReadsAll I types values) : ∃ typed, encodeAll I.carrier types typed = values := by
  obtain ⟨typed, is⟩ := written_of_reads (type := .tuple types) (value := .tuple values) reads
  exact ⟨typed, Val.tuple.inj is⟩

/-- Two functions do the same where at all numbers and values, so many and of these types, there is
a process of which both are made. -/
private theorem alike_of_each {α : Type} {count : Nat} {types : List Nat → List GroundTy}
    {answer : List Nat → Type} {one : List Nat → List (Val I.carrier) → Process I α}
    {made : (numbers : List Nat) → answer numbers → α}
    {other : List Nat → List (Val I.carrier) → Process I (Val I.carrier)}
    {made' : (numbers : List Nat) → answer numbers → Val I.carrier}
    (each : ∀ numbers (values : ElAll I.carrier (types numbers)), numbers.length = count →
      ∃ process : Process I (answer numbers),
        one numbers (encodeAll I.carrier _ values) = made numbers <$> process ∧
        other numbers (encodeAll I.carrier _ values) = made' numbers <$> process) :
    ∃ process, Alike count types process one made other made' := by
  classical
  refine ⟨fun numbers values => if counted : numbers.length = count then
    (each numbers values counted).choose else exit .fault, ⟨?_, ?_⟩⟩ <;>
    intro numbers values counted <;> rw [dite_eq_left counted]
  · exact (each numbers values counted).choose_spec.1
  · exact (each numbers values counted).choose_spec.2

/-! ## A definition that is called -/

/-- What names have for the name of a definition. -/
def definitionNamed (names : Names I) (name : Key) :
    Option (List Nat → Option (Defined I)) :=
  names.definitions.lookup name

/-- The types of the parameters of a signature at numbers. -/
abbrev parametersOf (signature : Signature) (numbers : List Nat) : List GroundTy :=
  signature.parameters.map (·.eval numbers [] [])

/-- A definition of this signature that gives this. -/
def definedOver (signature : Signature)
    (gives : List Nat → List (Val I.carrier) → Process I (Val I.carrier)) (sizes : List Nat) :
    Option (Defined I) :=
  if sizes.length = signature.naturals then
    some ⟨parametersOf signature sizes, signature.result.eval sizes [] [], gives sizes⟩
  else none

/-- **What the line of a definition says of a call of it.** The definition is one of the signature
of the code, and what it gives does the same as the code. -/
theorem called_definition {names before : Names I} {item : DefItem} {name : Key}
    {code : Resolved} {signature : Signature} {means : Meaning I}
    (signed : code.signature = signature) (counted : item.naturals.length = signature.naturals)
    (isMeans : meaning I code = means)
    (there : definitionNamed names name = some (before.definition item))
    (line : names.Says ⟨.definition name, some code⟩) :
    ∃ (gives : List Nat → List (Val I.carrier) → Process I (Val I.carrier))
      (process : (numbers : List Nat) → ElAll I.carrier (parametersOf signature numbers) →
        Process I (El I.carrier (signature.result.eval numbers [] []))),
      code.checked vocabulary = true ∧ before.definition item = definedOver signature gives ∧
      Alike signature.naturals (parametersOf signature) process
        gives (fun _ => encode I.carrier _) means (fun _ => encode I.carrier _) := by
  subst signed isMeans
  obtain ⟨_, ⟨⟩, checked, holds⟩ := line
  have said {numbers : List Nat} (length : numbers.length = code.signature.naturals) :
      ∃ gives, before.definition item numbers = some ⟨parametersAt code numbers,
          code.signature.result.eval numbers [] [], gives⟩ ∧
        ∀ values : ElAll I.carrier (parametersAt code numbers),
          gives (encodeAll I.carrier _ values) =
            meaning I code numbers (encodeAll I.carrier _ values) := by
    obtain ⟨⟨_, _, gives⟩, is, rfl, rfl, same⟩ := holds numbers length
    refine ⟨gives, ?_, same⟩
    simpa only [Names.subject, show names.definitions.lookup name = _ from there,
      Option.bind_eq_bind, Option.bind_some] using is
  obtain ⟨process, alike⟩ := alike_of_each (types := parametersAt code)
    (one := fun numbers => ((before.definition item numbers).map (·.gives)).getD fun _ =>
      exit .fault)
    (made := fun numbers => encode I.carrier (code.signature.result.eval numbers [] []))
    (other := meaning I code) (made' := fun numbers => encode I.carrier _)
    fun numbers values length => by
      obtain ⟨gives, is, same⟩ := said length
      obtain ⟨process, made⟩ := exists_process (encode I.carrier _) _ fun value found =>
        written_of_reads (reads_of_meaning checked length values value found)
      exact ⟨process, by simp only [is, Option.map_some, Option.getD_some, same, made], made⟩
  refine ⟨_, process, checked, funext fun sizes => ?_, alike⟩
  unfold definedOver
  split
  · next length =>
    obtain ⟨gives, is, -⟩ := said length
    simp [is]
  · next other =>
    simp only [Names.definition, Names.at, counted, Ne.symm other, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_none]

/-! ## A protocol that is called -/

/-- The names of the verifiers of a protocol. -/
def verifiersOf (item : ProtocolItem) : List Key :=
  (item.roles.filter (·.isPublic)).map (·.name.key)

/-- What names have for the name of a protocol. -/
def protocolNamed (names : Names I) (name : Key) :
    Option (Nat × (List Nat → Option (Played I))) :=
  names.protocols.lookup name

/-- The one value that the places of a holder have together. -/
def pack (places : List (Key × Known)) (values : Values I) (holder : Holders) :
    Val I.carrier :=
  together .tuple ((places.filter (·.2.holders = holder)).filterMap (values.lookup ·.1))

/-- The programs of a protocol that run where it is called: what some roles do together, and the
decision. -/
inductive Program where
  | live (group : List Key)
  | decision

namespace Program

/-- The program as the subject of a line. -/
def subject (name : Key) : Program → Subject
  | .live group => .live name group
  | .decision => .decision name

/-- The holders of whom each has one of the values that the program is given of the ports, and one
of those that it gives of the results. -/
def parties (roles : List Key) : Program → List Holders
  | .live group => none :: (roles.filter group.contains).map fun role => some [role]
  | .decision => [none]

/-- The side that the program is, where the roles have these addresses. -/
def side (roles : List Key) (addresses : List Nat) : Program → Side
  | .live group => { runs := group.contains, address := ((roles.zip addresses).lookup ·) }
  | .decision => { decides := true }

/-- The numbers of its code, for a side at these sizes. -/
def numbers (played : Played I) (sizes : List Nat) (side : Side) : Program → List Nat
  | .live _ => sizes ++ played.roles.map fun role => (side.address role).getD 0
  | .decision => sizes

/-- The arguments of its code in a state. -/
def arguments (played : Played I) (state : State I) (program : Program) :
    List (Val I.carrier) :=
  (program.parties played.roles).map (pack played.ports state.values) ++
    match program with
    | .live _ => []
    | .decision => [.tuple state.wire]

/-- The values of ports, from the one that each of these holders has. -/
def opened (played : Played I) (parties : List Holders)
    (arguments : List (Val I.carrier)) : Option (Values I) :=
  return (← (parties.zip arguments).mapM fun (party, value) =>
    apart (played.ports.filter (·.2.holders = party)) value).flatten

/-- The state that arguments of its code are. -/
def start (played : Played I) (arguments : List (Val I.carrier)) (program : Program) :
    Option (State I) :=
  match program, arguments with
  | .live _, arguments => return ⟨← opened played (program.parties played.roles) arguments, []⟩
  | .decision, [claim, .tuple wire] => return ⟨← opened played [none] [claim], wire⟩
  | .decision, _ => none

/-- What its code gives, of the state after it. -/
def value (played : Played I) (after : State I) : Program → Val I.carrier
  | .live group => .tuple [.tuple after.wire, pack played.results after.values none,
      .tuple (((played.roles.filter group.contains).map fun role => some [role]).map
        (pack played.results after.values))]
  | .decision => pack played.results after.values none

/-- What it does, as a function of the numbers and of the arguments of its code. -/
def asked (program : Program) (count : Nat) (protocol : List Nat → Option (Played I))
    (numbers : List Nat) (arguments : List (Val I.carrier)) : Process I (State I) := do
  let played ← there (protocol (numbers.take count))
  let state ← there (program.start played arguments)
  played.run (program.side played.roles (numbers.drop count)) state

/-- The results of a protocol that its side holds. -/
def held (program : Program) (count : Nat) (protocol : List Nat → Option (Played I))
    (numbers : List Nat) : List (Key × Known) :=
  match protocol (numbers.take count) with
  | some played => played.results.filter ((program.side [] []).holds ·.2.holders)
  | none => []

/-- What it can give: the wire, and a value of its type for each result that its side holds. -/
abbrev Answer (program : Program) (count : Nat) (protocol : List Nat → Option (Played I))
    (numbers : List Nat) : Type :=
  List (Val I.carrier) × ElAll I.carrier ((program.held count protocol numbers).map (·.2.type))

/-- The state after it. -/
def after (program : Program) (count : Nat) (protocol : List Nat → Option (Played I))
    (numbers : List Nat) (answer : program.Answer count protocol numbers) : State I :=
  ⟨((program.held count protocol numbers).map (·.1)).zip (encodeAll I.carrier _ answer.2),
    answer.1⟩

/-- What its code gives. -/
def answered (program : Program) (count : Nat) (protocol : List Nat → Option (Played I))
    (numbers : List Nat) (answer : program.Answer count protocol numbers) : Val I.carrier :=
  match protocol (numbers.take count) with
  | some played => program.value played (program.after count protocol numbers answer)
  | none => .tuple []

/-- The types of the entries that the protocol puts on the wire, as the code of a program has
them. -/
def wire (signature : Signature) (roles : Nat) (sizes : List Nat) :
    Program → List GroundTy
  | .live _ =>
    match signature.result.eval (sizes ++ List.replicate roles 0) [] [] with
    | .tuple (.tuple wire :: _) => wire
    | _ => []
  | .decision =>
    match signature.parameters.map (·.eval sizes [] []) with
    | [_, GroundTy.tuple wire] => wire
    | _ => []

/-- How many values the body of a protocol returns. -/
def returned (item : ProtocolItem) : Nat :=
  match item.body.getLast?, item.results.ports with
  | some (.result _ _), [_] => 1
  | some (.result _ (.tuple _ values)), _ => values.length
  | _, _ => 0

/-- Whether the ports that the side holds stand as the code of the program takes them, those of
everyone first and then those of each role. A call gives their values in the order of the ports. -/
def inOrder (item : ProtocolItem) (program : Program) : Bool :=
  let held := (item.ports.map fun port => (port.name.key, holders none port.held)).filter
    ((program.side [] []).holds ·.2)
  decide (held = (program.parties (item.roles.map (·.name.key))).flatMap fun party =>
    held.filter (·.2 = party))

/-- Whether what the program gives says the state after it: the results of the protocol have
different names, its body returns as many values, and each result that the side holds is of one of
the holders for whom the program gives a value. The frontend refuses a text where this fails, at the
second name, at the number of values and at a holder that is no role. It is asked here since a line
is of any text. -/
def fits (item : ProtocolItem) (program : Program) : Bool :=
  decide (item.results.ports.map (·.name.key)).Nodup &&
    decide (item.results.ports.length ≤ returned item) &&
    item.results.ports.all fun port =>
      !(program.side [] []).holds (holders none port.held) ||
        (program.parties (item.roles.map (·.name.key))).contains (holders none port.held)

end Program

/-- A protocol that does this, with the head that a text gives it. The types of what it puts on the
wire are those that the code of a program has, whose signature this is. -/
def headed (names : Names I) (item : ProtocolItem) (program : Program)
    (signature : Signature) (run : List Nat → Side → State I → Process I (State I))
    (sizes : List Nat) : Option (Played I) := do
  let names ← names.at item.naturals sizes
  let ports ← item.ports.mapM names.port
  let results ← item.results.ports.mapM names.port
  return {
    naturals := names.naturals
    roles := item.roles.map (·.name.key)
    verifiers := (item.roles.filter (·.isPublic)).map (·.name.key)
    ports, results
    wire := program.wire signature item.roles.length sizes
    run := run sizes }

/-- A protocol whose run is a call of the program. -/
def calledAs (program : Program) (protocol : List Nat → Option (Played I))
    (sizes : List Nat) : Option (Played I) :=
  (protocol sizes).map fun played => { played with
    run := fun side state => calledAt (program.numbers played sizes side)
      (program.arguments played state) (played.run side state) }

theorem calledAs_eq (program : Program) (protocol : List Nat → Option (Played I)) :
    calledAs program protocol = protocol := by
  funext sizes
  unfold calledAs
  cases protocol sizes <;> rfl

/-- What a text says of a program of a protocol: the types of its code, and that it gives what the
program does (`Program.asked`), as its code gives it. -/
theorem subject_of_program {names : Names I} {name : Key} {count : Nat}
    {protocol : List Nat → Option (Played I)} (program : Program)
    (there : protocolNamed names name = some (count, protocol))
    (only : ∀ sizes, sizes.length ≠ count → protocol sizes = none)
    {numbers : List Nat} {said : Defined I}
    (is : names.subject (program.subject name) numbers = some said) :
    ∃ played, protocol (numbers.take count) = some played ∧
      said.result = (match program with
        | .live group => .tuple [.tuple played.wire, heldType played.results none,
            .tuple (((played.roles.filter group.contains).map fun role => some [role]).map
              (heldType played.results))]
        | .decision => heldType played.results none) ∧
      (match program with
        | .live _ => True
        | .decision => said.parameters = [heldType played.ports none, .tuple played.wire]) ∧
      ∀ values, said.gives values =
        program.value played <$> program.asked count protocol numbers values := by
  cases program with
  | live group =>
    simp only [Program.subject, Names.subject, show names.protocols.lookup name = _ from there,
      Option.bind_eq_bind, Option.bind_some] at is
    cases found : protocol (numbers.take count) with
    | none => simp [found] at is
    | some played =>
      simp only [found, Option.bind_some] at is
      split at is
      · cases is
        refine ⟨played, rfl, rfl, trivial, fun values => ?_⟩
        simp only [Program.asked, found, Program.start, Program.value, Program.parties,
          Program.opened, Program.side, Played.between, Demonstrandum.Text.there, inScope, orEnd,
          pure_bind, Option.bind_eq_bind, Option.pure_def]
        cases List.mapM (fun x : Holders × Val I.carrier => apart (played.ports.filter
            (·.2.holders = x.1)) x.2) _ with
        | none => simp only [Option.bind_none, exit_bind, map_exit]
        | some values =>
          simp only [Option.bind_some, pure_bind, List.map_cons, map_eq_bind_pure_comp, bind_assoc,
            Function.comp_def]
          rfl
      · simp at is
  | decision =>
    simp only [Program.subject, Names.subject, show names.protocols.lookup name = _ from there,
      Option.bind_eq_bind, Option.bind_some] at is
    have length : numbers.length = count := by
      by_contra other
      simp [only numbers other] at is
    cases found : protocol numbers with
    | none => simp [found] at is
    | some played =>
      simp only [found, Option.bind_some] at is
      cases is
      refine ⟨played, by rw [← length, List.take_length, found], rfl, rfl, fun values => ?_⟩
      simp only [Program.asked, show numbers.take count = numbers from length ▸ List.take_length,
        found, Demonstrandum.Text.there, inScope, orEnd, pure_bind]
      split
      · simp only [Program.start, Program.opened, Program.value, Program.side, Played.between,
          Demonstrandum.Text.there, inScope, orEnd, Option.bind_eq_bind, Option.pure_def]
        cases List.mapM (fun x : Holders × Val I.carrier => apart (played.ports.filter
            (·.2.holders = x.1)) x.2) _ with
        | none => simp only [Option.bind_none, exit_bind, map_exit]
        | some values =>
          simp only [Option.bind_some, pure_bind, List.map_cons, map_eq_bind_pure_comp, bind_assoc,
            Function.comp_def]
          rfl
      · next other =>
        have none : Program.decision.start played values = none := by
          unfold Program.start
          split
          · contradiction
          · exact absurd rfl (other _ _)
          · rfl
        simp only [none, exit_bind, map_exit]

/-! ### The state after a program -/

/-- What a side fills: a value for each place that it holds, by the name of the place. -/
theorem fill_values (side : Side) (values : Values I) :
    (places : List ((Key × Known) × Said I)) → ∀ filled ∈ support (side.fill values places),
      ∃ found : List (Val I.carrier),
        found.length = ((places.map (·.1)).filter (side.holds ·.2.holders)).length ∧
          filled = (((places.map (·.1)).filter (side.holds ·.2.holders)).map (·.1)).zip found
  | [], filled, there => by
    rw [(mem_support_pure_iff _ _).mp there]
    exact ⟨[], rfl, rfl⟩
  | ((name, known), said) :: rest, filled, there => by
    rw [Side.fill, List.filterMapM_cons] at there
    by_cases holds : side.holds known.holders = true
    · simp only [holds, ↓reduceIte, bind_assoc, pure_bind] at there
      obtain ⟨value, -, there⟩ := (mem_support_bind_iff _ _ _).mp there
      obtain ⟨others, inRest, there⟩ := (mem_support_bind_iff _ _ _).mp there
      obtain ⟨found, length, rfl⟩ := fill_values side values rest others inRest
      rw [(mem_support_pure_iff _ _).mp there]
      exact ⟨value :: found, by simp [holds, length], by simp [holds]⟩
    · simp only [holds, pure_bind, Bool.false_eq_true, ↓reduceIte] at there
      obtain ⟨found, length, is⟩ := fill_values side values rest filled there
      exact ⟨found, by simp [holds, length], by simp [holds, is]⟩

/-- Expressions say as many things as they are. -/
theorem valuesOf_length {names : Names I} : (expressions : List Exp) → {said : List (Said I)} →
    names.valuesOf expressions = some said → said.length = expressions.length
  | [], _, is => by cases is; rfl
  | first :: rest, said, is => by
    simp only [Names.valuesOf, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at is
    obtain ⟨_, _, others, inRest, rfl⟩ := is
    simp [valuesOf_length rest inRest]

/-- The places of ports have the names and the holders of the ports. -/
theorem places_of_ports {names : Names I} : (ports : List Port) → {places : List (Key × Known)} →
    ports.mapM names.port = some places →
      places.map (fun place => (place.1, place.2.holders)) =
        ports.map fun port => (port.name.key, holders none port.held)
  | [], _, is => by cases is; rfl
  | first :: rest, places, is => by
    simp only [List.mapM_cons, Names.port, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at is
    obtain ⟨_, ⟨type, _, rfl⟩, others, inRest, rfl⟩ := is
    simp [places_of_ports rest inRest]

/-- **The head of a protocol and how its runs end**: at each side with the wire and a value for
each result that the side holds, by the names of the results in order. -/
theorem ends_of_protocol {names : Names I} {item : ProtocolItem} {sizes : List Nat}
    {played : Played I} (is : names.protocol item sizes = some played)
    (enough : item.results.ports.length ≤ Program.returned item) :
    played.roles = item.roles.map (·.name.key) ∧
    played.results.map (fun place => (place.1, place.2.holders)) =
      item.results.ports.map (fun port => (port.name.key, holders none port.held)) ∧
    ∀ (side : Side) (state : State I), ∀ after ∈ support (played.run side state),
      ∃ found : List (Val I.carrier),
        found.length = (played.results.filter (side.holds ·.2.holders)).length ∧
          after.values =
            ((played.results.filter (side.holds ·.2.holders)).map (·.1)).zip found := by
  simp only [Names.protocol, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at is
  obtain ⟨_, _, ports, _, results, inResults, act, _, said, isSaid, rfl⟩ := is
  have spoken := places_of_ports _ inResults
  refine ⟨rfl, spoken, fun side state after there => ?_⟩
  have count : results.length = item.results.ports.length := by
    simpa using congrArg List.length spoken
  have within : results.length ≤ said.length := by
    rw [valuesOf_length _ isSaid, count]
    refine enough.trans (le_of_eq ?_)
    clear * - count
    unfold Program.returned
    generalize item.results.ports = ports at count
    generalize item.body.getLast? = last
    rcases results with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rcases ports with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
      first
      | (simp at count; done)
      | rcases last with _ | statement
        · rfl
        · cases statement with
          | result _ value => first | rfl | (cases value <;> rfl)
          | _ => rfl
  obtain ⟨reached, -, there⟩ := (mem_support_bind_iff _ _ _).mp there
  obtain ⟨filled, inFill, there⟩ := (mem_support_bind_iff _ _ _).mp there
  rw [(mem_support_pure_iff _ _).mp there]
  obtain ⟨found, length, is⟩ := fill_values _ _ _ _ inFill
  rw [List.map_fst_zip within] at length is
  exact ⟨found, length, is⟩

/-- Where values read at the types of some places, one by one, the value of each place reads at its
type. -/
private theorem reads_each {values : Values I} : (places : List (Key × Known)) →
    (∀ place ∈ places, (values.lookup place.1).isSome) →
    ReadsAll I (places.map (·.2.type)) (places.filterMap (values.lookup ·.1)) →
    ∀ place ∈ places, ∀ value, values.lookup place.1 = some value → Reads I place.2.type value
  | [], _, _, _, member, _, _ => nomatch member
  | first :: rest, there, reads, place, member, value, is => by
    obtain ⟨here, isHere⟩ := Option.isSome_iff_exists.mp (there first List.mem_cons_self)
    rw [List.filterMap_cons, isHere, List.map_cons, readsAll_cons] at reads
    rcases List.mem_cons.mp member with rfl | member
    · rw [isHere] at is
      exact Option.some.inj is ▸ reads.1
    · exact reads_each rest (fun place member => there place (List.mem_cons_of_mem _ member))
        reads.2 place member value is

/-- The value that places have together reads at the type that they have together where the value of
each place reads at its type. -/
private theorem reads_of_together {values : Values I} {places : List (Key × Known)}
    (there : ∀ place ∈ places, (values.lookup place.1).isSome)
    (reads : Reads I (typeOf places)
      (together .tuple (places.filterMap (values.lookup ·.1)))) :
    ReadsAll I (places.map (·.2.type)) (places.filterMap (values.lookup ·.1)) := by
  match places with
  | [] => exact readsAll_nil I
  | [one] =>
    obtain ⟨value, is⟩ := Option.isSome_iff_exists.mp (there one List.mem_cons_self)
    simp only [List.filterMap_cons, is, List.filterMap_nil] at reads ⊢
    exact (readsAll_cons I).mpr ⟨reads, readsAll_nil I⟩
  | one :: other :: rest =>
    obtain ⟨value, is⟩ := Option.isSome_iff_exists.mp (there one List.mem_cons_self)
    obtain ⟨value', is'⟩ := Option.isSome_iff_exists.mp
      (there other (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [List.filterMap_cons, is, is'] at reads ⊢
    exact reads

/-- Values that are given by the names of places read at the types of the places where each of them
does, if the names are different ones. -/
private theorem readsAll_of_each : (places : List (Key × Known)) → (found : List (Val I.carrier)) →
    found.length = places.length → (places.map (·.1)).Nodup →
    (∀ place ∈ places, ∀ value, ((places.map (·.1)).zip found).lookup place.1 = some value →
      Reads I place.2.type value) →
    ReadsAll I (places.map (·.2.type)) found
  | [], [], _, _, _ => readsAll_nil I
  | place :: places, value :: found, length, apart, each => by
    rw [List.map_cons, List.nodup_cons] at apart
    refine (readsAll_cons I).mpr ⟨each place List.mem_cons_self value (by simp), ?_⟩
    refine readsAll_of_each places found (Nat.succ.inj length) apart.2 fun other member value is =>
      each other (List.mem_cons_of_mem _ member) value ?_
    have differs : other.1 ≠ place.1 := fun same =>
      apart.1 (same ▸ List.mem_map_of_mem (f := (·.1)) member)
    simpa [List.lookup_cons, beq_false_of_ne differs] using is

/-- Each of some names has a value in a list that has one for each. -/
private theorem lookup_isSome : (names : List Key) → (found : List (Val I.carrier)) →
    found.length = names.length → ∀ name ∈ names, ((names.zip found).lookup name).isSome
  | [], _, _, _, member => nomatch member
  | first :: names, value :: found, length, name, member => by
    rw [List.zip_cons_cons, List.lookup_cons]
    split
    · rfl
    · next differs =>
      refine lookup_isSome names found (Nat.succ.inj length) name ?_
      exact (List.mem_cons.mp member).resolve_left (by simpa using differs)

/-- Where the values made of some things read at the types made of them, each does. -/
private theorem reads_of_maps {α : Type} {type : α → GroundTy} {value : α → Val I.carrier} :
    (all : List α) → ReadsAll I (all.map type) (all.map value) →
      ∀ one ∈ all, Reads I (type one) (value one)
  | first :: rest, reads, one, member => by
    obtain ⟨here, reads⟩ := (readsAll_cons I).mp reads
    rcases List.mem_cons.mp member with rfl | member
    · exact here
    · exact reads_of_maps rest reads one member

/-- How many numbers the code of a program has: the sizes of the protocol, and where roles run an
address for each role. -/
def Program.counts (sizes roles : Nat) : Program → Nat
  | .live _ => sizes + roles
  | .decision => sizes

/-- A state is one that the program can give where it has a value of its type for each result that
the side holds. -/
private theorem after_of_held {program : Program} {count : Nat}
    {protocol : List Nat → Option (Played I)} {numbers : List Nat} {after : State I}
    {places : List (Key × Known)}
    (held : program.held count protocol numbers = places)
    (typed : ElAll I.carrier (places.map (·.2.type)))
    (is : after.values = (places.map (·.1)).zip (encodeAll I.carrier _ typed)) :
    ∃ answer, program.after count protocol numbers answer = after := by
  subst held
  exact ⟨(after.wire, typed), by rw [Program.after, ← is]⟩

/-- **What the line of a program of a protocol says of a call of it.** The protocol has the head
that the text gives it and the wire that the code has, its run is a call of the program, and what
the program does the code does too. -/
theorem called_protocol {names before : Names I} {item : ProtocolItem} {name : Key} {count : Nat}
    {code : Resolved} {signature : Signature} {means : Meaning I} (program : Program)
    (signed : code.signature = signature) (fits : program.fits item = true)
    (counted : item.naturals.length = count)
    (counts : signature.naturals = program.counts count item.roles.length)
    (isMeans : meaning I code = means)
    (there : protocolNamed names name = some (count, before.protocol item))
    (line : names.Says ⟨program.subject name, some code⟩) :
    ∃ (run : List Nat → Side → State I → Process I (State I))
      (process : (numbers : List Nat) → ElAll I.carrier (parametersOf signature numbers) →
        Process I (program.Answer count (headed before item program signature run) numbers)),
      code.checked vocabulary = true ∧
      (count, before.protocol item) =
        (count, calledAs program (headed before item program signature run)) ∧
      Alike signature.naturals (parametersOf signature) process
        (program.asked count (headed before item program signature run))
        (program.after count (headed before item program signature run))
        means (program.answered count (headed before item program signature run)) := by
  subst signed isMeans
  obtain ⟨_, ⟨⟩, checked, holds⟩ := line
  have only sizes (other : sizes.length ≠ count) : before.protocol item sizes = none := by
    simp [Names.protocol, Names.at, counted, Ne.symm other]
  simp only [Program.fits, Bool.and_eq_true, decide_eq_true_eq] at fits
  obtain ⟨⟨apart, enough⟩, within⟩ := fits
  let run (sizes : List Nat) : Side → State I → Process I (State I) :=
    ((before.protocol item sizes).map (·.run)).getD fun _ _ => exit .fault
  have same : headed before item program code.signature run = before.protocol item := by
    funext sizes
    by_cases length : sizes.length = count
    · obtain ⟨played, found, wired⟩ : ∃ played, before.protocol item sizes = some played ∧
          program.wire code.signature item.roles.length sizes = played.wire := by
        cases program with
        | live group =>
          obtain ⟨said, isSaid, -, isResult, -⟩ := holds
            (sizes ++ List.replicate item.roles.length 0) (by simp [counts, Program.counts, length])
          obtain ⟨played, found, result, -, -⟩ := subject_of_program (.live group) there only isSaid
          rw [← length, List.take_left] at found
          refine ⟨played, found, ?_⟩
          simp only [Program.wire, ← isResult, result]
        | decision =>
          obtain ⟨said, isSaid, parameters, -, -⟩ := holds sizes
            (by simp [counts, Program.counts, length])
          obtain ⟨played, found, -, isParameters, -⟩ :=
            subject_of_program .decision there only isSaid
          rw [← length, List.take_length] at found
          refine ⟨played, found, ?_⟩
          simp only [Program.wire, ← parameters, isParameters]
      have runs : run sizes = played.run := by
        simp only [run, found, Option.map_some, Option.getD_some]
      rw [found]
      simp only [Names.protocol, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
        Option.some.injEq] at found
      obtain ⟨_, isAt, _, isPorts, _, isResults, _, _, _, _, rfl⟩ := found
      simp only [headed, isAt, isPorts, isResults, runs, wired, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
    · simp [only sizes length, headed, Names.at, counted, Ne.symm length]
  refine ⟨run, ?_⟩
  rw [same, calledAs_eq]
  simp only [checked, true_and]
  refine alike_of_each fun numbers values length => ?_
  obtain ⟨said, isSaid, -, isResult, gives⟩ := holds numbers length
  obtain ⟨played, found, result, -, given⟩ := subject_of_program program there only isSaid
  obtain ⟨roles, spoken, ends⟩ := ends_of_protocol found enough
  have holding : (program.side played.roles (numbers.drop count)).holds =
      (program.side [] []).holds := by cases program <;> rfl
  have held : program.held count (before.protocol item) numbers =
      played.results.filter ((program.side [] []).holds ·.2.holders) := by
    simp only [Program.held, found]
  have answered answer : program.answered count (before.protocol item) numbers answer =
      program.value played (program.after count (before.protocol item) numbers answer) := by
    unfold Program.answered
    split <;> simp_all
  -- Every state after the program is one of what the program can give.
  obtain ⟨process, is⟩ := exists_process (program.after count (before.protocol item) numbers)
    (program.asked count (before.protocol item) numbers (encodeAll I.carrier _ values))
    fun after isAfter => by
      -- What the code gives of it reads.
      have reads := reads_of_meaning checked length values (program.value played after) (by
        rw [← gives, given]
        rw [support_map]
        exact ⟨after, isAfter, rfl⟩)
      rw [← isResult, result] at reads
      have each : ∀ party ∈ program.parties played.roles, Reads I
          (Text.heldType played.results party) (pack played.results after.values party) := by
        cases program with
        | live group =>
          obtain ⟨-, reads⟩ := (readsAll_cons I).mp reads
          obtain ⟨first, reads⟩ := (readsAll_cons I).mp reads
          obtain ⟨rest, -⟩ := (readsAll_cons I).mp reads
          intro party member
          rcases List.mem_cons.mp member with rfl | member
          · exact first
          · exact reads_of_maps _ rest party member
        | decision =>
          intro party member
          rw [List.mem_singleton.mp member]
          exact reads
      simp only [Program.asked, found, Demonstrandum.Text.there, inScope, orEnd,
        pure_bind] at isAfter
      obtain ⟨state, -, isAfter⟩ := (mem_support_bind_iff _ _ _).mp isAfter
      obtain ⟨values', length', is⟩ := ends _ _ after isAfter
      rw [holding] at length' is
      -- Each result that the side holds reads at its type.
      have different : ((played.results.filter ((program.side [] []).holds ·.2.holders)).map
          (·.1)).Nodup := by
        refine (List.filter_sublist.map _).nodup ?_
        have names := congrArg (List.map (·.1)) spoken
        rw [List.map_map, List.map_map] at names
        exact names ▸ apart
      have value place (member : place ∈ played.results)
          (holds : (program.side [] []).holds place.2.holders = true) :
          (after.values.lookup place.1).isSome := by
        have among : place ∈ played.results.filter
            ((program.side [] []).holds ·.2.holders) := List.mem_filter.mpr ⟨member, holds⟩
        exact is ▸ lookup_isSome _ _ (by simpa using length') _ (List.mem_map_of_mem among)
      obtain ⟨typed, written⟩ := writtenAll_of_reads (readsAll_of_each _ values' length' different
        fun place member value' isValue => by
          obtain ⟨member, holds⟩ := List.mem_filter.mp member
          have party : place.2.holders ∈ program.parties played.roles := by
            have named : (place.1, place.2.holders) ∈ item.results.ports.map
                fun port => (port.name.key, holders none port.held) :=
              spoken ▸ List.mem_map_of_mem member
            obtain ⟨port, isPort, same⟩ := List.mem_map.mp named
            have fits := List.all_eq_true.mp within port isPort
            rw [(Prod.mk.inj same).2, ← roles] at fits
            simpa [holds] using fits
          refine reads_each (played.results.filter (·.2.holders = place.2.holders))
            (fun other member => ?_) (reads_of_together (fun other member => ?_) (each _ party))
            place (List.mem_filter.mpr ⟨member, by simp⟩) value' (is ▸ isValue) <;>
          · obtain ⟨member, same⟩ := List.mem_filter.mp member
            exact value other member (of_decide_eq_true same ▸ holds))
      exact after_of_held held typed (written ▸ is)
  refine ⟨process, is, ?_⟩
  rw [← gives, given, is, Functor.map_map]
  exact congrArg (· <$> process) (funext fun answer => (answered answer).symm)

/-! ## Code over what is called in it -/

/-- What a definition with these fillers means, where what fills its slots means this. -/
def meaningOver (I : Interpretation vocabulary) (code : Def) (naturals : Nat)
    (families : List Ty) (slots : List (Meaning I × List Size))
    (packages : List (ResolvedPackage × List Size)) : Meaning I := fun numbers values =>
  if naturals ≤ numbers.length then
    eval I
      ⟨families.map (Ty.family (numbers.take naturals) [] []),
        slots.map fun slot => fun given values =>
          match slot.2.mapM (sized (numbers.take naturals) []) with
          | .ok sizes => slot.1 (sizes ++ given) values
          | .error which => exit which,
        packageMeanings I (numbers.take naturals) packages⟩
      code (numbers.drop naturals) values
  else exit .fault

theorem meaning_eq_over (code : Def) (naturals : Nat) (families : List Ty)
    (interfaces : List (List OperationKey)) (slots : List (Resolved × List Size))
    (packages : List (ResolvedPackage × List Size)) :
    meaning I (.mk code naturals families interfaces slots packages) =
      meaningOver I code naturals families (slots.map fun slot => (meaning I slot.1, slot.2))
        packages := by
  funext numbers values
  simp only [meaning, meaningOver, meanings_eq_map, List.map_map, Function.comp_def]
  rfl

/-- Code passes its check where it passes over its fillers, and these pass theirs. -/
theorem checked_of_fillers {code : Def} {naturals : Nat} {families : List Ty}
    {interfaces : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    (own : (vocabulary.holds code.vocabulary && passed (code.check false) &&
      code.toHeader.fits vocabulary naturals families interfaces slots packages) = true)
    (filled : checkedAll vocabulary false slots = true)
    (packaged : checkedPackages vocabulary false packages = true) :
    (Resolved.mk code naturals families interfaces slots packages).checked vocabulary = true := by
  rw [Resolved.checked, own, filled, packaged]
  rfl

theorem checkedAll_cons {filler : Resolved} {leading : List Size}
    {rest : List (Resolved × List Size)} (first : filler.checked vocabulary = true)
    (others : checkedAll vocabulary false rest = true) :
    checkedAll vocabulary false ((filler, leading) :: rest) = true := by
  rw [checkedAll, first, others]
  rfl

/-! ## A line over what is called in it -/

/-- A list with another thing beside a name, at the first place that has the name. -/
def replaced {α : Type} (name : Key) (new : α) : List (Key × α) → List (Key × α)
  | [] => []
  | (other, old) :: rest =>
    if name = other then (other, new) :: rest else (other, old) :: replaced name new rest

/-- What a text says of a subject, where it declares this protocol alone. -/
def ofProtocol (name : Key) (declared : Nat × (List Nat → Option (Played I)))
    (subject : Subject) : List Nat → Option (Defined I) :=
  Names.subject { operators := [], protocols := [(name, declared)] } subject

/-- The protocol that a subject is of. -/
def protocolOf : Subject → Option Key
  | .definition _ => none
  | .live name _ | .heard name | .decision name => some name

/-- The program of a protocol, by its name and its head, that runs where a subject of another one
calls it and each role plays the one of its name. What roles do there is what they do in a line of
the protocol where the two have the same roles. What verifiers hear is what they do. -/
def calledFrom (caller : ProtocolItem) (name : Key) (item : ProtocolItem) : Subject → Option Subject
  | .live _ group =>
    if caller.roles.map (·.name.key) = item.roles.map (·.name.key) then some (.live name group)
    else none
  | .heard _ => some (.live name (verifiersOf item))
  | .decision _ => some (.decision name)
  | .definition _ => none

theorem subject_of_definition {names : Names I} {name : Key}
    {declared other : List Nat → Option (Defined I)}
    (there : definitionNamed names name = some declared) (same : declared = other) :
    names.subject (.definition name) = other := by
  funext naturals
  rw [Names.subject, show names.definitions.lookup name = _ from there, same]
  rfl

theorem subject_of_protocol {names : Names I} {subject : Subject} {name : Key}
    {declared other : Nat × (List Nat → Option (Played I))}
    (there : protocolNamed names name = some declared) (same : declared = other)
    (of : protocolOf subject = some name) :
    names.subject subject = ofProtocol name other subject := by
  subst same
  have there : names.protocols.lookup name = some declared := there
  have here : List.lookup name [(name, declared)] = some declared := by simp
  funext naturals
  cases subject with
  | definition => cases of
  | live | heard | decision =>
    cases of
    simp only [ofProtocol, Names.subject, there, here]

/-- **What is said meets a meaning** at a signature: at all naturals that the signature can take it
has the types of the signature, and at all arguments of these types it gives what the meaning
gives. -/
def Meets (signature : Signature) (said : List Nat → Option (Defined I))
    (means : Meaning I) : Prop :=
  ∀ naturals, naturals.length = signature.naturals →
    ∃ defined, said naturals = some defined ∧
      defined.parameters = parametersOf signature naturals ∧
      defined.result = signature.result.eval naturals [] [] ∧
      ∀ arguments : ElAll I.carrier (parametersOf signature naturals),
        defined.gives (encodeAll I.carrier _ arguments) =
          means naturals (encodeAll I.carrier _ arguments)

/-- A line holds where what the text says of its subject meets what its code means. -/
theorem says_of {names : Names I} {subject : Subject} {code : Resolved} {signature : Signature}
    {said : List Nat → Option (Defined I)} {means : Meaning I} (signed : code.signature = signature)
    (checked : code.checked vocabulary = true) (one : names.subject subject = said)
    (other : meaning I code = means) (meets : Meets signature said means) :
    names.Says ⟨subject, some code⟩ := by
  subst signed one other
  exact ⟨code, rfl, checked, meets⟩

end

end DemonstrandumTests.Text
