module

public import Quod.Frontend.Unit

/-!
# The kinds of oracle message that a text declares

A text declares a kind of oracle message by the function that reads a message of it:
`kind entries = sequence::item<4, nat>`. A reader takes a message and what it is asked at, and gives
the answer. So its two parameters and its result, at the static arguments that the line writes, are
the types of a message, of a question and of an answer, and the line says nothing of them itself
(`declaredKind`). A kind can have static naturals, as in
`kind words<k: nat> = sequence::item<2 ^ k, nat>`.

A reader is a function of the language or of a unit, and no definition of the text: a vocabulary
names it, and a vocabulary holds no code. The lines stand after those with `use` and before every
other, so all declarations of a text have one vocabulary, what its units declare and its kinds. That
vocabulary passes the check of a vocabulary (`sound_of_withKinds`), which asks of a kind that its
messages, its questions and its answers are data, and that its reader has a value at each question
and is no function of statements alone. A line that breaks this is refused by the rule that it
breaks (`kindRules`).

A kind has no meaning of its own: what an answer is, the reader says. So a text can declare one, as
it cannot a primitive type, a primitive function or an operation, whose meanings are given in Lean.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- Whether static arguments depend on the static natural at a position. -/
def _root_.Quod.Datum.StaticArgs.dependOn (arguments : StaticArgs) (position : Nat) : Bool :=
  (arguments.naturals.map Ty.bounded ++ arguments.families).any (dependsOn · position)

/-- What is asked of a kind and of its reader, each with the rule that a text is told: that the
reader has an answer at each question, is not for statements alone and takes these static arguments,
that no oracle message is held, and that the type of an answer has a value by its form. -/
def kindRules (vocabulary : Vocabulary) (reader : FunctionDecl) (kind : KindDecl) :
    List (Bool × Rule) :=
  [(!reader.guarded, .declines),
   (!reader.statementOnly, .statementsAlone),
   (kind.isData, .oracleInside),
   (kind.answer.inhabited fun position => kind.statics.types[position]?.isSome, .emptyAnswer),
   (reader.readsAs vocabulary kind, .readerType)]

/-- **The kind that a line declares.** Each of its static naturals makes a difference to it: the
reader is given it. The kind and the reader keep to the rules of a kind (`kindRules`). -/
def declaredKind (environment : Environment) (item : KindItem) : Except Refusal KindDecl := do
  let scope ← environment.scope item.name item.naturals
  match item.reader with
  | .use name statics none =>
    match environment.vocabulary.functionInScope? name.key with
    | none => refuse name.position (.unknown .function)
    | some reader =>
      let given ← staticsOf environment scope name.position reader.statics.naturals
        (reader.statics.families.map (·.arity)) statics
      let written := Ty.instantiate given.naturals given.families
      match reader.parameters.map written with
      | [payload, index] =>
        match item.naturals.zipIdx.find? fun (_, place) => !given.dependOn place with
        | some (natural, _) => refuse natural.position .constant
        | none =>
          let kind : KindDecl := {
            key := item.name.key
            statics := ⟨item.naturals.length, []⟩
            payload
            index
            answer := written reader.result
            read := name.key
            readArgs := given }
          match (kindRules environment.vocabulary reader kind).find? (!·.1) with
          | some (_, rule) => refuse name.position rule
          | none => return kind
      | _ => refuse name.position .reader
  | other => refuse other.position .reader

/-- The declarations around a text with one more kind of its own. Its name is not in use, and its
query has the name of no operation of a unit. The vocabulary with the kind passes the check, or the
text is refused at the reader. -/
def Environment.withKind (environment : Environment) (item : KindItem) :
    Except Refusal Environment :=
  if environment.names.contains item.name.key then refuse item.name.position .used
  else if environment.vocabulary.operations.any (·.key = .declared (queryName item.name.key)) then
    refuse item.name.position .twoOperations
  else do
    let kind ← declaredKind environment item
    match inserted (·.key) kind environment.vocabulary.kinds with
    | .error _ => refuse item.name.position .used
    | .ok kinds =>
      let vocabulary := { environment.vocabulary with kinds }
      match vocabulary.check with
      | .error why => refuse item.reader.position (.check why)
      | .ok _ => return { environment with vocabulary, kinds := environment.kinds ++ [kind] }

/-- The declarations around a text with its own kinds. -/
def Environment.withKinds : Environment → List KindItem → Except Refusal Environment
  | environment, [] => .ok environment
  | environment, first :: rest => do withKinds (← environment.withKind first) rest

/-! ## What the lines give -/

/-- **What a line says of a kind**: its name, how many static naturals it has, and the function that
reads its messages. This says nothing of the static arguments that the reader is given. -/
structure KindItem.Says (item : KindItem) (kind : KindDecl) : Prop where
  key : kind.key = item.name.key
  naturals : kind.statics = ⟨item.naturals.length, []⟩
  read : ∃ name statics, item.reader = .use name statics none ∧ kind.read = name.key

theorem says_of_declaredKind {environment : Environment} {item : KindItem} {kind : KindDecl}
    (accepted : declaredKind environment item = .ok kind) : item.Says kind := by
  obtain ⟨scope, -, accepted⟩ := of_bind accepted
  split at accepted
  case h_2 => nomatch accepted
  next name statics reader =>
    split at accepted
    · nomatch accepted
    obtain ⟨given, -, accepted⟩ := of_bind accepted
    dsimp only at accepted
    split at accepted
    case h_2 => nomatch accepted
    split at accepted
    · nomatch accepted
    split at accepted
    · nomatch accepted
    · cases accepted
      exact ⟨rfl, rfl, name, statics, reader, rfl⟩

/-- What a line adds: the kind that it says, among the kinds of the text and in the vocabulary,
which passes the check with it. -/
theorem of_withKind {environment made : Environment} {item : KindItem}
    (accepted : environment.withKind item = .ok made) :
    ∃ kind kinds, item.Says kind ∧
      inserted (·.key) kind environment.vocabulary.kinds = .ok kinds ∧
      made = { environment with
        vocabulary := { environment.vocabulary with kinds }
        kinds := environment.kinds ++ [kind] } ∧
      made.vocabulary.check = .ok () := by
  unfold Environment.withKind at accepted
  split at accepted
  · nomatch accepted
  split at accepted
  · nomatch accepted
  obtain ⟨kind, declared, accepted⟩ := of_bind accepted
  split at accepted
  · nomatch accepted
  next kinds there =>
    dsimp only at accepted
    split at accepted
    · nomatch accepted
    next passes =>
      cases accepted
      exact ⟨kind, kinds, says_of_declaredKind declared, there, rfl, passes⟩

theorem sound_of_withKind {environment made : Environment} {item : KindItem}
    (before : environment.Sound) (accepted : environment.withKind item = .ok made) :
    made.Sound := by
  obtain ⟨kind, kinds, -, -, rfl, passes⟩ := of_withKind accepted
  exact ⟨passes, before.meanings, before.each⟩

/-- **What the units of a text and its kinds declare together passes the check of a vocabulary.** An
operator of the units stands for a function that is declared there, and for one alone on two values
of given types. -/
theorem sound_of_withKinds : ∀ {items : List KindItem} {environment made : Environment},
    environment.Sound → environment.withKinds items = .ok made → made.Sound
  | [], _, _, before, accepted => by cases accepted; exact before
  | _ :: _, _, _, before, accepted => by
    obtain ⟨next, first, accepted⟩ := of_bind accepted
    exact sound_of_withKinds (sound_of_withKind before first) accepted

/-- **The kinds of a text are those of its lines**: there are as many, and each is what the line in
its place says. The vocabulary has them among its kinds. Everything else around the text is as it is
without them, the operators of the units too. -/
theorem of_withKinds : ∀ {items : List KindItem} {environment made : Environment},
    environment.withKinds items = .ok made →
      ∃ own kinds, own.length = items.length ∧
        (∀ entry ∈ items.zip own, entry.1.Says entry.2) ∧
        together (·.key) environment.vocabulary.kinds own = .ok kinds ∧
        made = { environment with
          vocabulary := { environment.vocabulary with kinds }
          kinds := environment.kinds ++ own }
  | [], _, _, accepted => by
    cases accepted
    exact ⟨[], _, rfl, fun _ none => (List.not_mem_nil none).elim, rfl, by rw [List.append_nil]⟩
  | _ :: _, _, _, accepted => by
    obtain ⟨next, first, accepted⟩ := of_bind accepted
    obtain ⟨kind, _, here, there, rfl, -⟩ := of_withKind first
    obtain ⟨own, kinds, many, says, all, rfl⟩ := of_withKinds accepted
    refine ⟨kind :: own, kinds, congrArg Nat.succ many, fun entry member => ?_, ?_,
      by rw [List.append_assoc]; rfl⟩
    · rcases List.mem_cons.mp member with rfl | later
      · exact here
      · exact says entry later
    · simp only [together, there, bind, Except.bind]
      exact all

end

end Quod.Frontend
