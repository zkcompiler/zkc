module

public import Demonstrandum.Bridge.Line.Transport
public import Demonstrandum.Semantics.Format
public import Demonstrandum.Theory.Oracle.Kinds

/-!
# A chunk read at a type, the interaction at names at chunks, and a decision with a handler

A message of the line is a chunk of bytes or a commitment. Read at a ground type, a chunk is the
value that the format at the profile reads, where it holds no handle, and a commitment is a
handle of its label (`heardChunk`); at the type of a handle of one label nothing else is read
(`heardChunk_handle`). A hearer and a decision of code at chunks are an interaction at names: the
hearer's values are read from chunks inside its hearing, and the decision reads the claim and the
view (`namesOf`); the view that a result of a speaking group gives is its first item
(`givenView`). Where the formats accept nothing but what they write, two chunks that read as
one value of a type are one chunk (`chunkReader_injective`).

A decision with a handler (`decideWith`) is a map of the monad: a value stays a value
(`decideWith_pure`), a failure a failure (`decideWith_failure`), and a query is the handler's
answer followed by the rest (`decideWith_query_bind`). A query at a name, decided by position on a
table, is the query at the handle that the table has there (`decideWith_byPosition_bind`).

Chunks at a place are heard at names as the kind that the interaction at names hears there says
(`namedPlace`): a plain chunk as itself, a commitment as a handle named by the handles before it.
Once the interaction at names has ended at a place, every later place is heard as it is
(`namedPlace_ended`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## A chunk read at a type, and the interaction at names -/

section Values

variable {v : Vocabulary} (I : Interpretation v)

/-- A heard value at chunks read at a type: a plain chunk by the format at the profile, where
what it reads as holds no handle, and a commitment as a handle of its label. -/
def heardChunk (profile : Nat) : Reader I (Heard (List UInt8) OracleLabel (Name OracleLabel)) :=
  fun type heard =>
    match heard with
    | .plain chunk => (chunkReader I profile type chunk).filter fun value =>
        !(encode I.carrier type value).holdsHandle
    | .oracle label name =>
      decode I.carrier type (.handle label.kind label.naturals label.types name)

/-- At the type of a handle of a label, a plain chunk reads as nothing, and so does a commitment
of another label. -/
theorem heardChunk_handle (profile : Nat) (label : OracleLabel)
    (heard : Heard (List UInt8) OracleLabel (Name OracleLabel))
    (other : heard.kind ≠ some label) :
    heardChunk I profile (.handle label.kind label.naturals label.types) heard = none := by
  cases heard with
  | plain chunk => simp [heardChunk, chunkReader, readValue]
  | oracle found name =>
    show decode I.carrier _ (.handle found.kind found.naturals found.types name) = none
    cases read : decode I.carrier (.handle label.kind label.naturals label.types)
        (.handle found.kind found.naturals found.types name) with
    | none => rfl
    | some value =>
      have same := decode_handle (carrier := I.carrier) _ (by rw [read]; rfl)
      refine absurd ?_ other
      obtain ⟨kind, naturals, types⟩ := found
      obtain ⟨kind', naturals', types'⟩ := label
      simp only [GroundTy.handle.injEq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      rfl

/-- **The interaction at names of a hearer and a decision of code, at chunks**: the hearer's
values read from chunks inside its hearing, as the line's interaction reads them. -/
noncomputable def namesOf (profile : Nat) (hearer decision : Resolved) (naturals : List Nat)
    (claim : GroundTy) :
    NamedInteraction (List UInt8) OracleLabel (CoinTypeOf v) (CoinOf I) (QueryPosition I)
      (AnswerOf I) (El I.carrier claim) (Val I.carrier) (Val I.carrier) where
  hearing stated := hearingOfBy I (heardChunk I profile)
    (meaning I hearer naturals [encode I.carrier claim stated])
  decision stated view :=
    decidingOf I (meaning I decision naturals [encode I.carrier claim stated, view])

/-- The view that a result of the speaking group gives: its first item. -/
def givenView : Val I.carrier → Val I.carrier
  | .tuple (first :: _) => first
  | other => other

end Values

/-- Where the formats at the profile accept nothing but what they write, two chunks that are
exactly one value of a type are one chunk. -/
theorem chunkReader_injective {v : Vocabulary} (I : Interpretation v) (profile : Nat)
    (canonical : I.formats.canonical profile) (type : GroundTy)
    (first second : List UInt8) (value : El I.carrier type)
    (readFirst : chunkReader I profile type first = some value)
    (readSecond : chunkReader I profile type second = some value) : first = second := by
  have whole : ∀ chunk, chunkReader I profile type chunk = some value →
      readValue I.formats profile type chunk = some (value, []) := by
    intro chunk read
    unfold chunkReader at read
    split at read
    · rename_i found same
      obtain rfl := Option.some.inj read
      exact same
    · exact nomatch read
  exact readValue_injective I.formats profile canonical type first second value []
    (whole first readFirst) (whole second readSecond)

/-! ## A decision with a handler -/

/-- A value, decided with any handler, is the value. -/
theorem decideWith_pure {ι κ : Type} {asks : OracleSpec.{0, 0} ι} {into : OracleSpec.{0, 0} κ}
    {α : Type} (handler : QueryImpl asks (OptionT (OracleComp into))) (value : α) :
    decideWith handler (pure value) = pure value := by
  apply OptionT.ext
  simp [decideWith]

/-- A query and then a decision, decided with a handler, is the handler's answer and then the
rest decided with the handler. -/
theorem decideWith_query_bind {ι κ : Type} {asks : OracleSpec.{0, 0} ι}
    {into : OracleSpec.{0, 0} κ} {α : Type}
    (handler : QueryImpl asks (OptionT (OracleComp into))) (asked : ι)
    (next : asks.Range asked → OptionT (OracleComp asks) α) :
    decideWith handler (OptionT.lift (liftM (asks.query asked)) >>= next) =
      handler asked >>= fun answer => decideWith handler (next answer) := by
  apply OptionT.ext
  have left : (OptionT.lift (liftM (asks.query asked)) >>= next).run =
      liftM (asks.query asked) >>= fun answer => (next answer).run := by
    rw [OptionT.run_bind, OptionT.run_lift]
    simp only [Option.elimM, bind_assoc, pure_bind, Option.elim_some]
  have stepped : simulateQ handler
        (liftM (asks.query asked) >>= fun answer => (next answer).run) =
      handler asked >>= fun answer => simulateQ handler (next answer).run := by
    rw [simulateQ_query_bind]
    rfl
  simp only [decideWith, OptionT.run_mk]
  rw [left, stepped, OptionT.run_bind, OptionT.run_bind]
  simp only [Option.elimM, map_bind]
  refine bind_congr fun outcome => ?_
  cases outcome <;> simp

/-- A query at a name, decided by position on a table: no result at a name past the table or at a
handle of another label, and otherwise the query at the handle and then the rest. -/
theorem decideWith_byPosition_bind {Label : Type} [DecidableEq Label]
    {Handle Position Reply : Label → Type} {α : Type} (table : Handles Label Handle)
    (label : Label) (name : Nat) (position : Position label)
    (next : Reply label → OptionT (OracleComp (Queries Label (Name Label) Position Reply)) α) :
    (decideWith (byPosition table) (OptionT.lift (liftM
      ((Queries Label (Name Label) Position Reply).query ⟨label, name, position⟩)) >>= next)).run =
      match table[name]? with
      | none => pure none
      | some ⟨found, handle⟩ =>
        if same : found = label then
          liftM ((Queries Label Handle Position Reply).query ⟨label, same ▸ handle, position⟩) >>=
            fun reply => (decideWith (byPosition table) (next reply)).run
        else pure none := by
  erw [decideWith_query_bind]
  simp only [byPosition]
  cases table[name]? with
  | none => simp
  | some entry =>
    obtain ⟨found, handle⟩ := entry
    by_cases same : found = label
    · subst found
      simp only [↓reduceDIte, OptionT.run_bind, OptionT.run_lift, Option.elimM,
        bind_assoc, pure_bind, Option.elim_some]
    · simp [same]

/-- A failure, decided with any handler, is a failure. -/
theorem decideWith_failure {ι κ : Type} {asks : OracleSpec.{0, 0} ι}
    {into : OracleSpec.{0, 0} κ} {α : Type}
    (handler : QueryImpl asks (OptionT (OracleComp into))) :
    decideWith handler (failure : OptionT (OracleComp asks) α) = failure := by
  apply OptionT.ext
  simp [decideWith]

/-- What is heard at names over chunks. -/
abbrev NamedChunk := Heard (List UInt8) OracleLabel (Name OracleLabel)

section Places

variable (kindAt : List NamedChunk → Option (Option OracleLabel))

/-- The named values heard after one more chunk: where the interaction at names still hears,
the chunk as a plain value or as a handle of the kind at the place, named by the handles
before it; where it has ended, no more. -/
def namedStep (seen : List NamedChunk) (said : List UInt8) : List NamedChunk :=
  match kindAt seen with
  | none => seen
  | some none => seen ++ [.plain said]
  | some (some label) => seen ++ [.oracle label (Heard.handles seen).length]

/-- **The named values that chunks at a place are heard as**, by the kind that the interaction
at names hears at each place. -/
def namedPlace (place : List (List UInt8)) : List NamedChunk :=
  place.foldl (namedStep kindAt) []

/-- The named values of a place with one more chunk. -/
theorem namedPlace_snoc (place : List (List UInt8)) (said : List UInt8) :
    namedPlace kindAt (place ++ [said]) = namedStep kindAt (namedPlace kindAt place) said := by
  simp only [namedPlace, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Where the interaction at names has ended at a place, the named values of every later place
are the same. -/
theorem namedPlace_ended (place : List (List UInt8))
    (ended : kindAt (namedPlace kindAt place) = none) :
    ∀ later : List (List UInt8), namedPlace kindAt (place ++ later) = namedPlace kindAt place
  | [] => by rw [List.append_nil]
  | said :: later => by
    have step : namedPlace kindAt (place ++ [said]) = namedPlace kindAt place := by
      rw [namedPlace_snoc, namedStep, ended]
    rw [show place ++ said :: later = (place ++ [said]) ++ later by simp,
      namedPlace_ended (place ++ [said]) (by rw [step]; exact ended) later, step]

end Places

end

end Demonstrandum
