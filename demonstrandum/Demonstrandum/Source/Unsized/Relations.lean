module

public import Demonstrandum.Source.Law.Round.LastCoin
public import Demonstrandum.Source.Law.Sound.Before
public import Demonstrandum.Source.Round.Record
public import Demonstrandum.Source.Unsized.Callees
public import Demonstrandum.Source.Unsized.Round
import Demonstrandum.Source.Law.Whole.Called

/-!
# Relations at typed values

An author states a relation of typed values, and a rule at a node asks for one of values in scope.
Here a relation is read at the typed values that stand at positions (`HeldAt`), evidence at every
typed value is evidence at those relations (`exportHeldAt`), and the relation before a node gives
the one after it where a fact says what the node computes (`of_shared`, `of_own`, `of_perform`,
`of_invoke`, `of_loop`).

`Evidence` is evidence of a protocol at sizes, from a relation of its typed claim to one of its
typed output. It comes from an author's part of a round that calls nothing (`Evidence.ofArgument`,
and `Evidence.ofFew` where the last block of coins decides), or from the rules at the nodes of a
protocol that calls others (`Evidence.ofNodes`).
-/

@[expose] public section

namespace Demonstrandum.Source.Round

open Quod.Datum

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- A relation at a type, of a value of a type that equals it. -/
def along {type other : GroundTy} (same : type = other) (relation : El I.carrier other → Prop)
    (value : El I.carrier type) : Prop :=
  relation (same ▸ value)

/-- A relation that is stated at a type reads a claim of an equal type as it does one of its own. -/
theorem reads_along {type other : GroundTy} (same : type = other)
    (relation : El I.carrier other → Prop) (value : Val I.carrier) :
    reads I type (along same relation) value () ↔ reads I other relation value () := by
  subst same; rfl

end Demonstrandum.Source.Round

namespace Demonstrandum.Source.Law

open Quod Quod.Datum OracleSpec OracleComp

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-! ## Values at positions -/

/-- What stands at a position among values, where it is a value of a type, is in a relation. -/
def HeldAt (values : List (Val I.carrier)) (position : Nat) (type : GroundTy)
    (relation : El I.carrier type → Prop) : Prop :=
  ∀ typed, values[position]? = some (encode I.carrier type typed) → relation typed

/-- A relation of the typed value that a value is. -/
theorem reads_of {type : GroundTy} {relation : El I.carrier type → Prop} {value : Val I.carrier}
    (each : ∀ typed, value = encode I.carrier type typed → relation typed) :
    Round.reads I type relation value () :=
  fun typed read => each typed (encode_of_decode I.carrier type value typed read).symm

theorem reads_at {type : GroundTy} {relation : El I.carrier type → Prop}
    {typed : El I.carrier type}
    (related : Round.reads I type relation (encode I.carrier type typed) ()) : relation typed :=
  related typed (decode_encode I.carrier type typed)

/-- After a call what was in scope before stands behind the results, the output and the wire. -/
theorem calledScope_older {played : List Bool} {position before : Nat}
    (after : played.length + 2 + before = position) (scope : Scope I Kept)
    (packet : Val I.carrier × Kept) :
    (calledScope played scope packet).1[position]? = scope.1[before]? := by
  subst after
  unfold calledScope
  rw [List.getElem?_append_right (by simp [spread_length]; omega)]
  simp only [List.length_reverse, spread_length]
  rw [show played.length + 2 + before - played.length = before + 1 + 1 by omega]
  rfl

/-- After a call each role has a result. -/
theorem calledScope_result {played : List Bool} {position : Nat}
    (below : position < played.length) (scope : Scope I Kept) (packet : Val I.carrier × Kept) :
    ∃ value, (calledScope played scope packet).1[position]? = some value :=
  ⟨_, List.getElem?_eq_getElem (by
    unfold calledScope
    rw [List.length_append, List.length_reverse, spread_length]
    omega)⟩

/-- In a loop a carried value stands before what is around the loop, the last nearest. -/
theorem carried_at {state scope : List (Val I.carrier)} {count place position : Nat}
    (long : state.length = count) (stands : position + place + 1 = count) :
    (state.reverse ++ scope)[position]? = state[place]? := by
  subst long
  rw [List.getElem?_append_left (by rw [List.length_reverse]; omega),
    List.getElem?_reverse (by omega)]
  congr 1
  omega

/-- In a loop what is around it stands behind the carried values. -/
theorem around_at {state scope : List (Val I.carrier)} {count place position : Nat}
    (long : state.length = count) (stands : position = place + count) :
    (state.reverse ++ scope)[position]? = scope[place]? := by
  subst long
  rw [List.getElem?_append_right (by rw [List.length_reverse]; omega), List.length_reverse]
  congr 1
  omega

/-! ## Evidence at values of a scope -/

section

variable {CoinType : Type} {Coin : CoinType → Type} [DecidableEq CoinType]
  [∀ type, SampleableType (Coin type)] {Transcript : Type}
  {interaction : Interaction Message CoinType Coin (Val I.carrier × Kept) Transcript
    (Val I.carrier × Kept)} {type : GroundTy}
  {valid holds : El I.carrier type → Val I.carrier × Kept → Prop}

/-- **Evidence at relations that read the value at a position**, from evidence at every typed
value: `exportWhereRead` at the position and the type. -/
noncomputable def exportHeldAt (values : List (Val I.carrier)) (position : Nat)
    (each : ∀ typed, Export interaction (fun claim (_ : Unit) => valid typed claim)
      (fun output (_ : Unit) => holds typed output)) :
    Export interaction
      (fun claim (_ : Unit) => HeldAt values position type fun typed => valid typed claim)
      (fun output (_ : Unit) => HeldAt values position type fun typed => holds typed output) :=
  exportWhereRead interaction ((values[position]?).bind (decode I.carrier type))
    (fun typed found => ((each typed).changeInput (fun _ known => known)
      fun _ _ related other here => by
        rw [here, Option.bind_some, decode_encode] at found
        cases found
        exact related).changeOutput (fun _ _ _ known => known)
      fun _ _ _ _ _ _ _ related => by
        obtain ⟨stated, here, reads⟩ := Option.bind_eq_some_iff.mp found
        obtain rfl := encode_of_decode I.carrier type stated typed reads
        exact related typed here)
    fun found _ typed here => by
      rw [here, Option.bind_some, decode_encode] at found
      cases found

theorem exportHeldAt_le (values : List (Val I.carrier)) (position : Nat)
    (each : ∀ typed, Export interaction (fun claim (_ : Unit) => valid typed claim)
      (fun output (_ : Unit) => holds typed output)) {largest : ENNReal}
    (claim : Val I.carrier × Kept) (path : Path Message CoinType Coin)
    (below : ∀ typed, (each typed).error claim path ≤ largest) :
    (exportHeldAt values position each).error claim path ≤ largest :=
  exportWhereRead_le _ claim path _ _ _ fun typed _ => below typed

end

/-! ## From the relation before a node to the one after it -/

section

variable {site : Site I Inner Message Kept} {author : Given I Kept} {path : List Nat}
  {place : Nat} {rest : List LayoutNode} {indices : List Nat} {after : Scope I Kept → Prop}
  {binds : List Bound} {wire : List Ty} {blocks : List LayoutBlock}

/-- A shared step that gives a value binds that value. -/
theorem shared_eq {known : Known I} {step : Process I (Val I.carrier)} {value found : Val I.carrier}
    (gave : (judgedBy I known step).run.join = some found) (gives : step = pure value) :
    value = found := by
  subst gives
  rw [judgedBy_pure] at gave
  exact Option.some.inj gave

/-- After a shared step what it gives stands first. -/
theorem of_shared {action : Action} {scope : Scope I Kept} {value : Val I.carrier}
    (related : beforeAll site author path place (.node (.shared action) binds wire blocks :: rest)
      indices after scope)
    (gives : actionMeaning site.bench indices scope.1 action = pure value) :
    beforeAll site author path (place + 1) rest indices after (value :: scope.1, scope.2) :=
  let ⟨_, gave, held⟩ := related
  shared_eq gave gives ▸ held

/-- After a step of a role's own the empty tuple stands first. -/
theorem of_own {role : Nat} {action : Action} {scope : Scope I Kept}
    (related : beforeAll site author path place (.node (.own role action) binds wire blocks :: rest)
      indices after scope) :
    beforeAll site author path (place + 1) rest indices after (.tuple [] :: scope.1, scope.2) :=
  related

/-- So it does after an operation of a role, as a sample is one. -/
theorem of_perform {role : Nat} {type : Ty} {key : OperationKey} {statics : StaticArgs}
    {arguments : List Nat} {scope : Scope I Kept}
    (related : beforeAll site author path place (.node (.perform role type key statics arguments)
      binds wire blocks :: rest) indices after scope) :
    beforeAll site author path (place + 1) rest indices after (.tuple [] :: scope.1, scope.2) :=
  related

/-- Before a call the relation of its claim holds of the value at its place. -/
theorem of_invoke {protocol : Nat} {naturals : List Size} {players : List Nat} {claimAt : Nat}
    {witnesses : List Nat} {output : Ty} {results : List Ty} {transcript : Ty}
    {scope : Scope I Kept} {value : Val I.carrier}
    (related : beforeAll site author path place (.node (.invoke protocol naturals players claimAt
      witnesses output results transcript) binds wire blocks :: rest) indices after scope)
    (here : scope.1[claimAt]? = some value) :
    author.valid (place :: path) indices scope (value, scope.2) :=
  let ⟨_, found, valid⟩ := related
  Option.some.inj (found.symm.trans here) ▸ valid

/-- Before a loop its invariant holds of the values that it starts from. -/
theorem of_loop {bound : Size} {carried : List Carried} {over : List Nat} {inner : Protocol}
    {scope : Scope I Kept} {found : List (Val I.carrier)}
    (related : beforeAll site author path place (.node (.loop bound carried over inner) binds wire
      blocks :: rest) indices after scope)
    (values : valuesAt scope.1 (carried.map (·.initial)) = some found) :
    author.kept (place :: path) indices scope 0 (found, scope.2) :=
  (congrArg (·.getD []) values : _ = found) ▸
    (show author.kept (place :: path) indices scope 0
      ((valuesAt scope.1 (carried.map (·.initial))).getD [], scope.2) from related)

/-- What a loop carries on, where the values at its positions are known. -/
theorem of_carried {outer : Scope I Kept} {round : Nat} {values found : List (Val I.carrier)}
    {positions : List Nat} {kept : Kept}
    (related : author.kept path indices outer round ((valuesAt values positions).getD [], kept))
    (known : valuesAt values positions = some found) :
    author.kept path indices outer round (found, kept) := by
  rw [known] at related
  exact related

/-- The relation of the output holds of the value at its place. -/
theorem of_output {type : GroundTy} {relation : El I.carrier type → Prop}
    {values : List (Val I.carrier)} {position : Nat} {typed : El I.carrier type}
    (related : ∃ output, values[position]? = some output ∧ Round.reads I type relation output ())
    (here : values[position]? = some (encode I.carrier type typed)) :
    relation typed :=
  let ⟨_, found, holds⟩ := related
  reads_at (Option.some.inj (found.symm.trans here) ▸ holds)

end

/-! ## Evidence of a protocol -/

/-- **Evidence of a protocol at sizes**, from a relation of its typed claim to one of its typed
output, with an error at every coin of at most a bound. It is of the interaction of the description
run by itself, as the stage of a record reads it; `Evidence.called` is what a caller takes. -/
structure Evidence (answers : QueryImpl (Asks I) Id) [∀ type, SampleableType (CoinOf I type)]
    (exported : Exported vocabulary) (sizes : List Nat) (claim output : GroundTy)
    (valid : El I.carrier claim → Prop) (holds : El I.carrier output → Prop)
    (largest : ENNReal) where
  /-- The evidence, where a relation is read at the type. -/
  proof : Export (exported.interaction I (decode I.carrier) answers sizes)
    (Round.reads I claim valid) (Round.reads I output holds)
  /-- Its error is at most the bound. -/
  within : ∀ value steps, proof.error value steps ≤ largest

section

variable {answers : QueryImpl (Asks I) Id} [∀ type, SampleableType (CoinOf I type)]
  {exported : Exported vocabulary} {sizes : List Nat} {claim output : GroundTy}
  {valid : El I.carrier claim → Prop} {holds : El I.carrier output → Prop} {largest : ENNReal}

/-- **What a caller takes of a protocol**, from evidence of it. -/
noncomputable def Evidence.called
    (evidence : Evidence answers exported sizes claim output valid holds largest) :
    Export (exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) sizes)
      (fun value (_ : Unit) => Round.reads I claim valid value.1 ())
      (fun value (_ : Unit) => Round.reads I output holds value.1 ()) :=
  Exported.exportFixed (decode I.carrier) answers exported sizes (evidence.proof.ofInside
    (Exported.interaction_agree_detailed (decode I.carrier) answers exported sizes).2)

theorem Evidence.called_le
    (evidence : Evidence answers exported sizes claim output valid holds largest)
    (value : Val I.carrier × Unit)
    (steps : Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)) :
    evidence.called.error value steps ≤ largest :=
  evidence.within value.1 steps

/-- **Evidence at relations that follow**: of a claim, what the relation in hand gives, and of an
output, what gives the relation in hand. -/
noncomputable def Evidence.change
    (evidence : Evidence answers exported sizes claim output valid holds largest)
    {before : El I.carrier claim → Prop} {after : El I.carrier output → Prop}
    (claims : ∀ typed, valid typed → before typed) (outputs : ∀ typed, after typed → holds typed) :
    Evidence answers exported sizes claim output before after largest where
  proof := (evidence.proof.changeInput (fun _ known => known)
    fun _ _ related typed read => claims typed (related typed read)).changeOutput
      (fun _ _ _ known => known)
      fun _ _ _ _ _ _ _ related typed read => outputs typed (related typed read)
  within := evidence.within

/-- Evidence with a larger bound. -/
def Evidence.mono (evidence : Evidence answers exported sizes claim output valid holds largest)
    {larger : ENNReal} (below : largest ≤ larger) :
    Evidence answers exported sizes claim output valid holds larger where
  proof := evidence.proof
  within value steps := (evidence.within value steps).trans below

/-- **The errors of an author's part of a round are each at most a bound.** It is said of the part
and not of its errors, whose type names the wire of the description: Lean would read a description
in hand to its end for that type wherever the bound is stated. -/
structure Within {At : OracleLabel → Type} {behind : Round.Behind I At} {root : ResolvedDescription}
    {sizes : List Nat} {valid : El I.carrier (Round.claimType root sizes) → Prop}
    {holds : El I.carrier (Round.outputType root sizes) → Prop}
    (argument : Round.Argument behind root sizes valid holds) (largest : ENNReal) : Prop where
  errors : argument.errors.Within largest

/-- **Evidence of a round that calls nothing**, from the author's part of it at typed values. -/
noncomputable def Evidence.ofArgument (plain : Round.isPlain exported.description = true)
    (long : sizes.length = naturalsOf exported.description)
    (sameClaim : Round.claimType exported.description sizes = claim)
    (sameOutput : Round.outputType exported.description sizes = output)
    (argument : Round.Argument (.fixed answers) exported.description sizes
      (Round.along sameClaim valid) (Round.along sameOutput holds))
    (within : Within argument largest) :
    Evidence answers exported sizes claim output valid holds largest where
  proof := ((argument.interaction (decode I.carrier) answers (.of_plain exported long plain)
    long).changeInput (fun _ known => known) fun value _ related =>
      (Round.reads_along sameClaim valid value).mp related).changeOutput
    (fun _ _ _ known => known) fun _ _ _ value _ _ _ related =>
      (Round.reads_along sameOutput holds value).mpr related
  within value steps := Round.Argument.detailed_error_le _ _ _ (.of_plain exported long plain) long
    within.errors value steps

/-- **Evidence of a round that calls nothing and whose last block of coins decides**: the author
bounds the chance that the block takes a claim that is not valid to an output claim that holds. -/
noncomputable def Evidence.ofFew (plain : Round.isPlain exported.description = true)
    (long : sizes.length = naturalsOf exported.description) {entries : List Round.Entry}
    (sameClaim : Round.claimType exported.description sizes = claim)
    (sameWire : Round.wire exported.description sizes = entries)
    (sameOutput : Round.outputType exported.description sizes = output)
    (draws : quiet entries = false)
    (few : ∀ stated, Few (valid stated) largest false entries fun values => ∃ found,
      Unsized.givesAt (.fixed answers) sameClaim sameWire sameOutput stated values = some found ∧
        holds found) :
    Evidence answers exported sizes claim output valid holds largest := by
  subst sameClaim sameWire sameOutput
  exact .ofArgument plain long rfl rfl
    (argumentOfLast (.fixed answers) exported.description sizes valid holds largest draws few)
    ⟨argumentOfLast_within (.fixed answers) exported.description sizes valid holds largest draws
      few⟩

/-- **Evidence of a protocol that calls others**, from the rules at its nodes: its interaction is
inside the whole of them, they are sound from a relation of what stands at the start, and that gives
the relation of the claim. -/
noncomputable def Evidence.ofNodes {whole : Whole I (Val I.carrier) Unit}
    {before : Scope I Unit → Prop} {roles position : Nat}
    (inside : (exported.interaction I (decode I.carrier) answers sizes).Inside
      (Whole.plain whole roles position))
    (sound : whole.Sound before (fun scope => ∃ value, scope.1[position]? = some value ∧
      Round.reads I output holds value ()) largest)
    (start : ∀ typed, before
      ((encode I.carrier claim typed :: List.replicate roles (.tuple [])).reverse, ()) →
        valid typed) :
    Evidence answers exported sizes claim output valid holds largest where
  proof := ((sound.plainTo roles position fun value =>
      Round.reads I output holds value ()).ofInside inside).changeInput (fun _ known => known)
    fun _ _ related => reads_of fun typed same => start typed (same ▸ related)
  within _ _ := le_rfl

end

/-! ## A round whose last step is its one coin -/

/-- A uniform value has a property with the chance of the values that have it. -/
theorem drawn_le {α : Type} [SampleableType α] {event : α → Prop} {count : Nat}
    (few : {drawn | event drawn}.ncard ≤ count) :
    Pr{let drawn ← $ᵗ α}[event drawn] ≤ (count : ENNReal) / (Nat.card α : ENNReal) := by
  classical
  let _ : Fintype α := .ofFinite α
  rw [Nat.card_eq_fintype_card, SampleableType.prEvent_uniformSample_le_div_iff]
  simpa [Set.ncard_eq_toFinset_card'] using few

/-- **What an author proves where no challenge follows a coin, from a count**: the first part of
`Few` at such a block. Few are the coins after which something can be said that ends the wire
well. -/
theorem chance_of_count {At : OracleLabel → Type} [∀ type, SampleableType (CoinOf I type)]
    {valid : Prop} {type : GroundTy} {rest : List Round.Entry}
    {final : Round.Values I At (.drawn type :: rest) → Prop} {event : El I.carrier type → Prop}
    {count : Nat} (silent : quiet rest = true)
    (gives : ∀ coin values, final (coin, values) → event coin)
    (few : ¬ valid → {coin | event coin}.ncard ≤ count)
    (coins : Round.Drawable vocabulary (.drawn type :: rest)) (invalid : ¬ valid) :
    Pr{let held ← ends coins final}[held] ≤
      (count : ENNReal) / (Nat.card (El I.carrier type) : ENNReal) := by
  have each : ends coins final = ($ᵗ (CoinOf I ⟨type, coins.1⟩)) >>= fun value =>
      pure (∃ values, final (value, values)) :=
    congrArg _ (funext fun value => ends_of_quiet coins.2 _ silent)
  rw [each]
  exact (Round.prEvent_after_last _ _).trans_le
    ((prEvent_mono _ _ _ fun coin ⟨values, held⟩ => gives coin values held).trans
      (@drawn_le _ (inferInstanceAs (SampleableType (CoinOf I ⟨type, coins.1⟩))) _ _
        (few invalid)))

/-- A decision that gives something passes its first check, and gives what is behind it. -/
theorem of_demand {α β : Type} {given : Option β} {truth : Bool} {rest : Option α} {f : α → β}
    {found : β} (gives : given = (if truth = true then rest else none).map f)
    (gave : given = some found) : truth = true ∧ given = rest.map f := by
  cases truth
  · cases gives.symm.trans gave
  · exact ⟨rfl, gives⟩

/-- What a decision gives at its end is in a relation that what it gave is in. -/
theorem of_finish {α β : Type} {given : Option β} {value : α} {f : α → β} {found : β}
    {holds : β → Prop} (gives : given = (some value).map f) (gave : given = some found)
    (held : holds found) : holds (f value) :=
  Option.some.inj (gave.symm.trans gives) ▸ held

end Demonstrandum.Source.Law
