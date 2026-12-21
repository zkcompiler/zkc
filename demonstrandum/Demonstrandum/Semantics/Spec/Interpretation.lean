module

public import Demonstrandum.Semantics.Spec.Format
public import Demonstrandum.Semantics.Spec.Function
public import Quod.Datum.Check.Vocabulary

/-!
# The interpretation of a vocabulary

A library unit declares a vocabulary. Its interpretation gives each primitive type of the
vocabulary a carrier and each function a typed meaning, in the order of the vocabulary's own
list: there is a meaning for every declared function and no second copy of a declaration. A
function that is declared without a domain condition must return at each instance where
its result type has a value. Whether a primitive
type is a coin type is read from the vocabulary.

The vocabulary of a statement holds declarations of several units of a library. Each unit
gives the meanings of its own functions over one assignment of carriers, and the
meanings of the vocabulary's functions are found among them (`FunctionMeanings.ofUnits`). No function
here joins two vocabularies: a vocabulary is data, and that it holds a unit's declarations is
a fact computed on it (`Vocabulary.holds`). The core functions (the formats, a coin from
bytes, the item of a sequence) mean the same in every model: no interpretation gives them and
none can replace them. Each has a typed meaning here, as a unit's functions have: those of
the formats and of a coin are made from the interpretation's formats of its primitive types
(`Demonstrandum.Semantics.Spec.Format`), and a coin of a primitive type is read only where the
vocabulary declares a coin type. A call finds a typed meaning in one way
(`Interpretation.typed?`), and a key with none is a fault. Where the formats of the primitive
types at a profile read back what they write (`Formats.readsBack`, a hypothesis that an
interpretation does not carry), so does the format of every type of data
(`Demonstrandum.Semantics.Format`).

-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- A meaning for each declaration of a list, in order. -/
def FunctionMeanings (carrier : Carriers) : List FunctionDecl → Type
  | [] => Unit
  | declaration :: rest => FunctionMeaning carrier declaration × FunctionMeanings carrier rest

/-- The declaration of a key in a list, with its meaning. -/
def FunctionMeanings.find {carrier : Carriers} :
    (declarations : List FunctionDecl) → FunctionMeanings carrier declarations → Key →
      Option ((declaration : FunctionDecl) × FunctionMeaning carrier declaration)
  | [], _, _ => none
  | declaration :: rest, (meaning, others), key =>
    if declaration.key = key then some ⟨declaration, meaning⟩
    else FunctionMeanings.find rest others key

/-- Evaluate the reader arguments in the scope of the whole message label. -/
def Statics.reader (context : Statics) (kind : KindDecl) : Statics :=
  ⟨kind.readArgs.naturals.map (·.eval context.naturals []),
   kind.readArgs.families.map (Ty.family context.naturals context.families [])⟩

/-- Equalities needed to apply the unique typed meaning. They hold even before
restricting the kind's parameters to those admitted at a particular query. -/
structure ReaderAlignment (kind : KindDecl) (declaration : FunctionDecl) : Prop where
  total : declaration.guarded = false
  count : ∀ context, (Statics.reader context kind).fits declaration.statics = true
  parameters : ∀ context : Statics,
    let inputs := ((context.reader kind).declared declaration.statics (count context)).values
    Ty.evalAll inputs.naturals inputs.families [] declaration.parameters =
      [context.ground kind.payload, context.ground kind.index]
  result : ∀ context : Statics,
    ((context.reader kind).declared declaration.statics (count context)).values.ground
      declaration.result = context.ground kind.answer

/-- This proof follows from the vocabulary check in the laws of functions.
It supplies no additional implementation of a reader. -/
def ReadersAligned (vocabulary : Vocabulary) : Prop :=
  ∀ {key kind declaration}, vocabulary.kind? key = some kind →
    vocabulary.functionInScope? kind.read = some declaration → ReaderAlignment kind declaration

theorem ReadersAligned.empty {vocabulary : Vocabulary} (none : vocabulary.kinds = []) :
    ReadersAligned vocabulary := by
  intro key kind declaration found
  simp [Vocabulary.kind?, none] at found

/-- What gives the primitives of a vocabulary their meaning. The vocabulary is a checked one:
what the check of a vocabulary decides is decided there and nowhere at a node. -/
structure Interpretation (vocabulary : Vocabulary) where
  /-- The vocabulary is one of a unit. -/
  checked : vocabulary.check = .ok ()
  carrier : Carriers
  /-- Each primitive type has a value. -/
  inhabited : ∀ key, Nonempty (carrier key)
  /-- The meaning of each function of the vocabulary, in the vocabulary's order. -/
  functions : FunctionMeanings carrier vocabulary.functions
  /-- The primitive types as bytes. -/
  formats : Formats carrier
  readers : ReadersAligned vocabulary

/-- The function of a key: its declaration in the vocabulary, with its meaning. -/
def Interpretation.function? {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (key : Key) : Option ((declaration : FunctionDecl) × FunctionMeaning I.carrier declaration) :=
  FunctionMeanings.find vocabulary.functions I.functions key

/-! ## The interpretation of a vocabulary from what the units give

The vocabulary of a statement holds declarations of several units. Each unit gives the
meanings of its own functions, over the one assignment of carriers. The meanings of the
vocabulary's functions are found among them, declaration by declaration: nothing joins two
vocabularies, and a declaration has a meaning only from the one unit that declares its key,
as that declaration. -/

/-- What a unit gives its functions: its declarations, and a meaning of each. -/
structure Meanings (carrier : Carriers) where
  declarations : List FunctionDecl
  meanings : FunctionMeanings carrier declarations

/-- The meaning that units give a declaration: that of the one unit that declares its key,
where that unit declares it as this declaration. None where no unit declares the key, where
two do, or where the one declares it otherwise. -/
def Meanings.provide {carrier : Carriers} (units : List (Meanings carrier))
    (declaration : FunctionDecl) : Option (FunctionMeaning carrier declaration) :=
  match units.filterMap fun unit =>
      FunctionMeanings.find unit.declarations unit.meanings declaration.key with
  | [⟨found, meaning⟩] =>
    if same : found = declaration then some (same ▸ meaning) else none
  | _ => none

/-- A meaning for each declaration of a list, from what the units give; none where a
declaration has none. -/
def FunctionMeanings.ofUnits {carrier : Carriers} (units : List (Meanings carrier)) :
    (declarations : List FunctionDecl) → Option (FunctionMeanings carrier declarations)
  | [] => some ()
  | declaration :: rest =>
    match Meanings.provide units declaration, FunctionMeanings.ofUnits units rest with
    | some meaning, some others => some (meaning, others)
    | _, _ => none

/-- What a list of typed meanings finds is what the list of declarations finds. -/
theorem FunctionMeanings.find_declaration {carrier : Carriers} :
    (declarations : List FunctionDecl) → (meanings : FunctionMeanings carrier declarations) →
    (key : Key) →
      (FunctionMeanings.find declarations meanings key).map (·.1) =
        declarations.find? (·.key = key)
  | [], _, _ => rfl
  | declaration :: rest, (_, others), key => by
    by_cases same : declaration.key = key
    · simp [FunctionMeanings.find, same]
    · simp [FunctionMeanings.find, same, FunctionMeanings.find_declaration rest others key]

/-! ## The core functions

The same at every interpretation, and typed as a unit's functions are: those of the formats
and of a coin from the interpretation's formats of the primitive types. -/

/-- Whether a natural is a given position below a bound. -/
def boundedIs (carrier : Carriers) : FunctionMeaning carrier Core.boundedIs :=
  .total fun _ arguments => decide ((show Nat from arguments.1) = arguments.2.1.val)

/-- A natural as a position below a bound: the second case where it is below the bound, and
the first case otherwise. -/
def belowBound (carrier : Carriers) (bound value : Nat) :
    El carrier (.variant [.tuple [], .bounded bound]) :=
  if below : value < bound then .inr (.inl ⟨value, below⟩) else .inl ()

/-- A natural as a position below the bound that the use gives: `belowBound` at that bound. -/
def boundedOf (carrier : Carriers) : FunctionMeaning carrier Core.boundedOf :=
  .total fun inputs arguments =>
    belowBound carrier ((Size.parameter 0).eval inputs.values.naturals []) arguments.1

/-- A position below a bound as the natural that it is. -/
def boundedNatural (carrier : Carriers) : FunctionMeaning carrier Core.boundedNatural :=
  .total fun _ arguments => arguments.1.val

/-- The item of a sequence at a position that is a value of the run. -/
def sequenceItem (carrier : Carriers) : FunctionMeaning carrier Core.sequenceItem :=
  .total fun _ arguments => arguments.1 arguments.2.1

/-- The length that `sequence.get` declares, as terms: the position, the items after it, and
one. -/
private theorem sequenceGet_length :
    ((Size.parameter 0).add (.parameter 1)).add (.literal 1) =
      .mk [.mk 1 [] (.mk []), .mk 1 [.parameter 0] (.mk []), .mk 1 [.parameter 1] (.mk [])] := by
  decide +kernel

/-- The position that `sequence.get` reads is below the length that it declares. -/
theorem sequenceGet_below (naturals : List Nat) :
    naturals.getD 0 0 <
      (((Size.parameter 0).add (.parameter 1)).add (.literal 1)).eval naturals [] := by
  rw [sequenceGet_length]
  simp only [Size.eval, Term.evalAll, Term.eval, Atom.evalAll, Atom.eval]
  omega

/-- The type of the item that `sequence.get` reads is the type that it declares for its
result: the family at the items after the position and the position. -/
theorem sequenceGet_item (statics : Statics) :
    (Ty.parameter 0 [.index 1, .index 0]).eval statics.naturals statics.families
        [statics.naturals.getD 0 0,
          (((Size.parameter 0).add (.parameter 1)).add (.literal 1)).eval statics.naturals [] -
            statics.naturals.getD 0 0 - 1] =
      statics.ground Core.sequenceGet.result := by
  have index : ∀ (depth : Nat) (indices : List Nat),
      (Size.index depth).eval statics.naturals indices = indices.getD depth 0 := by
    intro depth indices
    simp [Size.index, Size.atom, Size.zero, Size.eval, Term.evalAll, Term.eval, Atom.evalAll,
      Atom.eval]
  have parameter : ∀ position : Nat,
      (Size.parameter position).eval statics.naturals [] =
        statics.naturals.getD position 0 := by
    intro position
    simp [Size.parameter, Size.atom, Size.zero, Size.eval, Term.evalAll, Term.eval,
      Atom.evalAll, Atom.eval]
  rw [sequenceGet_length]
  simp only [Statics.ground, Core.sequenceGet, Ty.eval, List.map, index, parameter,
    Size.eval, Term.evalAll, Term.eval, Atom.evalAll, Atom.eval, List.getD_cons_zero,
    List.getD_cons_succ]
  simp only [Nat.mul_one, Nat.one_mul, Nat.pow_zero, Nat.add_zero]
  have after : 1 + (statics.naturals.getD 0 0 + statics.naturals.getD 1 0) -
      statics.naturals.getD 0 0 - 1 = statics.naturals.getD 1 0 := by omega
  rw [after]

/-- The item of a sequence at a position that is known statically, where the item's type may
depend on the position and on the number of items after it. The sequence has the position,
the items after it and one more item, so the position is below its length. -/
def sequenceGet (carrier : Carriers) : FunctionMeaning carrier Core.sequenceGet :=
  .total fun statics arguments =>
    cast (congrArg (El carrier) (sequenceGet_item statics.values))
      (arguments.1 ⟨statics.naturals.getD 0 0, sequenceGet_below statics.naturals⟩)

/-- The profile of a use of a format: its one natural, which says which format of each
primitive type is meant. -/
def Statics.profile (statics : Statics) : Nat :=
  statics.naturals.getD 0 0

/-- A value as bytes, in the format of its type at the profile. A handle is written as
nothing. -/
def formatWrite (carrier : Carriers) (formats : Formats carrier) :
    (statics : Statics) → Arguments carrier statics Core.formatWrite.parameters →
      Result carrier statics Core.formatWrite.result :=
  fun statics arguments => ⟨(writeValue formats statics.profile _ arguments.1).toArray⟩

/-- The value that a prefix of the bytes is the format of, with the bytes after it: the second
case. The first case where no prefix of the bytes is the format of a value. -/
def formatRead (carrier : Carriers) (formats : Formats carrier) :
    (statics : Statics) → Arguments carrier statics Core.formatRead.parameters →
      Result carrier statics Core.formatRead.result :=
  fun statics arguments =>
    match readValue formats statics.profile _ arguments.1.data.toList with
    | some (value, after) => .inr (.inl (value, ⟨after.toArray⟩, ()))
    | _ => .inl ()

/-- The coin of a type that the bytes reduce to: the second case. The first case where the
bytes do not reduce to the size of the type, or the type is not one that is reduced
(`reducedCoin`). -/
def coinDecode (carrier : Carriers) :
    (statics : Statics) → Arguments carrier statics Core.coinDecode.parameters →
      Result carrier statics Core.coinDecode.result :=
  fun _ arguments =>
    match reducedCoin carrier _ arguments.1.data.toList with
    | some value => .inr (.inl value)
    | none => .inl ()

/-- The core functions, each with a typed meaning: all of them, in the order of the core
vocabulary. -/
abbrev typedCore : List FunctionDecl :=
  [Core.boundedIs, Core.boundedOf, Core.coinDecode, Core.formatRead, Core.formatWrite,
    Core.sequenceGet, Core.sequenceItem, Core.boundedNatural]

/-- Their meanings, from the formats of the primitive types. -/
def typedCoreMeanings (carrier : Carriers) (formats : Formats carrier) :
    FunctionMeanings carrier typedCore :=
  (boundedIs carrier, boundedOf carrier,
    .total fun inputs => coinDecode carrier inputs.values,
    .total fun inputs => formatRead carrier formats inputs.values,
    .total fun inputs => formatWrite carrier formats inputs.values,
    sequenceGet carrier, sequenceItem carrier, boundedNatural carrier, ())

/-- The function of a key with a typed meaning: a core function, or the function of the
vocabulary. A vocabulary declares no key of the core, so the order decides nothing. -/
def Interpretation.typed? {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (key : Key) : Option ((declaration : FunctionDecl) × FunctionMeaning I.carrier declaration) :=
  (FunctionMeanings.find typedCore (typedCoreMeanings I.carrier I.formats)
    key).or (I.function? key)

/-- A function on universal values, which is how the interpreter calls it. A function with a
typed meaning is that meaning: the arguments are read at the declared types and the result
is written back. An unknown key, a wrong count, or an argument that fails to
decode causes a fault. A guarded function can stop the run. -/
def Interpretation.apply {vocabulary : Vocabulary} (I : Interpretation vocabulary) (key : Key)
    (statics : Statics) (arguments : List (Val I.carrier)) : Except Ending (Val I.carrier) :=
  match I.typed? key with
  | some ⟨_, meaning⟩ => meaning.call statics arguments
  | none => .error .fault

/-- Every core function has a typed meaning. -/
theorem typedCore_eq_core : typedCore = Core.vocabulary.functions := rfl

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-! ## The function of a key -/

/-- The function with a typed meaning at a key is the function in scope of the
interpretation's vocabulary. -/
theorem Interpretation.typed?_declaration (key : Key) :
    (I.typed? key).map (·.1) = vocabulary.functionInScope? key := by
  have core := FunctionMeanings.find_declaration typedCore
    (typedCoreMeanings I.carrier I.formats) key
  have own := FunctionMeanings.find_declaration vocabulary.functions I.functions key
  unfold Interpretation.typed? Vocabulary.functionInScope? Interpretation.function?
  unfold Vocabulary.function?
  rw [← typedCore_eq_core, ← core, ← own]
  cases FunctionMeanings.find typedCore
    (typedCoreMeanings I.carrier I.formats) key <;> rfl

/-- A function in scope of the interpretation's vocabulary has a typed meaning, with that
declaration. -/
theorem Interpretation.typed?_of_functionInScope? {key : Key} {declaration : FunctionDecl}
    (found : vocabulary.functionInScope? key = some declaration) :
    ∃ meaning, I.typed? key = some ⟨declaration, meaning⟩ := by
  have law := I.typed?_declaration key
  rw [found] at law
  cases typed : I.typed? key with
  | none => simp [typed] at law
  | some entry =>
    obtain ⟨same, meaning⟩ := entry
    simp only [typed, Option.map_some, Option.some.injEq] at law
    subst law
    exact ⟨meaning, rfl⟩

end

end Demonstrandum
