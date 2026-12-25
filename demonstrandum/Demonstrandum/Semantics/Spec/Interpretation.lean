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
(`Demonstrandum.Semantics.Spec.Format`), and a coin of a primitive type is reduced from bytes
where the interpretation ranks the type's values (`Interpretation.ranks`). Whether a type is a
coin type is the vocabulary's, which the check reads: checked code calls the function from bytes
and draws a coin at a coin type only. A call finds a typed meaning in one way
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
  /-- Whether two values of a primitive type are equal is decided. Any two decisions agree, so
  this is nothing to trust: it is how the equality of two values is computed. -/
  equal : (key : Key) → DecidableEq (carrier key) := by intro key; infer_instance
  /-- The primitive types as bytes. -/
  formats : Formats carrier
  /-- The primitive types whose values are counted, so that a coin of them is reduced from
  bytes. -/
  ranks : Ranks carrier := Ranks.none carrier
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

/-! ### Plain data

Sums, products and powers of two of sizes, at positions and at sequences. A function whose type
writes a sum or a product of two static naturals has its bound by one of two facts. -/

/-- Whether two values of one type of data are equal, decided as it is for each carrier. -/
def dataEq (carrier : Carriers) (equal : (key : Key) → DecidableEq (carrier key)) :
    FunctionMeaning carrier Core.dataEq :=
  .total fun _ arguments => @decide (arguments.1 = arguments.2.1) (El.decEq carrier equal _ _ _)

/-- Whether one of two Booleans holds. -/
def boolOr (carrier : Carriers) : FunctionMeaning carrier Core.boolOr :=
  .total fun _ arguments => (show Bool from arguments.1) || (show Bool from arguments.2.1)

/-- Whether both of two Booleans hold. -/
def boolAnd (carrier : Carriers) : FunctionMeaning carrier Core.boolAnd :=
  .total fun _ arguments => (show Bool from arguments.1) && (show Bool from arguments.2.1)

/-- Whether a Boolean does not hold. -/
def boolNot (carrier : Carriers) : FunctionMeaning carrier Core.boolNot :=
  .total fun _ arguments => !(show Bool from arguments.1)

/-- Two byte strings as one: the bytes of the first, then the bytes of the second. -/
def bytesConcat (carrier : Carriers) : FunctionMeaning carrier Core.bytesConcat :=
  .total fun _ arguments =>
    (⟨((show ByteArray from arguments.1).data.toList ++
      (show ByteArray from arguments.2.1).data.toList).toArray⟩ : ByteArray)

/-- The sum of two naturals. -/
def natAdd (carrier : Carriers) : FunctionMeaning carrier Core.natAdd :=
  .total fun _ arguments => (show Nat from arguments.1) + (show Nat from arguments.2.1)

/-- The product of two naturals. -/
def natMul (carrier : Carriers) : FunctionMeaning carrier Core.natMul :=
  .total fun _ arguments => (show Nat from arguments.1) * (show Nat from arguments.2.1)

/-- Whether the first of two naturals is below the second. -/
def natLt (carrier : Carriers) : FunctionMeaning carrier Core.natLt :=
  .total fun _ arguments => decide ((show Nat from arguments.1) < (show Nat from arguments.2.1))

/-- The sum of the first two static naturals, as a size, has the sum of the two as its value. -/
theorem sum_bound (naturals indices : List Nat) :
    ((Size.parameter 0).add (.parameter 1)).eval naturals indices =
      (Size.parameter 0).eval naturals indices + (Size.parameter 1).eval naturals indices := by
  have sum : (Size.parameter 0).add (.parameter 1) =
      .mk [.mk 1 [.parameter 0] (.mk []), .mk 1 [.parameter 1] (.mk [])] := by decide +kernel
  have first : Size.parameter 0 = .mk [.mk 1 [.parameter 0] (.mk [])] := by decide +kernel
  have second : Size.parameter 1 = .mk [.mk 1 [.parameter 1] (.mk [])] := by decide +kernel
  rw [sum, first, second]
  simp only [Size.eval, Term.evalAll, Term.eval, Atom.evalAll, Atom.eval]
  omega

/-- The product of the first two static naturals, as a size, has the product of the two as its
value. -/
theorem product_bound (naturals indices : List Nat) :
    ((Size.parameter 0).mul (.parameter 1)).eval naturals indices =
      (Size.parameter 0).eval naturals indices * (Size.parameter 1).eval naturals indices := by
  have product : (Size.parameter 0).mul (.parameter 1) =
      .mk [.mk 1 [.parameter 0, .parameter 1] (.mk [])] := by decide +kernel
  have first : Size.parameter 0 = .mk [.mk 1 [.parameter 0] (.mk [])] := by decide +kernel
  have second : Size.parameter 1 = .mk [.mk 1 [.parameter 1] (.mk [])] := by decide +kernel
  rw [product, first, second]
  simp [Size.eval, Term.evalAll, Term.eval, Atom.evalAll, Atom.eval]

/-- The place of an item in rows of `k`: the row times `k` and the place in the row, below the
rows times `k`. -/
theorem pair_below {rows k row place : Nat} (inRows : row < rows) (inRow : place < k) :
    row * k + place < rows * k :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left inRow _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ inRows)

/-- The sum of a position below one bound and a position below another, below the sum of the
bounds. -/
def boundedAdd (carrier : Carriers) : FunctionMeaning carrier Core.boundedAdd :=
  .total fun inputs arguments =>
    (⟨arguments.1.val + arguments.2.1.val, by
      rw [sum_bound]
      exact Nat.add_lt_add arguments.1.isLt arguments.2.1.isLt⟩ :
        Fin (((Size.parameter 0).add (.parameter 1)).eval inputs.values.naturals []))

/-- A position below a bound as the same position below the sum of that bound and another. -/
def boundedLeft (carrier : Carriers) : FunctionMeaning carrier Core.boundedLeft :=
  .total fun inputs arguments =>
    (⟨arguments.1.val, by
      rw [sum_bound]
      exact Nat.lt_add_right _ arguments.1.isLt⟩ :
        Fin (((Size.parameter 0).add (.parameter 1)).eval inputs.values.naturals []))

/-- The position of an item in rows: the position of the row times the length of a row, and
the position in the row. -/
def boundedPair (carrier : Carriers) : FunctionMeaning carrier Core.boundedPair :=
  .total fun inputs arguments =>
    (⟨arguments.1.val * (Size.parameter 1).eval inputs.values.naturals [] + arguments.2.1.val, by
      rw [product_bound]
      exact pair_below arguments.1.isLt arguments.2.1.isLt⟩ :
        Fin (((Size.parameter 0).mul (.parameter 1)).eval inputs.values.naturals []))

/-- A position below `n * k` as the position below `n` of its row and the position below `k` in
the row: the quotient and the remainder of the position by `k`. -/
def boundedSplit (carrier : Carriers) : FunctionMeaning carrier Core.boundedSplit :=
  .total fun inputs arguments =>
    let n := (Size.parameter 0).eval inputs.values.naturals []
    let k := (Size.parameter 1).eval inputs.values.naturals []
    let position : Fin (n * k) := Fin.cast (product_bound inputs.values.naturals []) arguments.1
    have positive : 0 < k := Nat.pos_of_ne_zero fun zero => by
      have below := position.isLt
      simp [zero] at below
    ((⟨position.val / k, (Nat.div_lt_iff_lt_mul positive).mpr position.isLt⟩ : Fin n),
      (⟨position.val % k, Nat.mod_lt _ positive⟩ : Fin k), ())

/-- The position as far from the last as a position is from the first. -/
def boundedReverse (carrier : Carriers) : FunctionMeaning carrier Core.boundedReverse :=
  .total fun _ arguments => Fin.rev arguments.1

/-- A position below two to a natural as its bits, the lowest first: at each place below the
natural, the bit of the position there. -/
def boundedBits (carrier : Carriers) : FunctionMeaning carrier Core.boundedBits :=
  .total fun _ arguments place => arguments.1.val.testBit place.val

/-- The sequence with the fresh item at a position that is a value of the run, and every other
item kept. -/
def sequenceUpdate (carrier : Carriers) : FunctionMeaning carrier Core.sequenceUpdate :=
  .total fun _ arguments position =>
    if position.val = arguments.2.1.val then arguments.2.2.1 else arguments.1 position

/-- Two sequences as one: at a position below the first length the item of the first, and at a
later one the item of the second at the position less that length. -/
def sequenceAppend (carrier : Carriers) : FunctionMeaning carrier Core.sequenceAppend :=
  .total fun inputs arguments position =>
    if first : position.val < (Size.parameter 0).eval inputs.values.naturals [] then
      arguments.1 ⟨position.val, first⟩
    else
      arguments.2.1 ⟨position.val - (Size.parameter 0).eval inputs.values.naturals [], by
        have below := Nat.lt_of_lt_of_eq position.isLt (sum_bound inputs.values.naturals [])
        omega⟩

/-- A sequence as rows: the item of a row at a place in it is the item of the sequence at the
row times the length of a row, and the place. -/
def sequenceChunks (carrier : Carriers) : FunctionMeaning carrier Core.sequenceChunks :=
  .total fun inputs arguments row place =>
    arguments.1 ⟨row.val * (Size.parameter 1).eval inputs.values.naturals [] + place.val, by
      rw [product_bound]
      exact pair_below row.isLt place.isLt⟩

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
def coinDecode (carrier : Carriers) (ranks : Ranks carrier) :
    (statics : Statics) → Arguments carrier statics Core.coinDecode.parameters →
      Result carrier statics Core.coinDecode.result :=
  fun _ arguments =>
    match reducedCoin carrier ranks _ arguments.1.data.toList with
    | some value => .inr (.inl value)
    | none => .inl ()

/-- The core functions, each with a typed meaning: all of them, in the order of the core
vocabulary. -/
abbrev typedCore : List FunctionDecl :=
  [Core.natLt, Core.boolOr, Core.dataEq, Core.natAdd, Core.natMul, Core.boolAnd, Core.boolNot,
    Core.boundedIs, Core.boundedOf, Core.boundedAdd, Core.coinDecode, Core.formatRead,
    Core.boundedBits, Core.boundedLeft, Core.boundedPair, Core.bytesConcat, Core.formatWrite,
    Core.sequenceGet, Core.boundedSplit, Core.sequenceItem, Core.boundedNatural,
    Core.boundedReverse, Core.sequenceAppend, Core.sequenceChunks, Core.sequenceUpdate]

/-- Their meanings, from the equality and the formats of the primitive types. -/
def typedCoreMeanings (carrier : Carriers) (equal : (key : Key) → DecidableEq (carrier key))
    (formats : Formats carrier) (ranks : Ranks carrier) :
    FunctionMeanings carrier typedCore :=
  (natLt carrier, boolOr carrier, dataEq carrier equal, natAdd carrier, natMul carrier,
    boolAnd carrier, boolNot carrier, boundedIs carrier, boundedOf carrier, boundedAdd carrier,
    .total fun inputs => coinDecode carrier ranks inputs.values,
    .total fun inputs => formatRead carrier formats inputs.values,
    boundedBits carrier, boundedLeft carrier, boundedPair carrier, bytesConcat carrier,
    .total fun inputs => formatWrite carrier formats inputs.values,
    sequenceGet carrier, boundedSplit carrier, sequenceItem carrier, boundedNatural carrier,
    boundedReverse carrier, sequenceAppend carrier, sequenceChunks carrier,
    sequenceUpdate carrier, ())

/-- The function of a key with a typed meaning: a core function, or the function of the
vocabulary. A vocabulary declares no key of the core, so the order decides nothing. -/
def Interpretation.typed? {vocabulary : Vocabulary} (I : Interpretation vocabulary)
    (key : Key) : Option ((declaration : FunctionDecl) × FunctionMeaning I.carrier declaration) :=
  (FunctionMeanings.find typedCore (typedCoreMeanings I.carrier I.equal I.formats I.ranks)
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
    (typedCoreMeanings I.carrier I.equal I.formats I.ranks) key
  have own := FunctionMeanings.find_declaration vocabulary.functions I.functions key
  unfold Interpretation.typed? Vocabulary.functionInScope? Interpretation.function?
  unfold Vocabulary.function?
  rw [← typedCore_eq_core, ← core, ← own]
  cases FunctionMeanings.find typedCore
    (typedCoreMeanings I.carrier I.equal I.formats I.ranks) key <;> rfl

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
