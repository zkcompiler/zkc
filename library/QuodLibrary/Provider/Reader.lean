module

public import QuodLibrary.Provider.StateAsTheory
public import Demonstrandum.Bridge.Line.HeardValues

/-!
# The reader of a chunk at a place

The hearing of wire messages of a provider's code hears chunks; the compiled hearing of the
theory's provider hears named values, plain ones and commitments, and then the plain openings
of each handle made. A chunk is read as a named value by the place it is heard at.

**The place** (`namedPlace`): the interaction at names hears a kind at each place, fixed by the
named values before it (`kindAt`), so the chunks before a place give the named values before
it: a plain chunk as itself, a commitment as the handle that the handles before it name. Once
the interaction at names has ended, the place is in the openings and stays there.

**The reader** (`readerAt`): a plain value is read as itself; a commitment of the kind's label
is read at the commitment's type as what the share reads; an opening is read at the opening's
type as the plain value that the share reads. It reads one to one where the formats accept
nothing but what they write and the share's readers are one to one (`readerAt_oneToOne`).

**The handles made** (`madeOf`): a state that counts its handles has made the commitments below
its count; a receipt adds one (`madeOf_received`), and the read-back of the state filled with
openings is the transcript with the handles made and the openings in rows
(`readBack_filled`).

**The openings** (`openings_through`): after the hearer, the code hears the openings of the
handles made; over chunks and read back, that is the theory's hearing of the openings through
the reader.

SKELETON: real.
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum Demonstrandum.Provider OracleSpec OracleComp
  QuodLibrary.Transport

@[expose] public section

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

section Reader

variable {v : Vocabulary} (I : Interpretation v) {D : Type} (profile : Nat) {comG itemG : GroundTy}
  {more : List GroundTy} (readCom : El I.carrier comG → D)
  (readOpened : El I.carrier (openedG itemG more) → List UInt8) (label : OracleLabel)
  (kindAt : List NamedChunk → Option (Option OracleLabel))

/-- **The reader of a chunk at a place.** Where the interaction at names hears a plain value,
the chunk is read as itself. Where it hears a commitment of the label, the chunk is read at the
commitment's type, exactly, as the commitment that the share reads; a commitment of another
label is never read. Where the interaction at names has ended, the chunk is an opening: it is
read at the opening's type, exactly, as the plain value that the share reads. -/
def readerAt (place : List (List UInt8)) (said : List UInt8) :
    Option (Heard (List UInt8) OracleLabel fun _ => D) :=
  match kindAt (namedPlace kindAt place) with
  | none => (chunkReader I profile (openedG itemG more) said).map fun opening =>
      .plain (readOpened opening)
  | some none => some (.plain said)
  | some (some other) =>
    if other = label then
      (chunkReader I profile comG said).map fun com => .oracle label (readCom com)
    else none

/-- Where the interaction at names has ended at a place, the reader of every later place reads
an opening. -/
theorem readerAt_ended (place : List (List UInt8))
    (ended : kindAt (namedPlace kindAt place) = none) (later : List (List UInt8))
    (said : List UInt8) :
    readerAt I profile readCom readOpened label kindAt (place ++ later) said =
      ((chunkReader I profile (openedG itemG more) said).map readOpened).map .plain := by
  rw [readerAt, namedPlace_ended kindAt place ended later, ended, Option.map_map]
  rfl

/-- Where the formats at the profile accept nothing but what they write, two chunks that are
exactly one value of a type are one chunk. -/
theorem chunkReader_injective (canonical : I.formats.canonical profile) (type : GroundTy)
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

/-- **The reader of a place reads one to one**, where the formats at the profile accept nothing
but what they write and the share reads a commitment and an opening one to one. -/
theorem readerAt_oneToOne (canonical : I.formats.canonical profile)
    (comInjective : Function.Injective readCom) (openedInjective : Function.Injective readOpened)
    (place : List (List UInt8)) (said said' : List UInt8)
    (message : Heard (List UInt8) OracleLabel fun _ => D)
    (found : readerAt I profile readCom readOpened label kindAt place said = some message)
    (found' : readerAt I profile readCom readOpened label kindAt place said' = some message) :
    said = said' := by
  unfold readerAt at found found'
  split at found
  · rename_i ended
    rw [ended] at found'
    simp only [Option.map_eq_some_iff] at found found'
    obtain ⟨opening, read, rfl⟩ := found
    obtain ⟨opening', read', same⟩ := found'
    have equal : opening' = opening := openedInjective (by
      simpa using same)
    subst equal
    exact chunkReader_injective I profile canonical _ _ _ _ read read'
  · rename_i plain
    rw [plain] at found'
    obtain rfl := Option.some.inj found
    simpa using found'.symm
  · rename_i other commitment
    rw [commitment] at found'
    dsimp only at found found'
    split at found
    · rename_i same
      simp only [same, ↓reduceIte, Option.map_eq_some_iff] at found found'
      obtain ⟨com, read, rfl⟩ := found
      obtain ⟨com', read', equal⟩ := found'
      have coms : com' = com := comInjective (by simpa using equal)
      subst coms
      exact chunkReader_injective I profile canonical _ _ _ _ read read'
    · exact nomatch found

end Reader

section Made

variable {v : Vocabulary} {I : Interpretation v} {D : Type} {comG itemG : GroundTy}
  {more : List GroundTy} {handles openings : Nat} (readCom : El I.carrier comG → D)
  (label : OracleLabel)

/-- **The handles that a state that counts its handles has made**, as the theory has them: the
commitment at each name below the count, read, with the label. -/
def madeOf (state : El I.carrier (stateG comG itemG more handles openings))
    (counted : Counted state) : Handles OracleLabel fun _ => D :=
  List.ofFn fun handle : Fin (natOf (firstOf (itemsOf state))) =>
    (⟨label, readCom ((readOption (itemAt (firstOf (restOf (itemsOf state)))
      (Fin.castLE counted.1 handle))).get ((counted.2 _).mpr handle.isLt))⟩ :
        (_ : OracleLabel) × D)

/-- A state has made as many handles as its count. -/
theorem madeOf_length (state : El I.carrier (stateG comG itemG more handles openings))
    (counted : Counted state) :
    (madeOf readCom label state counted).length = natOf (firstOf (itemsOf state)) :=
  List.length_ofFn

/-- A list of one more item by its place is the list of the items before the last and the
last. -/
theorem ofFn_last {X : Type} {count : Nat} (whole : Fin (count + 1) → X) (first : Fin count → X)
    (last : X) (before : ∀ position : Fin count, whole position.castSucc = first position)
    (atLast : whole (Fin.last count) = last) : List.ofFn whole = List.ofFn first ++ [last] := by
  rw [List.ofFn_succ', List.concat_eq_append, atLast]
  exact congrArg (· ++ [last]) (congrArg List.ofFn (funext before))

/-- **A receipt makes one more handle**: the handles made after a commitment is received are
the handles made before and the commitment received, read. -/
theorem madeOf_received (state : El I.carrier (stateG comG itemG more handles openings))
    (counted : Counted state) (below : natOf (firstOf (itemsOf state)) < handles)
    (heard : El I.carrier comG) :
    madeOf readCom label (stateReceived state heard) (counted.received below heard) =
      madeOf readCom label state counted ++ [⟨label, readCom heard⟩] := by
  unfold madeOf
  refine ofFn_last (count := natOf (firstOf (itemsOf state))) _ _ _ (fun handle => ?_) ?_
  · have kept := storedAt_other (firstOf (restOf (itemsOf state)))
      (natOf (firstOf (itemsOf state))) heard
      ⟨handle.val, Nat.lt_of_lt_of_le handle.isLt counted.1⟩ (Nat.ne_of_lt handle.isLt)
    congr 2
    apply Option.some.inj
    rw [Option.some_get, Option.some_get]
    exact congrArg readOption kept
  · congr 3
    apply Option.some.inj
    rw [Option.some_get]
    exact storedAt_at (firstOf (restOf (itemsOf state)))
      ⟨natOf (firstOf (itemsOf state)), below⟩ heard

variable (readOpened : El I.carrier (openedG itemG more) → List UInt8)

/-- The rows of a table by its row and place are the rows of the list of its values. -/
theorem rows_ofFn {X Y : Type} (change : X → Y) (length count : Nat)
    (heard : Fin (count * length) → X) :
    (List.ofFn fun row : Fin count => List.ofFn fun place : Fin length =>
        change (heard ⟨row.val * length + place.val, row_below row.isLt place.isLt⟩)) =
      rowsOf length count ((List.ofFn heard).map change) := by
  refine List.ext_getElem ?_ fun row inside _ => ?_
  · rw [List.length_ofFn, rowsOf_length]
  · rw [List.length_ofFn] at inside
    have there := rowsOf_getElem length count ((List.ofFn heard).map change) row inside
    rw [List.getElem?_eq_some_iff] at there
    obtain ⟨_, there⟩ := there
    rw [there, List.getElem_ofFn]
    have whole : (row + 1) * length ≤ count * length := Nat.mul_le_mul_right _ inside
    rw [Nat.succ_mul] at whole
    refine List.ext_getElem ?_ fun place within _ => ?_
    · simp only [List.length_ofFn, List.length_take, List.length_drop, List.length_map]
      omega
    · simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getElem_map]

/-- **The read-back of a state filled with openings**: the transcript with the handles made,
and the openings heard, each read, in rows of the count of openings of a handle. -/
theorem readBack_filled (view : Val I.carrier)
    (state : El I.carrier (stateG comG itemG more handles openings)) (counted : Counted state)
    (heard : Fin (natOf (firstOf (itemsOf state)) * openings) → El I.carrier (openedG itemG more)) :
    readBack readCom readOpened label (view, ⟨stateFilled state heard, counted.filled heard⟩) =
      ((view, madeOf readCom label state counted),
        rowsOf openings (natOf (firstOf (itemsOf state))) ((List.ofFn heard).map readOpened)) := by
  rw [← rows_ofFn readOpened openings (natOf (firstOf (itemsOf state))) heard]
  unfold readBack
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · rfl
  · show (List.ofFn fun handle => List.ofFn fun place =>
      readOpened (itemAt (rowMade (stateFilled state heard) (counted.filled heard) handle)
        place)) = _
    refine congrArg List.ofFn (funext fun handle => congrArg List.ofFn (funext fun place => ?_))
    have row : rowMade (stateFilled state heard) (counted.filled heard) handle =
        openedRow (natOf (firstOf (itemsOf state))) heard handle := by
      apply Option.some.inj
      unfold rowMade
      rw [Option.some_get]
      show readOption (openedTable (natOf (firstOf (itemsOf state))) heard _) = _
      unfold openedTable
      have made : (Fin.castLE (counted.filled heard).1.1 handle).val <
          natOf (firstOf (itemsOf state)) := handle.isLt
      simp only [made, ↓reduceDIte, readOption_writeOption]
      rfl
    rw [row]
    rfl

end Made

section Openings

variable {v : Vocabulary} {I : Interpretation v} {D : Type} (profile : Nat) {comG itemG : GroundTy}
  {more : List GroundTy} {handles openings : Nat} (readCom : El I.carrier comG → D)
  (readOpened : El I.carrier (openedG itemG more) → List UInt8)
  (kindAt : List NamedChunk → Option (Option OracleLabel))

/-- **The openings after the hearer, through the reader.** Where the interaction at names has
ended at a place and the code that hears the openings of the handles made is safe, its hearing
over chunks, read back, is the theory's hearing of the openings of each handle made, through
the reader from that place, with the transcript and the handles made. -/
theorem openings_through (label : OracleLabel)
    (view : Val I.carrier)
    (state : {state : El I.carrier (stateG comG itemG more handles openings) // Counted state})
    (place : List (List UInt8)) (ended : kindAt (namedPlace kindAt place) = none)
    (safe : Safe I (keyed I [Core.coin.key, Core.receive.key]) (fun _ => True)
      ((fun heard => readBack readCom readOpened label
          (view, (⟨stateFilled state.val heard, state.property.filled heard⟩ :
            {state : El I.carrier (stateG comG itemG more handles openings) // Filled state}))) <$>
        hearVector I (openedG itemG more) (natOf (firstOf (itemsOf state.val)) * openings))) :
    hearingOfBy I (chunkReader I profile)
        ((fun heard => readBack readCom readOpened label
            (view, (⟨stateFilled state.val heard, state.property.filled heard⟩ :
              {state : El I.carrier (stateG comG itemG more handles openings) //
                Filled state}))) <$>
          hearVector I (openedG itemG more) (natOf (firstOf (itemsOf state.val)) * openings)) =
      Hearing.through (readerAt I profile readCom readOpened label kindAt) place
        (((hearEach ((madeOf readCom label state.val state.property).map fun handle =>
            openingsAt label openings handle.1)).reading plainOnly).map fun opened =>
          ((view, madeOf readCom label state.val state.property), opened)) := by
  have counts : ((madeOf readCom label state.val state.property).map fun handle =>
      openingsAt label openings handle.1) =
        List.replicate (natOf (firstOf (itemsOf state.val))) openings := by
    simp only [madeOf, List.map_ofFn, Function.comp_def, openingsAt, ↓reduceIte,
      List.ofFn_const]
  rw [hearingOfBy_hearVector _ _ _
      (admitted_of_safe_hearVector _ _ _ safe)
      _ (fun values => ((view, madeOf readCom label state.val state.property),
        rowsOf openings (natOf (firstOf (itemsOf state.val))) (values.map readOpened)))
      (fun heard => readBack_filled readCom label readOpened view state.val state.property heard),
    Hearing.through_map,
    Hearing.through_reading _ plainOnly
      (fun said => (chunkReader I profile (openedG itemG more) said).map readOpened) _ place
      (fun later said => by
        rw [readerAt_ended I profile readCom readOpened label kindAt place ended]
        cases chunkReader I profile (openedG itemG more) said <;> rfl),
    counts, hearEach_replicate, Hearing.reading_map, hearList_reading_map, Hearing.map_map,
    Hearing.map_map]
  rfl

end Openings

end

end QuodLibrary.Provider
