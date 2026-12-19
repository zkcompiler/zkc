module

public import Demonstrandum.Theory.Interaction.Positional

/-!
# A hearing through a reader, by its parts

The hearing of wire messages that a reader of each place gives of a hearing
(`Hearing.through`) is computed part by part: through a function of the transcript, and at a
hearing that itself reads its values through a filter. Values heard in turn are heard in turn
through a reader, and lists of one length heard in turn are that many values heard in turn, in
rows (`rowsOf`). A hearing of wire messages that is equal to the hearing through a reader that
reads one to one at each place reads by position (`PositionalReading.ofEquation`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

variable {Message Wire CoinType : Type} {Coin : CoinType → Type} {α β : Type}

@[expose] public section

/-- A list in rows of one length: as many rows as a count, each of the next values. -/
def rowsOf {X : Type} (length : Nat) : Nat → List X → List (List X)
  | 0, _ => []
  | count + 1, values => values.take length :: rowsOf length count (values.drop length)

/-- **A hearing of wire messages that is the hearing through a reader reads by position**, where
the reader reads one to one at each place. -/
def PositionalReading.ofEquation {Claim Transcript : Type}
    (wire : Claim → Hearing Wire CoinType Coin Transcript)
    (hearing : Claim → Hearing Message CoinType Coin Transcript)
    (readAt : Claim → List Wire → Wire → Option Message)
    (oneToOne : ∀ claim place said said' message, readAt claim place said = some message →
      readAt claim place said' = some message → said = said')
    (same : ∀ claim, wire claim = Hearing.through (readAt claim) [] (hearing claim)) :
    PositionalReading wire hearing :=
  (funext same : wire = fun claim => Hearing.through (readAt claim) [] (hearing claim)) ▸
    PositionalReading.ofReader hearing readAt oneToOne

end

public section

/-! ## Functions of the transcript and filters of the values -/

/-- A function of what a hearing and then another give is a function of what the other gives. -/
theorem Hearing.map_bind {γ : Type} (after : α → Hearing Message CoinType Coin β)
    (change : β → γ) : (hearing : Hearing Message CoinType Coin α) →
    (hearing.bind after).map change = hearing.bind fun value => (after value).map change
  | .done _ => rfl
  | .reject => rfl
  | .hear next => by
    simp only [Hearing.bind, Hearing.map]
    exact congrArg _ (funext fun message => Hearing.map_bind after change (next message))
  | .coin type next => by
    simp only [Hearing.bind, Hearing.map]
    exact congrArg _ (funext fun value => Hearing.map_bind after change (next value))

/-- A hearing with a function of its transcript, its values read through a filter, is the
hearing read through the filter with the function of its transcript. -/
theorem Hearing.reading_map {Other : Type} (read : Other → Option Message) (change : α → β) :
    (hearing : Hearing Message CoinType Coin α) →
    (hearing.map change).reading read = (hearing.reading read).map change
  | .done _ => rfl
  | .reject => rfl
  | .hear next => by
    simp only [Hearing.map, Hearing.reading]
    refine congrArg _ (funext fun other => ?_)
    cases read other with
    | none => rfl
    | some message => exact Hearing.reading_map read change (next message)
  | .coin type next => by
    simp only [Hearing.map, Hearing.reading]
    exact congrArg _ (funext fun value => Hearing.reading_map read change (next value))

/-- A hearing with a function of its transcript, through a reader, is the hearing through the
reader with the function of its transcript. -/
theorem Hearing.through_map (readAt : List Wire → Wire → Option Message) (change : α → β) :
    (place : List Wire) → (hearing : Hearing Message CoinType Coin α) →
    Hearing.through readAt place (hearing.map change) =
      (Hearing.through readAt place hearing).map change
  | _, .done _ => rfl
  | _, .reject => rfl
  | place, .hear next => by
    simp only [Hearing.map, Hearing.through]
    refine congrArg _ (funext fun said => ?_)
    cases readAt place said with
    | none => rfl
    | some message => exact Hearing.through_map readAt change (place ++ [said]) (next message)
  | place, .coin type next => by
    simp only [Hearing.map, Hearing.through]
    exact congrArg _ (funext fun value => Hearing.through_map readAt change place (next value))

/-- **A hearing whose values are read through a filter, through a reader, is the hearing read
through one filter of wire messages**, where from the place on the reader and then the filter
are that filter: the reader of a later place is no other. -/
theorem Hearing.through_reading {Inner : Type} (readAt : List Wire → Wire → Option Message)
    (keep : Message → Option Inner) (read : Wire → Option Inner) :
    (hearing : Hearing Inner CoinType Coin α) → (place : List Wire) →
    (∀ more said, (readAt (place ++ more) said).bind keep = read said) →
    Hearing.through readAt place (hearing.reading keep) = hearing.reading read
  | .done _, _, _ => rfl
  | .reject, _, _ => rfl
  | .hear next, place, stable => by
    simp only [Hearing.reading, Hearing.through]
    refine congrArg _ (funext fun said => ?_)
    have here := stable [] said
    rw [List.append_nil] at here
    rw [← here]
    cases readAt place said with
    | none => rfl
    | some message =>
      simp only [Option.elim_some, Option.bind_some]
      cases keep message with
      | none => rfl
      | some inner =>
        exact Hearing.through_reading readAt keep read (next inner) (place ++ [said])
          fun more other => by rw [List.append_assoc]; exact stable _ other
  | .coin type next, place, stable => by
    simp only [Hearing.reading, Hearing.through]
    exact congrArg _ (funext fun value =>
      Hearing.through_reading readAt keep read (next value) place stable)

/-! ## Values heard in turn -/

/-- What follows a number of values heard in turn is what follows it at lists of that
length. -/
theorem hearList_bind_congr : (count : Nat) →
    (first second : List Message → Hearing Message CoinType Coin α) →
    (∀ heard, heard.length = count → first heard = second heard) →
    (hearList count).bind first = (hearList count).bind second
  | 0, _, _, same => same [] rfl
  | count + 1, first, second, same => by
    rw [hearList_succ]
    simp only [Hearing.bind]
    refine congrArg _ (funext fun value => ?_)
    rw [Hearing.bind_map, Hearing.bind_map]
    exact hearList_bind_congr count _ _ fun heard length => same _ (by simp [length])

/-- As many values as a sum heard in turn are the first heard in turn and then the others. -/
theorem hearList_add : (first second : Nat) →
    hearList (Message := Message) (Coin := Coin) (first + second) =
      (hearList first).bind fun heard => (hearList second).map (heard ++ ·)
  | 0, second => by
    rw [Nat.zero_add]
    exact (Hearing.map_id _).symm
  | first + 1, second => by
    rw [Nat.add_right_comm, hearList_succ, hearList_succ, hearList_add first second]
    simp only [Hearing.bind]
    refine congrArg _ (funext fun value => ?_)
    rw [Hearing.bind_map, Hearing.map_bind]
    refine congrArg _ (funext fun heard => ?_)
    rw [Hearing.map_map]
    rfl

/-- **Lists of one length heard in turn are that many values heard in turn, in rows.** -/
theorem hearEach_replicate (length : Nat) : (count : Nat) →
    hearEach (Message := Message) (Coin := Coin) (List.replicate count length) =
      (hearList (count * length)).map (rowsOf length count)
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | count + 1 => by
    rw [List.replicate_succ,
      show (count + 1) * length = length + count * length by rw [Nat.succ_mul, Nat.add_comm],
      hearList_add, Hearing.map_bind]
    show (hearList length).bind (fun first =>
      (hearEach (List.replicate count length)).map (first :: ·)) = _
    refine hearList_bind_congr length _ _ fun first counted => ?_
    rw [hearEach_replicate length count, Hearing.map_map, Hearing.map_map]
    refine congrArg (fun change => Hearing.map change _) (funext fun rest => ?_)
    simp only [Function.comp, rowsOf, List.take_left' counted, List.drop_left' counted]

/-- Values heard in turn, each read through a filter and then a function, are the values read
through the filter heard in turn, each through the function. -/
theorem hearList_reading_map {X Y : Type} (read : Wire → Option Y) (change : Y → X) :
    (count : Nat) →
    (hearList (Message := X) (Coin := Coin) count).reading (fun said => (read said).map change) =
      ((hearList (Message := Y) (Coin := Coin) count).reading read).map (List.map change)
  | 0 => rfl
  | count + 1 => by
    rw [hearList_succ, hearList_succ]
    simp only [Hearing.reading, Hearing.map]
    refine congrArg _ (funext fun said => ?_)
    cases read said with
    | none => rfl
    | some value =>
      simp only [Option.map_some]
      rw [Hearing.reading_map, hearList_reading_map read change count, Hearing.reading_map,
        Hearing.map_map, Hearing.map_map]
      rfl

/-! ## Rows -/

/-- A row of a list in rows is the values of its place. -/
theorem rowsOf_getElem {X : Type} (length : Nat) : (count : Nat) → (values : List X) →
    (row : Nat) → (below : row < count) →
    (rowsOf length count values)[row]? = some ((values.drop (row * length)).take length)
  | count + 1, values, 0, _ => by simp [rowsOf]
  | count + 1, values, row + 1, below => by
    simp only [rowsOf, List.getElem?_cons_succ]
    rw [rowsOf_getElem length count _ row (Nat.lt_of_succ_lt_succ below), List.drop_drop,
      Nat.succ_mul, Nat.add_comm]

/-- A list in rows has as many rows as the count. -/
theorem rowsOf_length {X : Type} (length : Nat) : (count : Nat) → (values : List X) →
    (rowsOf length count values).length = count
  | 0, _ => rfl
  | count + 1, values => by simp [rowsOf, rowsOf_length length count]

end

end Demonstrandum
