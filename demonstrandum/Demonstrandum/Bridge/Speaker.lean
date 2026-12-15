module

public import Demonstrandum.Bridge.LineReader
public import Demonstrandum.Theory.Compose.Complete
import Demonstrandum.Semantics.Format
import Demonstrandum.Semantics.Value
import Demonstrandum.Theory.Interaction.Paths
import Demonstrandum.Theory.StateRestoration.Replay
import Quod.Bytes.Natural.Laws

/-!
# The speaker of a line, and the reader that hears it back

The prover of a scheme over a line is a program that says values and hears coins (`send` and
`getCoin`). Run against a chooser of coins (`chooserSpeaker`), which gives the coin of each
`getCoin` from the path so far, it says a path: each value it says as heard, each coin it hears
as drawn. Its tie to the prover of a record of completeness (`SpeaksAs`) is that against every
chooser of coins, along every honest run of the hearing that ends, the program says that run's
path and ends there: it says what the record's prover says, hears its coins where the hearing
draws them, and says nothing past the end. This is the speaker's side of what the hearer's tie to
its hearing is on the verifier's side.

The bytes of a universal value (`writeUniversal`) are the bytes of the value at its type, read
off its form (`writeValue_universal`), so the chunk of a value said does not depend on the type
at which it is said. The line's coins at a path (`lineChoose`) are the draws of the seed of the
cell of the chunks said before the block, at the coin's index in the block.

The read-back law (`writer_of_chooser`, `reader_of_path`): at a table of seeds, where every coin
of a path is the line's draw (`LineHits`), the writer of a proof, running the speaker, says the
chunks of the path's values and hears its coins; and the reader of the line at the same table,
on the frames of those chunks, hears the path's values and draws its coins, to the transcript at
which the hearing of the values ends along the path. A value heard is read at the type of the
node that hears it, which is data, and a value that decodes at a type is the universal form of
what it decodes to, so the chunk of a value reads back as that value (`ReadsBack`) where the
formats of the profile read back what they write (`readsBack_of_lawful`), and a Boolean does at
all formats (`readsBack_bool`).

Where a profile permits the coins of a hearing (`Hearing.permitsWithin`), every coin of a path
that the hearing follows is of a type that is ok, at an index in its block below the width
(`Hearing.permitsWithin_path`): the index at which the line draws it. A process followed by one
that hears before it draws, a process with its transcript through a function, and rounds that
each hear before they draw keep what is permitted (`Hearing.permitsWithin_bind`,
`Hearing.permitsWithin_map`, `Interaction.iterate_permitsWithin`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp
open Quod.Datum.Bytes (writeNatural)

@[expose] public section

/-! ## The bytes of a universal value -/

section Universal

variable {carrier : Carriers}

mutual

/-- The bytes of a universal value at a profile: the bytes that its type writes, read off the
form of the value. The items of a sequence and of a tuple are written in order, one after
another (`writeUniversalAll`). -/
def writeUniversal (formats : Formats carrier) (profile : Nat) : Val carrier → List UInt8
  | .bool value => [bif value then 1 else 0]
  | .nat value => writeNatural value
  | .bytes value => writeNatural value.size ++ value.data.toList
  | .primitive key value => (formats.write profile key value).data.toList
  | .sequence ⟨items⟩ => writeUniversalAll formats profile items
  | .tuple items => writeUniversalAll formats profile items
  | .inject position payload => writeNatural position ++ writeUniversal formats profile payload
  | .handle _ _ _ _ => []
termination_by structural value => value

/-- The bytes of universal values at a profile, in order. -/
def writeUniversalAll (formats : Formats carrier) (profile : Nat) :
    List (Val carrier) → List UInt8
  | [] => []
  | value :: rest => writeUniversal formats profile value ++ writeUniversalAll formats profile rest
termination_by structural values => values

end

/-- The bytes of universal values are the bytes of each, in order. -/
theorem writeUniversalAll_eq (formats : Formats carrier) (profile : Nat)
    (values : List (Val carrier)) :
    writeUniversalAll formats profile values = (values.map (writeUniversal formats profile)).flatten := by
  induction values with
  | nil => simp only [writeUniversalAll, List.map_nil, List.flatten_nil]
  | cons value rest holds =>
    simp only [writeUniversalAll, holds, List.map_cons, List.flatten_cons]

/-- The bytes of a sequence are the bytes of its items, in order. -/
theorem writeUniversal_sequence (formats : Formats carrier) (profile : Nat)
    (items : Array (Val carrier)) :
    writeUniversal formats profile (.sequence items) =
      (items.toList.map (writeUniversal formats profile)).flatten := by
  cases items
  simp only [writeUniversal, writeUniversalAll_eq]

/-- The bytes of a tuple are the bytes of its items, in order. -/
theorem writeUniversal_tuple (formats : Formats carrier) (profile : Nat)
    (items : List (Val carrier)) :
    writeUniversal formats profile (.tuple items) =
      (items.map (writeUniversal formats profile)).flatten := by
  simp only [writeUniversal, writeUniversalAll_eq]

mutual

/-- The bytes of a typed value are the bytes of its universal form. -/
theorem writeValue_universal (formats : Formats carrier) (profile : Nat) :
    (type : GroundTy) → (value : El carrier type) →
      writeValue formats profile type value =
        writeUniversal formats profile (encode carrier type value)
  | .bool, _ => rfl
  | .nat, _ => rfl
  | .bounded _, _ => rfl
  | .bytes, _ => rfl
  | .primitive _, _ => rfl
  | .sequence length item, value => by
    rw [writeValue, encode, writeUniversal_sequence, Array.toList_ofFn, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun position => ?_)
    exact writeValue_universal formats profile (item position) (value position)
  | .tuple items, value => by
    rw [writeValue, encode, writeUniversal]
    exact writeAll_universal formats profile items value
  | .variant cases, value => by
    rw [writeValue, encode, writeUniversal, writeAny_universal formats profile cases value]
  | .handle _ _ _, _ => rfl
termination_by structural type => type

/-- The bytes of the values of a tuple are the bytes of their universal forms, in order. -/
theorem writeAll_universal (formats : Formats carrier) (profile : Nat) :
    (types : List GroundTy) → (values : ElAll carrier types) →
      writeAll formats profile types values =
        writeUniversalAll formats profile (encodeAll carrier types values)
  | [], _ => rfl
  | type :: rest, (first, others) => by
    rw [writeAll, encodeAll, writeUniversalAll, writeValue_universal formats profile type first,
      writeAll_universal formats profile rest others]
termination_by structural types => types

/-- The case of a value of a variant is the case of its universal form, and the bytes of its
payload are the bytes of the universal form of the payload. -/
theorem writeAny_universal (formats : Formats carrier) (profile : Nat) :
    (types : List GroundTy) → (value : ElAny carrier types) →
      writeAny formats profile types value =
        ((encodeAny carrier types value).1,
          writeUniversal formats profile (encodeAny carrier types value).2)
  | [], value => nomatch value
  | type :: _, .inl value => by
    rw [writeAny, encodeAny, writeValue_universal formats profile type value]
  | _ :: rest, .inr value => by
    rw [writeAny, encodeAny, writeAny_universal formats profile rest value]
termination_by structural types => types

end

/-- Where each position's computation may give no value and the whole gives values, each
position's computation from `length - remaining` on gives one. -/
private theorem collectFrom_isSome {length : Nat} {β : Fin length → Type}
    (each : (position : Fin length) → Option (β position)) :
    (remaining : Nat) → (collected : Array ((position : Fin length) × β position)) →
    (within : remaining ≤ length) → (size : collected.size = length - remaining) →
    (inOrder : ∀ (index : Nat) (below : index < collected.size),
      (collected[index]'below).1.val = index) →
    (collectFrom each collected remaining within size inOrder).isSome = true →
      ∀ position : Fin length, length - remaining ≤ position.val → (each position).isSome = true
  | 0, _, _, _, _, _, position, after => absurd position.isLt (by omega)
  | remaining + 1, collected, within, size, inOrder, gives, position, after => by
    simp only [collectFrom] at gives
    rcases found : each ⟨length - (remaining + 1), by omega⟩ with _ | value
    · rw [found] at gives
      exact absurd gives (by simp)
    · rw [found] at gives
      by_cases here : position.val = length - (remaining + 1)
      · have same : position = ⟨length - (remaining + 1), by omega⟩ := Fin.ext here
        rw [same, found]
        rfl
      · exact collectFrom_isSome each remaining _ _ _ _ gives position (by omega)

/-- Where each position's computation may give no value and the whole gives values, each
position's computation gives the value at that position. -/
theorem collect_eq_some {length : Nat} {β : Fin length → Type}
    {each : (position : Fin length) → Option (β position)}
    {values : (position : Fin length) → β position}
    (collected : collect length each = some values) (position : Fin length) :
    each position = some (values position) := by
  have every : ∀ position, (each position).isSome = true := fun position =>
    collectFrom_isSome each length _ _ _ _ (by rw [collect] at collected; rw [collected]; rfl)
      position (by omega)
  have pointwise : each = fun position => some ((each position).get (every position)) :=
    funext fun position => (Option.some_get (every position)).symm
  rw [pointwise] at collected
  have whole : (collect length fun position => some ((each position).get (every position))) =
      some fun position => (each position).get (every position) :=
    collect_pure (m := Option) fun position => (each position).get (every position)
  rw [whole] at collected
  cases collected
  exact (Option.some_get (every position)).symm

mutual

/-- A value that decodes at a type is the universal form of what it decodes to. -/
theorem encode_of_decodeAt : (type : GroundTy) → (value : Val carrier) →
    (typed : El carrier type) → decode carrier type value = some typed →
      encode carrier type typed = value
  | .bool, value, typed, decoded => by
    cases value <;> cases decoded
    rfl
  | .nat, value, typed, decoded => by
    cases value <;> cases decoded
    rfl
  | .bounded bound, value, typed, decoded => by
    cases value <;> try cases decoded
    rename_i natural
    change (if below : natural < bound then some ⟨natural, below⟩ else none) = some typed at decoded
    split at decoded
    · cases decoded
      rfl
    · cases decoded
  | .bytes, value, typed, decoded => by
    cases value <;> cases decoded
    rfl
  | .primitive key, value, typed, decoded => by
    cases value <;> try cases decoded
    rename_i found held
    change (if same : found = key then some (same ▸ held) else none) = some typed at decoded
    split at decoded
    · rename_i same
      subst same
      cases decoded
      rfl
    · cases decoded
  | .sequence length item, value, typed, decoded => by
    cases value <;> try cases decoded
    rename_i items
    change (if size : items.size = length then
      collect length fun position =>
        decode carrier (item position) (items[position.val]'(Nat.lt_of_lt_of_eq position.isLt size.symm))
      else none) = some typed at decoded
    split at decoded
    · rename_i size
      change Val.sequence (Array.ofFn fun position => encode carrier (item position) (typed position)) = _
      congr 1
      apply Array.ext (by rw [Array.size_ofFn, size])
      intro index inside _
      rw [Array.getElem_ofFn]
      exact encode_of_decodeAt (item ⟨index, _⟩) _ _ (collect_eq_some decoded ⟨index, _⟩)
    · cases decoded
  | .tuple types, value, typed, decoded => by
    cases value <;> try cases decoded
    rename_i items
    change Val.tuple (encodeAll carrier types typed) = _
    exact congrArg Val.tuple (encodeAll_of_decodeAll types items typed decoded)
  | .variant cases, value, typed, decoded => by
    cases value <;> try cases decoded
    rename_i position payload
    change Val.inject (encodeAny carrier cases typed).1 (encodeAny carrier cases typed).2 = _
    rw [encodeAny_of_decodeAny cases position payload typed decoded]
  | .handle kind naturals types, value, typed, decoded => by
    cases value <;> try cases decoded
    rename_i found sizes held name
    change (if found = kind ∧ sizes = naturals ∧ GroundTy.sameAll held types = true then
      some ⟨name⟩ else none) = some typed at decoded
    split at decoded
    · rename_i same
      obtain ⟨rfl, rfl, sameTypes⟩ := same
      cases GroundTy.eq_of_sameAll _ _ sameTypes
      cases decoded
      rfl
    · cases decoded
termination_by structural type => type

/-- Values that decode at the types of a tuple are the universal forms of what they decode
to. -/
theorem encodeAll_of_decodeAll : (types : List GroundTy) → (values : List (Val carrier)) →
    (typed : ElAll carrier types) → decodeAll carrier types values = some typed →
      encodeAll carrier types typed = values
  | [], [], _, _ => rfl
  | [], _ :: _, _, decoded => by cases decoded
  | _ :: _, [], _, decoded => by cases decoded
  | type :: rest, value :: values, (first, others), decoded => by
    change (match decode carrier type value, decodeAll carrier rest values with
      | some first, some others => some (first, others)
      | _, _ => none) = some (first, others) at decoded
    rcases found : decode carrier type value with _ | heard
    · rw [found] at decoded
      cases decoded
    rcases foundRest : decodeAll carrier rest values with _ | heardRest
    · rw [found, foundRest] at decoded
      cases decoded
    rw [found, foundRest] at decoded
    cases decoded
    change encode carrier type first :: encodeAll carrier rest others = _
    rw [encode_of_decodeAt type value first found,
      encodeAll_of_decodeAll rest values others foundRest]
termination_by structural types => types

/-- A case and a payload that decode at the cases of a variant are the case and the universal
form of the payload of what they decode to. -/
theorem encodeAny_of_decodeAny : (types : List GroundTy) → (position : Nat) →
    (payload : Val carrier) → (typed : ElAny carrier types) →
    decodeAny carrier types position payload = some typed →
      encodeAny carrier types typed = (position, payload)
  | [], _, _, _, decoded => by cases decoded
  | type :: _, 0, payload, typed, decoded => by
    change (decode carrier type payload).map Sum.inl = some typed at decoded
    rcases found : decode carrier type payload with _ | heard
    · rw [found] at decoded
      cases decoded
    rw [found] at decoded
    cases decoded
    change (0, encode carrier type heard) = _
    rw [encode_of_decodeAt type payload heard found]
  | _ :: rest, position + 1, payload, typed, decoded => by
    change (decodeAny carrier rest position payload).map Sum.inr = some typed at decoded
    rcases found : decodeAny carrier rest position payload with _ | heard
    · rw [found] at decoded
      cases decoded
    rw [found] at decoded
    cases decoded
    change ((encodeAny carrier rest heard).1 + 1, (encodeAny carrier rest heard).2) = _
    rw [encodeAny_of_decodeAny rest position payload heard found]
termination_by structural types => types

end

/-- A value that decodes at a type is the universal form of what it decodes to. -/
theorem encode_of_decode {type : GroundTy} {value : Val carrier} {typed : El carrier type}
    (decoded : decode carrier type value = some typed) : encode carrier type typed = value :=
  encode_of_decodeAt type value typed decoded

end Universal

/-! ## The speaker against a chooser of coins -/

section Speaker

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The path of a value of a line: its values heard and its coins drawn. -/
abbrev ValuePath := Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)

/-- The coins at the end of a path, after the last value heard: the index of the next coin of the
open block. -/
def Path.coinsSince {Message CoinType : Type} {Coin : CoinType → Type}
    (path : Path Message CoinType Coin) : Nat :=
  path.foldl (fun count step => match step with
    | .heard _ => 0
    | .coin _ _ => count + 1) 0

/-- The chunks of the values heard along a path. -/
def chunksOf (profile : Nat) (path : ValuePath I) : List (List UInt8) :=
  (Path.messages path).map (writeUniversal I.formats profile)

/-- The value that a `send` says, in its universal form. -/
def sentValue (operation : Operation I) : Option (Val I.carrier) :=
  match encodeAll I.carrier _ operation.arguments with
  | [value] => some value
  | _ => none

/-- The speaker against a chooser of coins, a handler of the speaker's operations in the
program's monad: `send` appends the value said to the path, as heard; `getCoin` hears the coin
that the chooser gives at the path so far and appends it, as drawn; every other operation and
every end is passed on. Its state is the path. -/
def chooserSpeaker (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type) :
    QueryImpl (signature I) (StateT (ValuePath I) (Process I)) :=
  ⟨fun
    | .inl operation => StateT.mk fun path =>
      if operation.declaration.key = Core.send.key then
        match sentValue I operation, decode I.carrier operation.reply (.tuple []) with
        | some value, some reply => pure (reply, path ++ [.heard value])
        | _, _ => exit .fault
      else if operation.declaration.key = Core.getCoin.key then
        if coin : GroundTy.isCoin vocabulary.coinType operation.reply = true then
          pure (choose path ⟨operation.reply, coin⟩,
            path ++ [.coin ⟨operation.reply, coin⟩ (choose path ⟨operation.reply, coin⟩)])
        else exit .reject
      else (·, path) <$> perform operation
    | .inr which => liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which))⟩

/-- **The tie of a speaking group's program to the prover of a record of completeness**: against
every chooser of coins, wherever the hearing run with the record's prover ends, the program ends
having said that run's path. -/
def SpeaksAs {α Transcript : Type} (speaking : Process I α)
    (hearing : Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) Transcript)
    (speak : ValuePath I → Option (Val I.carrier)) : Prop :=
  ∀ (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type) path transcript,
    hearing.spokenPath speak choose [] = some (path, transcript) →
      ∃ result, (simulateQ (chooserSpeaker I choose) speaking).run [] = pure (result, path)

/-- Every coin of a path is the draw of the line at a table of seeds: the draw of the seed of the
cell of the chunks heard before its block, at its index in the block. -/
def LineHits {Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (seeds : List (List UInt8) → Seed) (path : ValuePath I) : Prop :=
  ∀ before type value rest, path = before ++ .coin type value :: rest →
    draw (Path.coinsSince before) type (seeds (chunksOf I profile before)) = some value

/-- The line's coins at a table of seeds: at a path, the draw of the seed of the cell of the
chunks heard, at the index of the coin in its block, or the other chooser's coin where the draw
misses. -/
def lineChoose {Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (seeds : List (List UInt8) → Seed)
    (otherwise : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type) :
    ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type :=
  fun before type =>
    (draw (Path.coinsSince before) type (seeds (chunksOf I profile before))).getD
      (otherwise before type)

end Speaker

/-! ## The read-back law -/

section ReadBack

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- The chunk that a `send` says is the bytes of the universal form of the value it says: its
one argument is the universal form of a value at its one type. -/
theorem sentChunk_send (profile : Nat) (operation : Operation I)
    (sends : operation.declaration.key = Core.send.key) :
    sentChunk I profile operation = (sentValue I operation).map (writeUniversal I.formats profile) := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  have same := declaration_of_key Core.send declaration naturals types admitted rfl
    (by simp only at sends; simp [sends])
  subst same
  have counts := admitted
  simp only [admits, Bool.and_eq_true, beq_iff_eq] at counts
  have noNaturals : naturals = [] := List.eq_nil_of_length_eq_zero counts.1.1.2
  have one := length_of_admitsTypes _ _ counts.1.2
  obtain ⟨type, rfl⟩ : ∃ type, types = [type] := by
    match types, one with
    | [type], _ => exact ⟨type, rfl⟩
  subst noNaturals
  obtain ⟨value, ⟨⟩⟩ := arguments
  change El I.carrier type at value
  show (decode I.carrier type (encode I.carrier type value)).map (writeValue I.formats profile type) =
    (some (encode I.carrier type value)).map (writeUniversal I.formats profile)
  rw [decode_encode, Option.map_some, Option.map_some, writeValue_universal]

/-- The speaker at a `send`: the value said appended to the path, as heard. -/
theorem chooserSpeaker_send
    (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type)
    (operation : Operation I) (sends : operation.declaration.key = Core.send.key)
    (path : ValuePath I) :
    (chooserSpeaker I choose (.inl operation)).run path =
      (match sentValue I operation, decode I.carrier operation.reply (.tuple []) with
      | some value, some reply => pure (reply, path ++ [.heard value])
      | _, _ => exit .fault :
        Process I ((signature I).Range (.inl operation) × ValuePath I)) := by
  simp only [chooserSpeaker, sends]
  rfl

/-- The speaker at a `getCoin`: the chooser's coin at the path so far, appended to the path as
drawn. -/
theorem chooserSpeaker_getCoin
    (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type)
    (operation : Operation I) (hears : operation.declaration.key = Core.getCoin.key)
    (path : ValuePath I) :
    (chooserSpeaker I choose (.inl operation)).run path =
      (if coin : GroundTy.isCoin vocabulary.coinType operation.reply = true then
        pure (choose path ⟨operation.reply, coin⟩,
          path ++ [.coin ⟨operation.reply, coin⟩ (choose path ⟨operation.reply, coin⟩)])
      else exit .reject :
        Process I ((signature I).Range (.inl operation) × ValuePath I)) := by
  have other : (Core.getCoin.key = Core.send.key) = False := eq_false (by decide)
  simp only [chooserSpeaker, hears, other]
  rfl

/-- The speaker at any other operation passes it on. -/
theorem chooserSpeaker_other
    (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type)
    (operation : Operation I) (sends : operation.declaration.key ≠ Core.send.key)
    (hears : operation.declaration.key ≠ Core.getCoin.key) (path : ValuePath I) :
    (chooserSpeaker I choose (.inl operation)).run path =
      ((·, path) <$> perform operation :
        Process I ((signature I).Range (.inl operation) × ValuePath I)) := by
  simp only [chooserSpeaker, sends, hears]
  rfl

/-- An exit is no return. -/
theorem exit_ne_pure {α : Type} (which : Ending) (value : α) :
    (exit which : Process I α) ≠ pure value := by
  intro returns
  obtain ⟨_, asked, _⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp returns
  exact OracleComp.liftM_ne_pure _ _ asked

/-- An operation performed is no return. -/
theorem map_perform_ne_pure {α : Type} (operation : Operation I)
    (after : El I.carrier operation.reply → α) (value : α) :
    after <$> perform operation ≠ pure value := by
  intro returns
  rw [map_eq_bind_pure_comp] at returns
  obtain ⟨_, asked, _⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp returns
  exact OracleComp.liftM_ne_pure _ _ asked

/-- The coins at the end of a path after a value heard: none. -/
theorem Path.coinsSince_heard {Message CoinType : Type} {Coin : CoinType → Type}
    (path : Path Message CoinType Coin) (message : Message) :
    Path.coinsSince (path ++ [.heard message]) = 0 := by
  simp only [Path.coinsSince, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The coins at the end of a path after a coin: one more. -/
theorem Path.coinsSince_coin {Message CoinType : Type} {Coin : CoinType → Type}
    (path : Path Message CoinType Coin) (type : CoinType) (value : Coin type) :
    Path.coinsSince (path ++ [.coin type value]) = Path.coinsSince path + 1 := by
  simp only [Path.coinsSince, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The chunks of a path after a value heard: the chunks before and the value's. -/
theorem chunksOf_heard (profile : Nat) (path : ValuePath I) (value : Val I.carrier) :
    chunksOf I profile (path ++ [.heard value]) =
      chunksOf I profile path ++ [writeUniversal I.formats profile value] := by
  rw [chunksOf, chunksOf, Path.messages_append]
  simp

/-- The chunks of a path after a coin: the chunks before. -/
theorem chunksOf_coin (profile : Nat) (path : ValuePath I) (type : CoinTypeOf vocabulary)
    (value : CoinOf I type) :
    chunksOf I profile (path ++ [.coin type value]) = chunksOf I profile path := by
  rw [chunksOf, chunksOf, Path.messages_append]
  simp

/-- The block of the writer at a path of the speaker, at a table of seeds: none where no coin
follows the last value heard, and otherwise the seed of the cell of the chunks heard, with the
index of the next coin. -/
def blockAt {Seed : Type} (profile : Nat) (seeds : List (List UInt8) → Seed)
    (path : ValuePath I) : Option (Seed × Nat) :=
  if Path.coinsSince path = 0 then none
  else some (seeds (chunksOf I profile path), Path.coinsSince path)

/-- At a table of seeds, the block open at a path, or opened by the cell, is the seed of the
chunks heard, at the index of the next coin. -/
theorem openBlock_blockAt {Seed : Type} (profile : Nat) (seeds : List (List UInt8) → Seed)
    (path : ValuePath I) :
    openBlock (fun said => (pure (seeds said) : Process I Seed)) (chunksOf I profile path)
        (blockAt profile seeds path) =
      pure (seeds (chunksOf I profile path), Path.coinsSince path) := by
  unfold blockAt
  split
  · rename_i none
    rw [none]
    rfl
  · rfl

/-- The writer follows the speaker from any path: where the speaker against a chooser of coins,
from a path, ends with a result at a path, that path extended the first; and where every coin of
it is the line's draw at a table of seeds, the writer at that table, from the chunks of the
first path and its block, ends with the same result at the chunks of the last path and its
block. -/
private theorem writer_of_chooser_from {α Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (seeds : List (List UInt8) → Seed)
    (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type)
    (speaking : Process I α) (start : ValuePath I) {result : α} {path : ValuePath I}
    (spoken : (simulateQ (chooserSpeaker I choose) speaking).run start = pure (result, path)) :
    (∃ rest, path = start ++ rest) ∧ (LineHits I profile draw seeds path →
      (simulateQ (lineWriter I profile draw (fun said => pure (seeds said))) speaking).run
          ⟨chunksOf I profile start, blockAt profile seeds start⟩ =
        pure (result, ⟨chunksOf I profile path, blockAt profile seeds path⟩)) := by
  induction speaking using OracleComp.inductionOn generalizing start with
  | pure value =>
    rw [simulateQ_pure, StateT.run_pure, OracleComp.pure_inj] at spoken
    cases spoken
    refine ⟨⟨[], (List.append_nil _).symm⟩, fun _ => ?_⟩
    rw [simulateQ_pure, StateT.run_pure]
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      rw [simulateQ_run_query_bind] at spoken ⊢
      obtain ⟨answer, step, rest⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp spoken
      by_cases sends : operation.declaration.key = Core.send.key
      · rw [chooserSpeaker_send choose operation sends] at step
        rw [lineWriter_send profile draw _ operation sends, sentChunk_send profile operation sends]
        rcases found : sentValue I operation with _ | value
        · simp only [found] at step
          exact absurd step (exit_ne_pure _ _)
        rcases foundReply : decode I.carrier operation.reply (.tuple []) with _ | reply
        · simp only [found, foundReply] at step
          exact absurd step (exit_ne_pure _ _)
        simp only [found, foundReply, OracleComp.pure_inj] at step ⊢
        subst step
        obtain ⟨⟨after, extended⟩, follows⟩ := ih reply _ rest
        refine ⟨⟨.heard value :: after, by rw [extended]; simp⟩, fun hits => ?_⟩
        simp only [Option.map_some, pure_bind]
        have state : (⟨chunksOf I profile start ++ [writeUniversal I.formats profile value], none⟩ :
            WriterState Seed) = ⟨chunksOf I profile (start ++ [.heard value]),
              blockAt profile seeds (start ++ [.heard value])⟩ := by
          simp only [chunksOf_heard, blockAt, Path.coinsSince_heard, ↓reduceIte]
        rw [state]
        exact follows hits
      by_cases hears : operation.declaration.key = Core.getCoin.key
      · rw [chooserSpeaker_getCoin choose operation hears] at step
        by_cases coin : GroundTy.isCoin vocabulary.coinType operation.reply = true
        · simp only [coin, dite_true, OracleComp.pure_inj] at step
          subst step
          obtain ⟨⟨after, extended⟩, follows⟩ := ih _ _ rest
          dsimp only at extended follows
          refine ⟨⟨.coin ⟨operation.reply, coin⟩ (choose start ⟨operation.reply, coin⟩) :: after,
            by rw [extended]; simp⟩, fun hits => ?_⟩
          have hit := hits start ⟨operation.reply, coin⟩ (choose start ⟨operation.reply, coin⟩)
            after (by rw [extended]; simp)
          rw [lineWriter_getCoin profile draw _ operation hears, openBlock_blockAt, pure_bind]
          have drawn : drawAt I draw (Path.coinsSince start) operation.reply
              (seeds (chunksOf I profile start)) =
              some (choose start ⟨operation.reply, coin⟩) := by
            simp only [drawAt, coin, dite_true]
            exact hit
          simp only [drawn, pure_bind]
          have state : (⟨chunksOf I profile start,
              some (seeds (chunksOf I profile start), Path.coinsSince start + 1)⟩ :
                WriterState Seed) =
              ⟨chunksOf I profile (start ++ [.coin ⟨operation.reply, coin⟩
                (choose start ⟨operation.reply, coin⟩)]),
              blockAt profile seeds (start ++ [.coin ⟨operation.reply, coin⟩
                (choose start ⟨operation.reply, coin⟩)])⟩ := by
            simp only [chunksOf_coin, blockAt, Path.coinsSince_coin, Nat.add_one_ne_zero,
              ↓reduceIte]
          rw [state]
          exact follows hits
        · simp only [coin] at step
          exact absurd step (exit_ne_pure _ _)
      · rw [chooserSpeaker_other choose operation sends hears] at step
        exact absurd step (map_perform_ne_pure _ _ _)
    | inr which =>
      rw [simulateQ_query_bind, StateT.run_bind] at spoken
      obtain ⟨answer, _, _⟩ := (OracleComp.bind_eq_pure_iff _ _ _).mp spoken
      exact nomatch (answer.1 : Empty)

/-- **The writer at a table of seeds says the chunks of the speaker's path**: where the speaker,
against a chooser of coins, says a path whose every coin is the line's draw, the writer of a
proof at the same table, running the speaker, ends with the same result, having said the chunks
of the path's values. -/
theorem writer_of_chooser {α Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (seeds : List (List UInt8) → Seed)
    (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type)
    (speaking : Process I α) {result : α} {path : ValuePath I}
    (spoken : (simulateQ (chooserSpeaker I choose) speaking).run [] = pure (result, path))
    (hits : LineHits I profile draw seeds path) :
    ∃ block, (simulateQ (lineWriter I profile draw (fun said => pure (seeds said))) speaking).run
      ⟨[], none⟩ = pure (result, ⟨chunksOf I profile path, block⟩) :=
  ⟨blockAt profile seeds path,
    (writer_of_chooser_from profile draw seeds choose speaking [] spoken).2 hits⟩

/-- The one type of an operation whose only static parameter is of data is of data: the node is
admitted. -/
theorem isData_coinOf (declaration : OperationDecl) (naturals : List Nat) (types : List GroundTy)
    (one : declaration.statics.types = [.data])
    (admitted : admits vocabulary declaration naturals types = true) :
    GroundTy.isData (coinOf types) = true := by
  simp only [admits, Bool.and_eq_true, one] at admitted
  have data := admitted.1.2
  cases types with
  | nil => simp [admitsTypes] at data
  | cons type rest =>
    cases rest with
    | nil =>
      simp only [admitsTypes, ofClass, Bool.and_true, Bool.and_eq_true] at data
      exact data.2
    | cons _ _ => simp [admitsTypes] at data

/-- A node that receives hears a value of data. -/
theorem isData_reply_of_receive (operation : Operation I)
    (receives : operation.declaration.key = Core.receive.key) :
    GroundTy.isData operation.reply = true := by
  obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
  have same := declaration_of_key Core.receive declaration naturals types admitted rfl
    (by simp only at receives; simp [receives])
  subst same
  exact isData_coinOf Core.receive naturals types rfl admitted

/-- The chunk of a universal value reads back at the profile: at every type of data at which the
value decodes, the reader of a chunk reads what it decodes to. Where the formats of the profile
read back what they write, every value does (`readsBack_of_lawful`); a Boolean does at all
formats (`readsBack_bool`). -/
def ReadsBack (profile : Nat) (value : Val I.carrier) : Prop :=
  ∀ (type : GroundTy), type.isData = true → ∀ typed : El I.carrier type,
    decode I.carrier type value = some typed →
      chunkReader I profile type (writeUniversal I.formats profile value) = some typed

/-- The chunk of a universal value reads back, at a type of data, as what the value decodes to
there. -/
theorem chunkReader_writeUniversal (profile : Nat) (lawful : I.formats.readsBack profile)
    {type : GroundTy} (data : type.isData = true) {value : Val I.carrier}
    {typed : El I.carrier type} (decoded : decode I.carrier type value = some typed) :
    chunkReader I profile type (writeUniversal I.formats profile value) = some typed := by
  rw [← encode_of_decode decoded, ← writeValue_universal]
  have read := readValue_writeValue I.formats profile lawful type data typed []
  rw [List.append_nil] at read
  simp only [chunkReader, read]

/-- Where the formats of a profile read back what they write, every universal value reads back
from its chunk. -/
theorem readsBack_of_lawful {profile : Nat} (lawful : I.formats.readsBack profile)
    (value : Val I.carrier) : ReadsBack profile value :=
  fun _ data _ decoded => chunkReader_writeUniversal profile lawful data decoded

/-- A Boolean reads back from its chunk at every formats: it decodes only at the Boolean type,
whose bytes are the formats' own. -/
theorem readsBack_bool (profile : Nat) (bit : Bool) : ReadsBack (I := I) profile (.bool bit) := by
  intro type _ typed decoded
  cases type with
  | bool =>
    cases decoded
    cases bit <;> rfl
  | _ => cases decoded

/-- A natural reads back from its chunk at every formats, as the value of a bounded type: it
decodes only at the type of naturals and at a bounded type that it is below, whose bytes are the
core's. -/
theorem readsBack_bounded (profile : Nat) (value : Nat) :
    ReadsBack (I := I) profile (.nat value) := by
  intro type _ typed decoded
  have read := Quod.Datum.Bytes.readNatural_writeNatural value []
  rw [List.append_nil] at read
  cases type with
  | nat =>
    cases decoded
    have written : writeUniversal I.formats profile (.nat value) = writeNatural value := by
      simp only [writeUniversal]
    simp only [chunkReader, written, readValue, read]
  | bounded bound =>
    change (if below : value < bound then some ⟨value, below⟩ else none) = some typed at decoded
    split at decoded
    · rename_i below
      cases decoded
      have written : writeUniversal I.formats profile (.nat value) = writeNatural value := by
        simp only [writeUniversal]
      simp only [chunkReader, written, readValue, read, below, ↓reduceDIte]
    · cases decoded
  | _ => cases decoded

/-- The reader from a state of a path heard so far: the chunks heard are those of the path, and
the open block is the seed of their cell at the coins since the last value. On the frames of the
chunks of the rest of a path along which the hearing ends, the reader ends with the hearing's
transcript. -/
private theorem reader_of_path_from {β Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (seeds : List (List UInt8) → Seed) (hearing : Process I β)
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing)
    (heard path : ValuePath I) {transcript : β}
    (reached : (hearingOf I hearing).advance path = some (.done transcript))
    (readable : ∀ message ∈ Path.messages path, ReadsBack profile message)
    (hits : LineHits I profile draw seeds (heard ++ path)) (block : Option (Seed × Nat))
    (fits : block = some (seeds (chunksOf I profile heard), Path.coinsSince heard) ∨
      (block = none ∧ Path.coinsSince heard = 0)) :
    (simulateQ (lineReader I profile draw (fun before => pure (seeds before))) hearing).run
      ⟨chunksOf I profile heard, block, chunkFrames.write (chunksOf I profile path)⟩ >>=
        readerEnd I = pure transcript := by
  induction hearing using OracleComp.inductionOn generalizing heard path block with
  | pure value =>
    cases path with
    | nil =>
      simp only [hearingOfBy_pure, Hearing.advance, Option.some.injEq, Hearing.done.injEq]
        at reached
      subst reached
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, readerEnd]
      rfl
    | cons step rest => simp [Hearing.advance] at reached
  | query_bind asked next ih =>
    cases asked with
    | inl operation =>
      obtain ⟨member, onlyNext⟩ := only
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      have hearing : hearingOf I (liftM ((signature I).query (.inl operation)) >>= next) =
          hearingAtBy I (decode I.carrier) operation fun reply => hearingOf I (next reply) :=
        hearingOfBy_query_bind (decode I.carrier) operation next
      rw [hearing] at reached
      rw [simulateQ_run_query_bind]
      rcases member with coinKey | receiveKey
      · obtain ⟨coin, drawn⟩ := hearingAtBy_coin (decode I.carrier) operation
          (fun reply => hearingOf I (next reply)) coinKey
        rw [drawn] at reached
        rcases path with _ | ⟨_ | ⟨said, value⟩, rest⟩
        · simp [Hearing.advance] at reached
        · simp [Hearing.advance] at reached
        simp only [Hearing.advance] at reached
        split at reached
        · rename_i same
          subst same
          have opened : openBlock (fun before => (pure (seeds before) : Process I Seed))
              (chunksOf I profile heard) block =
                pure (seeds (chunksOf I profile heard), Path.coinsSince heard) := by
            rcases fits with rfl | ⟨rfl, zero⟩
            · rfl
            · simp [openBlock, zero]
          have hit := hits heard ⟨operation.reply, coin⟩ value rest rfl
          have drawsAt : drawAt I draw (Path.coinsSince heard) operation.reply
              (seeds (chunksOf I profile heard)) = some value := by
            simp only [drawAt, coin, dite_true]
            exact hit
          rw [lineReader_coin profile draw _ operation coinKey]
          simp only [opened, pure_bind, drawsAt]
          have after := ih value (onlyNext value) (heard ++ [.coin ⟨operation.reply, coin⟩ value])
            rest reached (by simpa using readable) (by simpa using hits)
            (some (seeds (chunksOf I profile heard), Path.coinsSince heard + 1))
            (Or.inl (by rw [chunksOf_coin, Path.coinsSince_coin]))
          rw [chunksOf_coin] at after
          exact after
        · cases reached
      · rw [hearingAtBy_receive (decode I.carrier) operation _ receiveKey] at reached
        rcases path with _ | ⟨_ | ⟨said, value⟩, rest⟩
        · simp [Hearing.advance] at reached
        swap
        · simp [Hearing.advance] at reached
        rename_i message
        simp only [Hearing.advance] at reached
        rcases decoded : decode I.carrier operation.reply message with _ | typed
        · rw [decoded] at reached
          cases rest <;> simp [Hearing.advance] at reached
        rw [decoded] at reached
        have chunks : chunksOf I profile (.heard message :: rest) =
            writeUniversal I.formats profile message :: chunksOf I profile rest := rfl
        have framed : chunkFrames.next (chunkFrames.write (chunksOf I profile
            (.heard message :: rest))) =
              some (writeUniversal I.formats profile message,
                chunkFrames.write (chunksOf I profile rest)) := by
          rw [chunks]
          exact chunkFrames.readsBack _ _
        have read := readable message (by simp)
          operation.reply (isData_reply_of_receive operation receiveKey) typed decoded
        rw [lineReader_receive profile draw _ operation receiveKey]
        simp only [framed, read, pure_bind]
        have after := ih typed (onlyNext typed) (heard ++ [.heard message]) rest reached
          (fun other inside => readable other (by simp [inside])) (by simpa using hits) none (Or.inr ⟨rfl, Path.coinsSince_heard heard message⟩)
        rw [chunksOf_heard] at after
        exact after
    | inr which =>
      have rejects : (hearingOf I (liftM ((signature I).query (.inr which)) >>= next) :
          Hearing (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I) β) = .reject := rfl
      rw [rejects] at reached
      cases path <;> simp [Hearing.advance] at reached

/-- **The reader at a table of seeds hears the path back**: where the hearing of a program over
universal values ends along a path whose every coin is the line's draw, the reader of the line at
the same table, on the frames of the chunks of the path's values, ends with the same transcript.
Every value heard along the path reads back from its chunk. -/
theorem reader_of_path {β Seed : Type} (profile : Nat)
    (draw : Nat → (type : CoinTypeOf vocabulary) → Seed → Option (CoinOf I type))
    (seeds : List (List UInt8) → Seed) (hearing : Process I β)
    (only : Effects.Only [Core.coin.key, Core.receive.key] hearing)
    {path : ValuePath I} {transcript : β}
    (reached : (hearingOf I hearing).advance path = some (.done transcript))
    (readable : ∀ message ∈ Path.messages path, ReadsBack profile message)
    (hits : LineHits I profile draw seeds path) :
    (simulateQ (lineReader I profile draw (fun before => pure (seeds before))) hearing).run
      ⟨[], none, chunkFrames.write (chunksOf I profile path)⟩ >>= readerEnd I = pure transcript := by
  exact reader_of_path_from profile draw seeds hearing only [] path reached readable
    (by simpa using hits) none (Or.inr ⟨rfl, rfl⟩)

end ReadBack

/-! ## The coins of a block that a profile permits -/

section Permitted

variable {Message CoinType : Type} {Coin : CoinType → Type} {Transcript Later : Type}
  {ok : CoinType → Prop} {width : Nat}

/-- A hearing process permits the coins of another that follows it where the other draws no coin
before it hears: the open block of the first is not extended. -/
theorem Hearing.permitsWithin_bind {after : Transcript → Hearing Message CoinType Coin Later}
    (later : ∀ transcript, (after transcript).permitsWithin ok width 0) :
    (hearing : Hearing Message CoinType Coin Transcript) → {remaining : Nat} →
      hearing.permitsWithin ok width remaining →
        (hearing.bind after).permitsWithin ok width remaining
  | .done transcript, _, _ =>
    Hearing.permitsWithin_mono (fun _ held => held) _ (later transcript) le_rfl (Nat.zero_le _)
  | .reject, _, _ => trivial
  | .hear next, _, held => fun message =>
    Hearing.permitsWithin_bind later (next message) (held message)
  | .coin _ _, 0, held => held.elim
  | .coin _ next, _ + 1, held =>
    ⟨held.1, fun value => Hearing.permitsWithin_bind later (next value) (held.2 value)⟩

/-- A hearing process with its transcript through a function permits what it permits. -/
theorem Hearing.permitsWithin_map (change : Transcript → Later) :
    (hearing : Hearing Message CoinType Coin Transcript) → {remaining : Nat} →
      hearing.permitsWithin ok width remaining →
        (hearing.map change).permitsWithin ok width remaining
  | .done _, _, _ => trivial
  | .reject, _, _ => trivial
  | .hear next, _, held => fun message =>
    Hearing.permitsWithin_map change (next message) (held message)
  | .coin _ _, 0, held => held.elim
  | .coin _ next, _ + 1, held =>
    ⟨held.1, fun value => Hearing.permitsWithin_map change (next value) (held.2 value)⟩

/-- Rounds whose every round hears before it draws, each permitted, are permitted and hear
before they draw: no block holds coins of two rounds. -/
theorem Interaction.iterate_permitsWithin {Claim : Type}
    {body : Nat → Interaction Message CoinType Coin Claim Transcript Claim}
    {output : Nat → Claim → Transcript → Claim}
    (each : ∀ round claim, ((body round).hearing claim).permitsWithin ok width 0) :
    (rounds first : Nat) → (claim : Claim) →
      ((Interaction.iterate body output rounds first).hearing claim).permitsWithin ok width 0
  | 0, _, _ => trivial
  | rounds + 1, first, claim =>
    Hearing.permitsWithin_bind
      (fun _ => Hearing.permitsWithin_map _ _
        (Interaction.iterate_permitsWithin each rounds (first + 1) _))
      _ (each first claim)

/-- In a hearing process that a profile permits, a coin at which a path stands is of a type that
is ok, at an index within the width: fewer coins than the width come after the last value heard,
counted from a path before the process with at most the width less the coins left. -/
theorem Hearing.permitsWithin_coin [DecidableEq CoinType] :
    (before : Path Message CoinType Coin) → (hearing : Hearing Message CoinType Coin Transcript) →
    {remaining : Nat} → hearing.permitsWithin ok width remaining →
    (start : Path Message CoinType Coin) → Path.coinsSince start + remaining ≤ width →
    {type : CoinType} → {next : Coin type → Hearing Message CoinType Coin Transcript} →
    hearing.advance before = some (.coin type next) →
      ok type ∧ Path.coinsSince (start ++ before) < width
  | [], hearing, remaining, held, start, fits, type, next, reached => by
    simp only [Hearing.advance, Option.some.injEq] at reached
    subst reached
    cases remaining with
    | zero => exact held.elim
    | succ remaining => exact ⟨held.1, by rw [List.append_nil]; omega⟩
  | step :: rest, hearing, remaining, held, start, fits, type, next, reached => by
    cases hearing with
    | done _ => cases step <;> cases reached
    | reject => cases step <;> cases reached
    | hear later =>
      cases step with
      | coin _ _ => cases reached
      | heard message =>
        have found := Hearing.permitsWithin_coin rest (later message) (held message)
          (start ++ [.heard message]) (by rw [Path.coinsSince_heard]; omega) reached
        simpa using found
    | coin drawn later =>
      cases step with
      | heard _ => cases reached
      | coin said value =>
        simp only [Hearing.advance] at reached
        split at reached
        · rename_i same
          subst same
          cases remaining with
          | zero => exact held.elim
          | succ remaining =>
            have found := Hearing.permitsWithin_coin rest (later value) (held.2 value)
              (start ++ [.coin said value]) (by rw [Path.coinsSince_coin]; omega) reached
            simpa using found
        · cases reached

/-- **The coins of a path in a hearing process that a profile permits**: every coin of a path
that the process follows is of a type that is ok, at an index within the width of its block. -/
theorem Hearing.permitsWithin_path [DecidableEq CoinType]
    {hearing : Hearing Message CoinType Coin Transcript} {remaining : Nat}
    (held : hearing.permitsWithin ok width remaining) (within : remaining ≤ width)
    {before rest : Path Message CoinType Coin} {type : CoinType} {value : Coin type}
    {after : Hearing Message CoinType Coin Transcript}
    (reached : hearing.advance (before ++ .coin type value :: rest) = some after) :
    ok type ∧ Path.coinsSince before < width := by
  rw [Hearing.advance_append] at reached
  cases found : hearing.advance before with
  | none => rw [found] at reached; cases reached
  | some standing =>
    rw [found, Option.bind_some] at reached
    cases standing with
    | done _ => cases reached
    | reject => cases reached
    | hear _ => cases reached
    | coin drawn next =>
      simp only [Hearing.advance] at reached
      split at reached
      · rename_i same
        subst same
        simpa using Hearing.permitsWithin_coin before hearing held []
          (by show 0 + remaining ≤ width; omega) found
      · cases reached

end Permitted

end

end Demonstrandum
