module

public import Demonstrandum.Bridge.Reading
public import Demonstrandum.Theory.Speaking

/-!
# The wire of a speaking program

The program of the speaking group of a scheme over a line is a process over the operations of
the vocabulary. Read at the wire (`classify`), it is a speaker of the theory
(`Demonstrandum.Speaking`): a `send` says its value in its universal form (`sentValue`), a
`getCoin` awaits the coin of its type, and every other operation and every end is the speaker's
own, so the theory's handler that listens (`Demonstrandum.listen`) runs it.

The speaker against a chooser of coins (`chooserSpeaker`) is that handler after the wire is
read, the own operations passed on and each coin given by the chooser at the path so far. It is
no handler of its own: its steps are the handler's (`chooserSpeaker_send`,
`chooserSpeaker_getCoin`, `chooserSpeaker_other`).
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

section Speaker

variable {vocabulary : Vocabulary} (I : Interpretation vocabulary)

/-- The path of a value of a line: its values heard and its coins drawn. -/
abbrev ValuePath := Path (Val I.carrier) (CoinTypeOf vocabulary) (CoinOf I)

/-- The value that a `send` says, in its universal form. -/
def sentValue (operation : Operation I) : Option (Val I.carrier) :=
  match encodeAll I.carrier _ operation.arguments with
  | [value] => some value
  | _ => none

/-- A speaker of a line: its values are universal, its coins the interpretation's, and its own
operations are the operations and the ends of the vocabulary. -/
abbrev LineSpeaking (α : Type) : Type :=
  Speaking (signature I) (Val I.carrier) (CoinOf I) α

/-- An end with no value, in a speaker. -/
def leave (which : Ending) {α : Type} : LineSpeaking I α :=
  (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query (.inr (.inr which))) :
    LineSpeaking I _) >>= fun impossible => Empty.elim impossible

/-- **The wire read off a program of the speaking group**: `send` says the value in its
universal form, `getCoin` awaits the coin of its type, and every other operation and every end
is the speaker's own. -/
def classify : QueryImpl (signature I) (LineSpeaking I) :=
  ⟨fun
    | .inl operation =>
      if operation.declaration.key = Core.send.key then
        match sentValue I operation, decode I.carrier operation.reply (.tuple []) with
        | some value, some reply =>
          (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
            (.inl (.say value))) : LineSpeaking I Unit) >>= fun _ => pure reply
        | _, _ => leave I .fault
      else if operation.declaration.key = Core.getCoin.key then
        if coin : GroundTy.isCoin vocabulary.coinType operation.reply = true then
          (liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
            (.inl (.coin ⟨operation.reply, coin⟩))) : LineSpeaking I _)
        else leave I .reject
      else liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inr (.inl operation)))
    | .inr which => liftM ((wireSpec (Val I.carrier) (CoinOf I) + signature I).query
        (.inr (.inr which)))⟩

/-- The source of coins of a chooser. -/
def chosen (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type) :
    ValuePath I → (type : CoinTypeOf vocabulary) → Process I (CoinOf I type) :=
  fun path type => pure (choose path type)

/-- An end with no value, heard by the handler that listens, is the end. -/
theorem said_leave (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type)
    (which : Ending) {α : Type} (path : ValuePath I) :
    Speaking.said onward (chosen I choose) (leave I which : LineSpeaking I α) path =
      exit which := by
  unfold leave
  rw [Speaking.said_own]
  unfold exit
  exact bind_congr fun impossible => Empty.elim impossible

/-- **The speaker against a chooser of coins**, a handler of a speaking program's operations in
the program's monad: the handler that listens, after the wire is read. A `send` appends the
value said to the path, as heard; a `getCoin` hears the coin that the chooser gives at the path
so far and appends it, as drawn; every other operation and every end is passed on. Its state is
the path. -/
def chooserSpeaker (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type) :
    QueryImpl (signature I) (StateT (ValuePath I) (Process I)) :=
  ⟨fun asked => simulateQ (listen onward (chosen I choose)) (classify I asked)⟩

end Speaker

section Steps

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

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
  change Speaking.said onward (chosen I choose) (classify I (.inl operation)) path = _
  simp only [classify, sends, ↓reduceIte]
  rcases sentValue I operation with _ | value
  · exact said_leave I choose .fault path
  · rcases decode I.carrier operation.reply (.tuple []) with _ | reply
    · exact said_leave I choose .fault path
    · exact (Speaking.said_say onward (chosen I choose) value (fun _ => pure reply) path).trans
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
  change Speaking.said onward (chosen I choose) (classify I (.inl operation)) path = _
  have other : (Core.getCoin.key = Core.send.key) = False := eq_false (by decide)
  simp only [classify, hears, other, ↓reduceIte]
  by_cases coin : GroundTy.isCoin vocabulary.coinType operation.reply = true
  · simp only [coin, ↓reduceDIte]
    rw [← bind_pure (liftM _)]
    exact (Speaking.said_coin onward (chosen I choose) ⟨operation.reply, coin⟩ pure path).trans
      rfl
  · simp only [coin, Bool.false_eq_true, ↓reduceDIte]
    exact said_leave I choose .reject path

/-- The speaker at any other operation passes it on. -/
theorem chooserSpeaker_other
    (choose : ValuePath I → (type : CoinTypeOf vocabulary) → CoinOf I type)
    (operation : Operation I) (sends : operation.declaration.key ≠ Core.send.key)
    (hears : operation.declaration.key ≠ Core.getCoin.key) (path : ValuePath I) :
    (chooserSpeaker I choose (.inl operation)).run path =
      ((·, path) <$> perform operation :
        Process I ((signature I).Range (.inl operation) × ValuePath I)) := by
  change Speaking.said onward (chosen I choose) (classify I (.inl operation)) path = _
  simp only [classify, sends, hears, ↓reduceIte]
  rw [← bind_pure (liftM _)]
  exact (Speaking.said_own onward (chosen I choose) (.inl operation) pure path).trans
    (map_eq_bind_pure_comp _ _ _).symm

end Steps

end

end Demonstrandum
