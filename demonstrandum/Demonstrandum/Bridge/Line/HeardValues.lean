module

public import Demonstrandum.Bridge.Line.LineReader
public import Demonstrandum.Semantics.Binders.Rules

/-!
# Code that hears values of a type, heard through a reader

Code hears a value of a ground type at the node that receives at the type (`hearAt`). Heard
through a reader, it is a node that hears a message and goes on at what the reader reads of it at
the type, or rejects (`hearingOfBy_hearAt`). It is stated where the node is admitted at the type:
where it is not, the code faults.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum Quod.Datum.Binders OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v}

/-- A node whose key hears a value hears a message and goes on at what the reader reads of it
at the node's reply, or rejects. -/
theorem hearingAtBy_hears {Message α : Type} (read : Reader I Message) (operation : Operation I)
    (after : El I.carrier operation.reply → Hearing Message (CoinTypeOf v) (CoinOf I) α)
    (hears : Core.hearsValue operation.declaration.key = true) :
    hearingAtBy I read operation after = .hear fun message =>
      match read operation.reply message with
      | some value => after value
      | none => .reject := by
  unfold hearingAtBy
  split
  · rfl
  · rename_i other
    exact absurd hears other

/-- **Code that hears a value of a type, heard through a reader**, where the node is admitted:
a message heard, and what follows at what the reader reads of it at the type, or a
rejection. -/
theorem hearingOfBy_hearAt {Message α : Type} (read : Reader I Message) (ground : GroundTy)
    (admitted : admits v Core.receive [] [ground] = true)
    (next : El I.carrier ground → Process I α) :
    hearingOfBy I read (hearAt I ground next) = .hear fun message =>
      match read ground message with
      | some value => hearingOfBy I read (next value)
      | none => .reject := by
  rw [hearAt_admitted admitted]
  show hearingAtBy I read (receiveAt I ground admitted)
    (fun reply => hearingOfBy I read (next (heardOf I admitted reply))) = _
  refine (hearingAtBy_receive read (receiveAt I ground admitted) _ rfl).trans
    (congrArg Hearing.hear (funext fun message => ?_))
  have same : read (receiveAt I ground admitted).reply message = read ground message := rfl
  cases found : read ground message with
  | none => simp only [same, found]
  | some value => simp only [same, found]; rfl

end

end Demonstrandum
