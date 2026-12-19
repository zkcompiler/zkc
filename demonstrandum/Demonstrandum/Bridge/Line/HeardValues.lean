module

public import Demonstrandum.Bridge.Line.LineReader
public import Demonstrandum.Semantics.Binders.Rules
public import Demonstrandum.Semantics.Checked.SafeLaws
public import Demonstrandum.Theory.Interaction.Through

/-!
# Code that hears values of a type, heard through a reader

Code hears a value of a ground type at the node that receives at the type (`hearAt`), and a
count of them in turn (`hearVector`). Heard through a reader, the first is a node that hears a
message and goes on at what the reader reads of it at the type, or rejects
(`hearingOfBy_hearAt`); the second is that many messages heard in turn, each read at the type
(`hearingOfBy_hearVector`). Both are stated where the node is admitted at the type: where it is
not, the code faults.

**Safe code hears only where the node is admitted** (`admitted_of_safe_hearAt`,
`admitted_of_safe_hearVector`): a process no path of which ends with a fault, and which hears
a value of a type first, has the node admitted at the type. So the admission is no premise of
its own where the code is checked: checked code in hand is safe
(`meaning_safe`).

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum Quod.Datum.Binders OracleSpec OracleComp

public section

variable {v : Vocabulary} {I : Interpretation v}

/-! ## Safety and the admission of the node that hears -/

/-- A process is safe where a function of its value is, at the values that the function gives
good ones of. -/
theorem safe_of_map {α β : Type} {allowed : Operation I → Prop} {good : β → Prop}
    {process : Process I α} {change : α → β} (safe : Safe I allowed good (change <$> process)) :
    Safe I allowed (fun value => good (change value)) process := by
  induction process using OracleComp.inductionOn with
  | pure value => exact safe
  | query_bind node next ih =>
    rw [map_bind] at safe
    cases node with
    | inl operation => exact ⟨safe.1, fun reply => ih reply (safe.2 reply)⟩
    | inr which => exact safe

/-- **Safe code that hears a value of a type has the node admitted at the type.** -/
theorem admitted_of_safe_hearAt {α : Type} {allowed : Operation I → Prop} {good : α → Prop}
    (ground : GroundTy) (next : El I.carrier ground → Process I α)
    (safe : Safe I allowed good (hearAt I ground next)) :
    admits v Core.receive [] [ground] = true := by
  by_cases admitted : admits v Core.receive [] [ground] = true
  · exact admitted
  · rw [hearAt_refused admitted] at safe
    exact absurd rfl safe

/-- Safe code that hears a count of values of a type that is not zero has the node admitted at
the type. -/
theorem admitted_of_safe_hearVector {β : Type} {allowed : Operation I → Prop} {good : β → Prop}
    (ground : GroundTy) (count : Nat) (finish : (Fin count → El I.carrier ground) → β)
    (safe : Safe I allowed good (finish <$> hearVector I ground count)) (some : 0 < count) :
    admits v Core.receive [] [ground] = true := by
  cases count with
  | zero => exact absurd some (Nat.lt_irrefl 0)
  | succ count =>
    rw [hearVector, map_hearAt] at safe
    exact admitted_of_safe_hearAt _ _ safe

/-! ## The hearing through a reader -/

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

/-- **Code that hears a count of values of a type, heard through a reader**, where the node is
admitted if the count is not zero: that many messages heard in turn, each read at the type, and
a function of the list of them where the code gives that function of the values by place. -/
theorem hearingOfBy_hearVector {Message β : Type} (read : Reader I Message) (ground : GroundTy) :
    (count : Nat) → (0 < count → admits v Core.receive [] [ground] = true) →
    (finish : (Fin count → El I.carrier ground) → β) →
    (onList : List (El I.carrier ground) → β) →
    (∀ heard, finish heard = onList (List.ofFn heard)) →
    hearingOfBy I read (finish <$> hearVector I ground count) =
      ((hearList count).reading (read ground)).map onList
  | 0, _, finish, onList, same => by
    show Hearing.done (finish _) = Hearing.done (onList [])
    rw [same]
    rfl
  | count + 1, admitted, finish, onList, same => by
    have here := admitted (Nat.succ_pos count)
    rw [hearVector, map_eq_bind_pure_comp, hearAt_bind, hearingOfBy_hearAt read ground here,
      hearList_succ]
    simp only [Hearing.reading, Hearing.map]
    refine congrArg _ (funext fun said => ?_)
    cases read ground said with
    | none => rfl
    | some first =>
      simp only []
      rw [Hearing.reading_map, Hearing.map_map, ← map_eq_bind_pure_comp, Functor.map_map]
      refine hearingOfBy_hearVector read ground count (fun _ => here) _ _ fun heard => ?_
      rw [same]
      simp only [Function.comp, List.ofFn_succ, Fin.cases_zero, Fin.cases_succ]

end

end Demonstrandum
