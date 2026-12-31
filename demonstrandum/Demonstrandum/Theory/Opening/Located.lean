module

public import Demonstrandum.Theory.Opening.Budgets

/-!
# Decisions positioned at handles and carried through a map of handles

Every query of a program over queries asks one of a list of handles where the handle of every
query along every branch of its answers is in the list (the probability library's
`AllQueriesSatisfy`). A map of handles gives the handler that asks each
query at the handle through the map (`redirect`). A decision at names resolved by position at
handles through a map is the decision resolved at the handles and then redirected through the
map (`position_map`); the map need not be one-to-one. So the decision of an interaction at names
over one representation of handles, at handles through a map, is its decision over the other,
redirected (`decision_map`). A redirected program answered by a function is the program answered
by the function at the handles through the map (`simulate_redirect`).

Resolving a name by its position among the handles (`byPosition`, of
`Demonstrandum.Theory.Oracle`) asks the handle at the name, or rejects at once where no handle
of the query's label is there. Every query of the decision so resolved asks one of the handles,
and the decision stays within the budget of the decision at names (`position_fits`): the count
and the tariffs hold on every branch, inconsistent answers included.
-/

namespace Demonstrandum.Opening

open OracleSpec OracleComp
open PFunctor.FreeM (IsChargeBound)

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}


variable {Handle Other : Label → Type} {α β : Type}

/-- The handler that asks each query at the handle through a map of handles. -/
def redirect (f : ∀ l, Handle l → Other l) :
    QueryImpl (Queries Label Handle Position Reply)
      (OracleComp (Queries Label Other Position Reply)) :=
  ⟨fun q => liftM ((Queries Label Other Position Reply).query ⟨q.1, f q.1 q.2.1, q.2.2⟩)⟩

variable [DecidableEq Label]

/-- This transport does not require the map on handles to be injective. -/
theorem position_map (f : ∀ l, Handle l → Other l) (handles : Handles Label Handle)
    (c : OracleComp (Queries Label (Name Label) Position Reply) α) :
    (simulateQ (byPosition (Handles.mapHandle f handles)) c).run =
      simulateQ (redirect f) (simulateQ (byPosition handles) c).run := by
  induction c using OracleComp.inductionOn with
  | pure value => simp
  | query_bind q next ih =>
    obtain ⟨l, name, pos⟩ := q
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM]
    rcases found : handles[name]? with _ | ⟨k, h⟩
    · simp [byPosition, Handles.mapHandle, found]
    by_cases same : k = l
    · subst same
      have asks : (byPosition (Reply := Reply) handles) ⟨k, name, pos⟩ =
          OptionT.lift (liftM ((Queries Label Handle Position Reply).query ⟨k, h, pos⟩)) := by
        simp [byPosition, found]
      have mapped : (byPosition (Reply := Reply) (Handles.mapHandle f handles)) ⟨k, name, pos⟩ =
          OptionT.lift (liftM ((Queries Label Other Position Reply).query ⟨k, f k h, pos⟩)) := by
        simp [byPosition, Handles.mapHandle, found]
      rw [asks, mapped]
      simp only [OptionT.run_lift, bind_assoc, pure_bind, simulateQ_bind, simulateQ_spec_query, ih]
      rfl
    · simp [byPosition, Handles.mapHandle, found, same]

/-- A name resolved at a handle, or rejected immediately. Both the tariff
and the count are preserved even on inconsistent answer sequences. -/
theorem position_fits (handles : Handles Label Handle)
    (c : OracleComp (Queries Label (Name Label) Position Reply) α)
    (out : Option α → β) (f : Label → Nat) {n w : Nat}
    (bound : IsChargeBound c (charge f) (n, w)) :
    AllQueriesSatisfy (out <$> (simulateQ (byPosition handles) c).run)
        (fun q => (⟨q.1, q.2.1⟩ : (l : Label) × Handle l) ∈ handles) ∧
      IsChargeBound (out <$> (simulateQ (byPosition handles) c).run) (charge f) (n, w) := by
  induction c using OracleComp.inductionOn generalizing n w with
  | pure value => simp
  | query_bind q next ih =>
    obtain ⟨l, name, pos⟩ := q
    rw [isChargeBound_query_bind_iff] at bound
    simp only [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM]
    rcases found : handles[name]? with _ | ⟨k, h⟩
    · simp [byPosition, found]
    by_cases same : k = l
    · subst same
      have step := fun a => ih a (bound.2.2 a)
      have asks : (byPosition (Reply := Reply) handles) ⟨k, name, pos⟩ =
          OptionT.lift (liftM ((Queries Label Handle Position Reply).query ⟨k, h, pos⟩)) := by
        simp [byPosition, found]
      rw [asks]
      simp only [OptionT.run_lift, bind_assoc, pure_bind, map_bind]
      exact ⟨(allQueriesSatisfy_query_bind_iff _ _ _).2
          ⟨List.mem_of_getElem? found, fun a => (step a).1⟩,
        (isChargeBound_query_bind_iff _ _).2 ⟨bound.1, bound.2.1, fun a => (step a).2⟩⟩
    · simp [byPosition, found, same]

/-- The decision of an interaction at names over handles through a map is its decision over the
handles, redirected through the map. -/
theorem decision_map
    (names : NamedInteraction Plain Label CoinType Coin Position Reply Claim View Output)
    (f : ∀ l, Handle l → Other l) (claim : Claim) (view : View) (handles : Handles Label Handle) :
    ((names.over Other).decision claim (view, Handles.mapHandle f handles)).run =
      simulateQ (redirect f) ((names.over Handle).decision claim (view, handles)).run := by
  simp only [NamedInteraction.over, decideWith, OptionT.run_mk, position_map, simulateQ_map]

omit [DecidableEq Label] in
/-- A redirected program answered by a function is the program answered by the function at the
handles through the map. -/
theorem simulate_redirect (f : ∀ l, Handle l → Other l)
    (answers : QueryImpl (Queries Label Other Position Reply) Id)
    (c : OracleComp (Queries Label Handle Position Reply) α) :
    (simulateQ answers (simulateQ (redirect f) c)).run =
      (simulateQ (⟨fun q => answers ⟨q.1, f q.1 q.2.1, q.2.2⟩⟩ :
        QueryImpl (Queries Label Handle Position Reply) Id) c).run := by
  induction c using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact ih _

end

end Demonstrandum.Opening
