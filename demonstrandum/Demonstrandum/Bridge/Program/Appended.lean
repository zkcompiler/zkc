module

public import Demonstrandum.Semantics.Steps
public import Demonstrandum.Semantics.Checked.Body
public import Demonstrandum.Semantics.Checked.Strict
public import Demonstrandum.Semantics.Types.Instantiate
public import Demonstrandum.Semantics.Types.Size

/-!
# Code that is given more naturals after those in scope

The live code of a group of a description is given the naturals of the description and then
the address of each role. What is written over the naturals in scope reads alike with more
naturals after them: a size and a natural expression (`sized_append`, `strict_append`) and a
type (`Quod.Datum.Ty.eval_append_naturals`), which this module gives to the tie of a
description to its code. A parameter past the naturals in scope reads one of the naturals
after them: the address of a role (`sized_address`).

The tie reads these with the laws of a checked body, which come with this module: how a
statement of code is checked, and that two steps of a check that give a value each gave one
(`Quod.Datum.Check.of_bind`).
-/

namespace Demonstrandum

open Quod.Datum

public section

/-! ## The naturals after those in scope -/

/-- The address of a player, read as the natural after the description's own. -/
theorem sized_address (naturals addresses indices : List Nat) (player : Nat) :
    sized (naturals ++ addresses) indices (.parameter (naturals.length + player)) =
      inScope addresses[player]? := by
  by_cases within : player < addresses.length
  · simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter,
      within, inScope, List.getD_eq_getElem?_getD]
  · simp [sized_eq, Size.wellScoped_parameter, within, inScope]

/-- The addresses of players, read as naturals after the description's own. -/
theorem sized_addresses (naturals addresses indices : List Nat) : (players : List Nat) →
    (players.map (Size.parameter <| naturals.length + ·)).mapM
        (sized (naturals ++ addresses) indices) =
      inScope (players.mapM (addresses[·]?))
  | [] => rfl
  | player :: rest => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, sized_address,
      sized_addresses naturals addresses indices rest]
    cases addresses[player]? <;> cases rest.mapM (addresses[·]?) <;> rfl

/-- A size that has no value is a fault. -/
theorem sized_fault (naturals indices : List Nat) : (sizes : List Size) → (which : Ending) →
    sizes.mapM (sized naturals indices) = .error which → which = .fault
  | [], _, failed => by cases failed
  | size :: rest, which, failed => by
    rw [List.mapM_cons] at failed
    cases first : sized naturals indices size with
    | error other =>
      rw [first] at failed
      obtain rfl : other = which := Except.error.inj failed
      rw [sized_eq] at first
      split at first
      · cases first
      · exact (Except.error.inj first).symm
    | ok value =>
      rw [first] at failed
      cases others : rest.mapM (sized naturals indices) with
      | error other =>
        rw [others] at failed
        obtain rfl : other = which := Except.error.inj failed
        exact sized_fault naturals indices rest other others
      | ok values => rw [others] at failed; cases failed

end

end Demonstrandum
