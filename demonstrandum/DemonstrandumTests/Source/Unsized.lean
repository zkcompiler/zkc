module

import Demonstrandum.Semantics.Kind
import Demonstrandum.Source.Unsized.Computed
import Demonstrandum.Source.Unsized.Round
import DemonstrandumTests.Support.Unwritten
import QuodTests.Support.KernelRfl

/-!
# Typed code in a description

A round whose output claim is a position below a bound (`named`): the prover says a position, and
the told check asks that it is the one of the claim. A value of typed code has no bounds, so the
theorem on what a round gives asks that the one that the decision gives is a value of the output's
type. Here it is, and at every natural it is not (`no_tight`).

Then what is refused: a wire with a message that is committed or with a row of challenges, a
description that is no round, a slot of an instance, and a computation that reads another value than
those that are named or that is another expression.
-/

namespace DemonstrandumTests.Source.Unsized

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source

def vocabulary : Vocabulary := ⟨[], [], [], []⟩

def model : Interpretation vocabulary where
  checked := by decide +kernel
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

/-! ## A round that names a position -/

/-- A position below `n + 1`. -/
def position : Ty := .bounded (.add (.parameter 0) (.literal 1))

/-- The function `same<n>(claim, message)`: whether two positions are the same. -/
def same : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨1, [position, position], .bool, ⟨[], []⟩⟩
  body := .mk [.compute .bool (.function Core.dataEq.key ⟨[], [position]⟩ [1, 0])] 0

/-- **A protocol `named<n>(claim)`**: the prover says a position, the told check asks that it is the
claim, and the output claim is the claim. After the check stand `steps` that everyone computes, and
the output is the value at `last`. -/
def namedWith (steps : List Step) (last : Nat) : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [same.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 1
    roles := [⟨false, position, Core.unit, ⟨[], []⟩, [.fixed Core.send.key], []⟩,
      ⟨true, Core.unit, Core.unit, ⟨[], []⟩, [], []⟩]
    claim := position
    output := position
    transcript := .tuple [position]
    decisionInterface := ⟨[], []⟩ }
  body := .mk ([.send 0 position 1, .tell 0 [.parameter 0] [3, 0]] ++ steps ++
    [.shared (.compute Core.unit (.tuple []))]) [last, 0, 0]

/-- It linked with its check, at `leading` naturals of an instance. -/
def linkedWith (leading : Nat) (steps : List Step) (last : Nat) : ResolvedDescription :=
  .mk (namedWith steps last) leading [] [] [(.mk same 0 [] [] [] [], [])] [] []

def named : ResolvedDescription := linkedWith 0 [] 4

/-- Its decision as typed code: the scope begins with the claim and the wire. -/
def namedTyped : Judgement [] where
  parameters := [.nat, .tuple [.nat]]
  result := .nat
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .call (.compute (.equal .nat (.at 1 rfl) (.at 0 rfl)) <| .result (.at 0 rfl)) [.parameter 0]
      (.at [2, 0] rfl) <|
    .demand (.at 0 rfl) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 5 rfl)

/-- What it gives: the claim where the message is the claim. -/
theorem namedTyped_value (n claim message : Nat) :
    namedTyped.value (table := []) (carrier := model.carrier) () model.equal [n]
        (claim, (message, ()), ()) =
      if decide (claim = message) = true then some claim else none := rfl

theorem claimType (n : Nat) : Round.claimType named [n] = .bounded (n + 1) :=
  (Ty.tidy_eq [n] [] position []).symm

theorem wireType (n : Nat) : Round.wire named [n] = [.said (.bounded (n + 1))] :=
  wire_written (root := named) (entries := [(true, position)]) (by decide +kernel) [n]

/-- **What the round gives**, at positions: the claim where the message is the claim. The value that
the decision gives is below the bound, and `Fin.ofNat` is that value there. -/
theorem named_gives {At : Demonstrandum.OracleLabel → Type} (behind : Round.Behind model At)
    (n : Nat) (claim message : Fin (n + 1)) :
    givesAt behind (claimType n) (wireType n) (claimType n) claim (message, ()) =
      (if decide (claim.val = message.val) = true then some claim.val else none).map
        (Fin.ofNat (n + 1)) :=
  Judgement.gives_eq (part := vocabulary) (table := []) (functions := ()) (by decide +kernel)
    trivial (fun _ => ()) (judgement := namedTyped) (root := named) (by decide +kernel) behind
    (sizes := [n]) rfl (claimType n) (wireType n) (claimType n) claim (message, ()) (message, ())
    rfl (namedTyped_value n claim message) (Fin.ofNat (n + 1)) fun output gives => by
      obtain ⟨_, is⟩ := Option.ite_none_right_eq_some.mp gives
      obtain rfl : claim.val = output := Option.some.inj is
      exact congrArg Val.nat (Nat.mod_eq_of_lt claim.isLt).symm

/-- **No function gives each natural as a position that is written the same**, whatever the bound:
the premise of the theorem at every value of typed code has no instance at an output like this. -/
theorem no_tight (bound : Nat) : ¬ ∃ tight : Nat → Fin bound,
    ∀ output, Shape.nat.write (carrier := model.carrier) (.bounded bound) output =
      encode model.carrier (.bounded bound) (tight output) := by
  rintro ⟨tight, written⟩
  exact absurd (Val.nat.inj (written bound)).symm (Nat.ne_of_lt (tight bound).isLt)

/-! ## What is no wire of values -/

/-- A value that is said and one that is drawn are written with their types. Where a message is
committed or a row is drawn there are none. -/
example : wireWritten [.hear position, .given .bool] = some [(true, position), (false, .bool)] ∧
    wireWritten [.hear position, .hearHandle key% "entries" ⟨[], []⟩] = none ∧
    wireWritten [.loop (.parameter 0) [] [] (.mk [.given .bool] [])] = none := ⟨rfl, rfl, rfl⟩

/-! ## What is no round -/

/-- The same protocol with the claim computed once more after the check: another decision. -/
def again : ResolvedDescription :=
  linkedWith 0 [.shared (.compute (.tuple [position]) (.tuple [3]))] 5

/-- A protocol whose prover says its position in each round of a loop. -/
def repeated : ResolvedDescription :=
  .mk {
    vocabulary := vocabulary
    families := []
    interfaces := []
    slots := []
    packages := []
    protocols := []
    signature := { (namedWith [] 4).signature with
      transcript := .tuple [.sequence (.tuple [position]) (.parameter 0)] }
    body := .mk [
      .loop (.parameter 0) [] [] (.mk [.send 0 position 1] []),
      .shared (.compute Core.unit (.tuple []))] [4, 0, 0] } 0 [] [] [] [] []

/-- Its decision as typed code: it reads what is said in each round, and gives the claim. -/
def repeatedTyped : Judgement [] where
  parameters := [.nat, .tuple [.sequence (.tuple [.nat])]]
  result := .nat
  body :=
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .loop (.parameter 0) (.at 0 rfl) (.more .none (.at 1 rfl))
      (.compute (.part (.at 1 rfl) (.at 0 rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [] rfl)) <|
      .compute (.tuple (.at [1, 0] rfl)) <|
      .result (.at 0 rfl)) <|
    .compute (.part (.at 0 rfl) (.at 0 rfl)) <|
    .compute (.tuple (.at [] rfl)) <|
    .result (.at 6 rfl)

/-- **Typed code is the decision of one description**, and a round is asked apart: `repeated` has
its decision as typed code and is no round. -/
example : namedTyped.decidesRound vocabulary named = true ∧
    namedTyped.decides vocabulary again = false ∧ Round.isRound again = true ∧
    repeatedTyped.decides vocabulary repeated = true ∧
    repeatedTyped.decidesRound vocabulary repeated = false := by decide +kernel

/-! ## What fills no slot -/

/-- The told check as typed code. -/
def sameTyped : Unsized.Function [] :=
  ⟨[.nat, .nat], .bool, .compute (.equal .nat (.at 1 rfl) (.at 0 rfl)) <| .result (.at 0 rfl)⟩

/-- It fills the one slot of the protocol, and that slot of no instance at a leading natural. -/
example : sameTyped.fills vocabulary named 0 = true ∧ sameTyped.fills vocabulary named 1 = false ∧
    sameTyped.fills vocabulary (linkedWith 1 [] 4) 0 = false := by decide +kernel

/-! ## What is not computed -/

/-- The tuple of one position, as a typed expression. -/
def alone : Expr [] [.nat] (.tuple [.nat]) := .tuple (.at [0] rfl)

/-- It is what `again` computes after the check, from the value at the position 3: not from the one
at another position, nor from one of another type, nor is it the sequence of that value. -/
example : alone.computes vocabulary 1 0 [3] [position] (.tuple [position]) (.tuple [3]) = true ∧
    alone.computes vocabulary 1 0 [2] [position] (.tuple [position]) (.tuple [3]) = false ∧
    alone.computes vocabulary 1 0 [3] [.nat] (.tuple [position]) (.tuple [3]) = false ∧
    alone.computes vocabulary 1 0 [3] [position] (.tuple [position]) (.sequence [3]) = false := by
  decide +kernel

/-! ## What a step gives where a description runs -/

/-- The told check of `named` where it runs, at the values in scope. -/
abbrev toldCheck (n : Nat) (held : List (Val model.carrier)) : Process model (Val model.carrier) :=
  callMeaning (benchOf model named [n]).environment [n] [] held 0 [.parameter 0] [3, 0]

/-- **The told check gives whether the two positions are the same**, wherever they are read. Of the
claim the code reads what its type says, and of the message a natural that it is written of. -/
theorem toldCheck_eq (n : Nat) (claim message : Fin (n + 1)) {held : List (Val model.carrier)}
    (values : valuesAt held [3, 0] = some [.nat claim, .nat message]) :
    toldCheck n held = pure (.bool (decide (claim.val = message.val))) :=
  Function.called_eq (part := vocabulary) (table := []) (functions := ()) (missing := fun _ => ())
    (by decide +kernel) trivial (function := sameTyped) (root := named) (slot := 0)
    (by decide +kernel) (sizes := [n]) (sizes_tidy rfl) rfl (claim, message, ()) values
    (known := (claim.val, message.val, ())) (.typed (.loose rfl .nil))

/-- **It passes just where they are the same**, whatever answers queries. -/
theorem toldCheck_iff (known : Known model) (n : Nat) (claim message : Fin (n + 1))
    {held : List (Val model.carrier)}
    (values : valuesAt held [3, 0] = some [.nat claim, .nat message]) :
    judgedBy model known (toldCheck n held >>= checked) = pure () ↔
      decide (claim.val = message.val) = true :=
  Function.passes_iff (part := vocabulary) (table := []) (functions := ()) (missing := fun _ => ())
    (by decide +kernel) trivial (function := sameTyped) (root := named) (slot := 0)
    (by decide +kernel) known (sizes := [n]) (sizes_tidy rfl) rfl (claim, message, ()) values
    (known := (claim.val, message.val, ())) (.typed (.loose rfl .nil)) rfl

/-- So it passes at the claim, and at another position it does not. -/
example (known : Known model) (between : List (Val model.carrier)) (two : between.length = 2) :
    judgedBy model known (toldCheck 1 (.nat 1 :: between ++ [.nat 1]) >>= checked) = pure () ∧
      judgedBy model known (toldCheck 1 (.nat 0 :: between ++ [.nat 1]) >>= checked) ≠ pure () := by
  obtain ⟨_, _, rfl⟩ := List.length_eq_two.mp two
  exact ⟨(toldCheck_iff known 1 1 1 rfl).mpr rfl,
    fun passes => (nomatch (toldCheck_iff known 1 1 0 rfl).mp passes)⟩

/-- **What `again` computes after its check** is the tuple of the claim: by its typed expression,
and as a computation that moves a value. -/
example (n : Nat) (claim : Fin (n + 1)) {held : List (Val model.carrier)}
    (values : valuesAt held [3] = some [.nat claim]) :
    actionMeaning (benchOf model again [n]) [] held (.compute (.tuple [position]) (.tuple [3])) =
      pure (.tuple [.nat claim]) :=
  Expr.computed_eq (part := vocabulary) (table := []) (functions := ()) (missing := fun _ => ())
    (by decide +kernel) trivial (expression := alone) (naturals := [n]) (indices := [])
    (show alone.computes vocabulary 1 0 [3] [position] _ _ = true by decide +kernel) rfl rfl
    (claim, ()) values (known := (claim.val, ())) (.loose rfl .nil)

example (n : Nat) (claim : Fin (n + 1)) {held : List (Val model.carrier)}
    (values : valuesAt held [3] = some [.nat claim]) :
    actionMeaning (benchOf model again [n]) [] held (.compute (.tuple [position]) (.tuple [3])) =
      pure (.tuple [.nat claim]) :=
  computed_tuple values

/-- A size that is not in scope has no value, where an author would write zero: so a law of a call
asks that its sizes have theirs. -/
example : (sized [2] [] (.parameter 1)).toOption = none ∧
    Size.tidy [2] [] (.parameter 1) = 0 := ⟨rfl, rfl⟩

end DemonstrandumTests.Source.Unsized
