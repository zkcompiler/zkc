module

public import Demonstrandum.Source.Program.Means
public import Demonstrandum.Source.Program.Scoped

/-!
# The code of a call

A call of a child in the live code of a group: the statement that calls the slot of the call
site at the naturals of the call and then the addresses of the players, and the statements
that take the transcript, the output and the results of the group's roles off the tuple that
the call gives. It means the call of the group, where the slot holds what fills the place of
the child for the players and the naturals of the call are read alike with and without the
addresses.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-- **The code of a call calls as the group does**, where the slot of the call holds what fills
the place of the child for the players, and the naturals of the call are read alike with and
without the addresses. -/
theorem call_tied {environment : Environment I} (place : LocalPlace I) {scope : CodeScope}
    {values held wired : List (Val I.carrier)} (tied : Tied scope values held wired)
    (indices : List Nat) (slot protocol : Nat) (naturals : List Size) (players : List Nat)
    (arguments places : List Nat)
    (filled : environment.slots[slot]? = place.child protocol players)
    (sizes : naturals.mapM (sized (place.naturals ++ place.addresses) indices) =
      naturals.mapM (sized place.naturals indices))
    (mapped : arguments.mapM scope.position = .ok places) :
    callMeaning environment (place.naturals ++ place.addresses) indices values slot
        (naturals ++ players.map (.parameter <| place.naturals.length + ·)) places =
      place.call indices held protocol naturals players arguments := by
  obtain ⟨found, heldAt, valuesAt⟩ := tied.found _ _ mapped
  unfold LocalPlace.call callMeaning
  rw [List.mapM_append, sized_addresses, sizes, filled, valuesAt]
  cases chosen : players.mapM (place.addresses[·]?) with
  | none =>
    cases sizedHere : naturals.mapM (sized place.naturals indices) with
    | error which =>
      obtain rfl := sized_fault _ _ _ _ sizedHere
      cases place.child protocol players <;> rfl
    | ok _ => cases place.child protocol players <;> rfl
  | some chosen =>
    simp only [List.mapM_append, sized_literals, heldAt]
    cases place.child protocol players <;>
      cases naturals.mapM (sized place.naturals indices) <;> rfl

/-- **The code of a call means the call of the group.** The hypotheses: the slot of this call
holds what fills the place of the child for the players; the naturals of the call are read
alike with and without the addresses; the code's parameter of the addresses is the count of the
description's naturals. -/
theorem invoke_means {environment : Environment I} (place : LocalPlace I) (base : Nat)
    (indices : List Nat) {protocol claim : Nat} {naturals : List Size}
    {players witnesses : List Nat} {played : List Bool} {output transcript : Ty}
    {results : List Ty} {scope after : CodeScope} {code : List Statement}
    {values held wired : List (Val I.carrier)}
    (built : Local.program place.naturals.length base
      (.invoke protocol naturals players claim witnesses played output transcript results) scope =
      .ok (code, after))
    (tied : Tied scope values held wired)
    (filled : environment.slots[base + scope.sites.size]? = place.child protocol players)
    (sizes : naturals.mapM (sized (place.naturals ++ place.addresses) indices) =
      naturals.mapM (sized place.naturals indices)) :
    Means environment (place.naturals ++ place.addresses) indices code
      (Local.run place
        (.invoke protocol naturals players claim witnesses played output transcript results)
        indices held) after values wired := by
  simp only [Local.program, bind, Except.bind, pure, Except.pure] at built
  cases claimed : scope.position claim with
  | error _ => simp only [claimed] at built; cases built
  | ok claimedAt =>
  cases given : witnesses.mapM scope.position with
  | error _ => simp only [claimed, given] at built; cases built
  | ok givenAt =>
  simp only [claimed, given] at built
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj built)
  intro rest result next agree
  have mapped : (claim :: witnesses).mapM scope.position = .ok (claimedAt :: givenAt) := by
    rw [List.mapM_cons, claimed, given]; rfl
  have depth := tied.depth
  rw [List.cons_append, evalStatements_cons, evalStatement_call,
    call_tied place tied indices _ protocol naturals players _ _ filled sizes mapped]
  change _ = (place.call indices held protocol naturals players (claim :: witnesses) >>= _) >>= next
  rw [bind_assoc]
  refine congrArg _ (funext fun called => ?_)
  -- The transcript, the output and the results of the group, off the tuple that the call gave.
  have three : ∀ later : List Statement,
      Statement.compute transcript (.project 0 0) :: .compute output (.project 1 1) ::
        .compute (.tuple results) (.project 2 2) :: later =
      (CodeScope.unpack scope.depth 0 [transcript, output, .tuple results] scope.extra).1 ++
        later := by
    intro later
    have zero : scope.depth + 1 - 1 - scope.depth = 0 := by omega
    have one : scope.depth + 1 + 1 - 1 - scope.depth = 1 := by omega
    have two : scope.depth + 1 + 1 + 1 - 1 - scope.depth = 2 := by omega
    simp only [CodeScope.unpack, CodeScope.at, CodeScope.bind,
      CodeScope.extra, zero, one, two, List.cons_append, List.nil_append]
  rw [List.cons_append, List.cons_append, List.cons_append, three,
    unpack_means environment _ indices scope.depth called _ 0 scope.extra (called :: values) held
      wired (tied.extra called) (by rw [← depth]; exact atLevel_top called values) _ result
      (fun parts => match parts with
        | [given, claimed, own] =>
          orEnd (partsFrom 0 results.length own) >>= fun kept =>
            next (kept.reverse ++ claimed :: given :: held, [given])
        | _ => exit .fault)]
  · rw [partsFrom_zero]
    cases partsOf 3 called with
    | error which => exact (exit_bind which _).trans (exit_bind which next).symm
    | ok parts =>
      rcases parts with _ | ⟨given, _ | ⟨claimed, _ | ⟨own, _ | ⟨other, more⟩⟩⟩⟩
      · exact (exit_bind .fault next).symm
      · exact (exit_bind .fault next).symm
      · exact (exit_bind .fault next).symm
      · change (orEnd (partsFrom 0 results.length own) >>= fun kept =>
            next (kept.reverse ++ claimed :: given :: held, [given])) =
          orEnd (partsOf results.length own >>= fun kept =>
            pure (kept.reverse ++ claimed :: given :: held, [given])) >>= next
        rw [partsFrom_zero]
        cases partsOf results.length own with
        | error which => exact (exit_bind which _).trans (exit_bind which next).symm
        | ok kept => rfl
      · exact (exit_bind .fault next).symm
  · intro parts tiedParts
    have counted := tiedParts.depth
    simp only [CodeScope.unpack, CodeScope.bind, CodeScope.extra,
      List.length_append, List.length_reverse, List.length_cons] at counted
    have three : parts.length = 3 := by omega
    obtain ⟨given, claimed, own, rfl⟩ := List.length_eq_three.mp three
    have atGiven : Tied
        (({ scope.extra with sites := scope.sites.push ⟨protocol, naturals, players⟩ }.extra.onWire
          (scope.depth + 1)).bindAt (scope.depth + 1)).bind.extra
        (own :: claimed :: given :: called :: values) (claimed :: given :: held)
        (wired ++ [given]) := by
      have top : atLevel (given :: called :: values) (scope.depth + 1) = some given := by
        have := atLevel_top given (called :: values)
        rwa [List.length_cons, depth] at this
      exact (((((tied.extra called).sites _).extra given).onWire top).bindAt top).bind claimed
        |>.extra own
    have atOwn : atLevel (own :: claimed :: given :: called :: values) (scope.depth + 1 + 2) =
        some own := by
      have := atLevel_top own (claimed :: given :: called :: values)
      rwa [List.length_cons, List.length_cons, List.length_cons, depth] at this
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    exact unpack_means environment _ indices (scope.depth + 1 + 2) own results 0 _ _ _ _ atGiven
      atOwn rest result _ fun kept tiedKept =>
        agree _ (kept.reverse ++ claimed :: given :: held, [given]) tiedKept

end

end Demonstrandum.Source
