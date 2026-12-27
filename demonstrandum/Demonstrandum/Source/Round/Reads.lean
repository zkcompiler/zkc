module

public import Demonstrandum.Source.Round.Runs

/-!
# What everyone holds reads at its types

The third fact of `Round.Code`: at a claim of its type the round of a description gives an output
claim of its type. It is one induction on the pairing of the two views (`Round.Paired`), which
carries that what everyone holds reads at the types that the check gave it. Where a description
starts, the types of what any group holds are there too (`Round.aligned_types`): that of the claim,
and that of the witness of each of its roles.

The check of a description types its steps in the joint environment, and the round is the view of
no role, which holds some of those values. `Round.Aligned` at the group that holds every value
(`Round.wholeLevels`) says which: the types of what everyone holds are the types of the joint
environment at the positions that the view of no role has.

- A value said, a committed message and a challenge are of the type of the step.
- A computation of everyone passed the check in the joint environment. It passes the same check in
  the positions of the view of no role (`Round.action_checked`), so its value reads at the type of
  its statement (`checkStatement_safe`). It performs nothing, so it is that value whatever answers
  the queries of the decision.
- A row of challenges is of the type that the check gave the sequence of its loop. That this is
  the type of the row is taken from a premise (`Round.RowTyped`), which a round with no row does
  not owe.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- **What the type of a row of challenges owes**, at a scale: the type that the check gives the
sequence of the loop, which everyone holds, is at the scale the type of the row. -/
def RowTyped (d : Description) (scale : Scale) (count : Size) (body : List Local) : Prop :=
  ∀ (step : Step) (context : List Bound) (node : LayoutNode) (everyone later : GroupLevels)
    (type : Ty) (carried : List Bound),
  Joint.checkStep d .everyone 0 step context = .ok node →
  node.view ([] : List Nat).contains everyone = .ok ([.loop count [] [] (.mk body [])], later) →
  node.binds = ⟨.everyone, type⟩ :: carried →
  scale.type [] type = rowType (scale.size count) (rowTypes scale count body)

end

public section

variable {v : Vocabulary} {I : Interpretation v}

/-! ## The induction -/

/-- **What everyone holds after the steps of a round reads at its types**, over paired steps, from
values that read at the types of the joint environment which the view of no role holds. -/
theorem reads_paired {d : Description} {has : Nat → Bool} {bench : Bench I} {scale : Scale}
    (scaled : scale = ⟨bench.naturals, bench.environment.families⟩)
    {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals)
    (quiet : ∀ (slot : Nat) (declared : Signature), d.slots[slot]? = some declared →
      declared.interface = ⟨[], []⟩ → ∀ filler, bench.environment.slots[slot]? = some filler →
      ∀ sizes values, ∃ outcome, filler sizes values = orEnd outcome)
    (known : Known I) {context last : List Bound} {names everyone after later : GroupLevels}
    {mine theirs : List Local}
    (paired : Paired d has context names everyone mine theirs last after later) :
    (∀ count body, .loop count [] [] (.mk body []) ∈ theirs →
      isRow (.loop count [] [] (.mk body [])) = true → RowTyped d scale count body) →
    ∀ (types : List Ty) (shown : List (Val I.carrier))
      (before : Handles OracleLabel (Name OracleLabel))
      (values : Values I (Name OracleLabel) (wireOf scale theirs)) (final : List (Val I.carrier)),
    Aligned (wholeLevels (context.map (·.type)).length) (context.map (·.type)) everyone types →
    ReadsAll I (groundAll bench.naturals bench.environment.families [] types) shown →
    settles known bench theirs shown (fields byName _ before values) = pure final →
    ∃ finalTypes,
      Aligned (wholeLevels (last.map (·.type)).length) (last.map (·.type)) later finalTypes ∧
      ReadsAll I (groundAll bench.naturals bench.environment.families [] finalTypes) final := by
  subst scaled
  induction paired with
  | done =>
    intro _ types shown before values final aligned reads given
    exact ⟨types, aligned, pure_inj given ▸ reads⟩
  | hidden binds unheld unseen _ ih =>
    intro rows types shown before values final aligned reads given
    refine ih rows types shown before values final ?_ reads given
    rw [List.map_append]
    exact aligned.wholeSkip _ (·.type) binds unseen
  | @said context last names everyone after later mine theirs type grounded _ ih =>
    intro rows types shown before values final aligned reads given
    exact ih (fun count body member => rows count body (List.mem_cons_of_mem _ member))
      (type :: types) (encode I.carrier _ values.1 :: shown) before values.2 final
      (aligned.wholePush type) ((readsAll_cons I).mpr ⟨reads_encode I _ values.1, reads⟩) given
  | @committed context last names everyone after later mine theirs kind statics _ ih =>
    intro rows types shown before values final aligned reads given
    exact ih (fun count body member => rows count body (List.mem_cons_of_mem _ member))
      (.handle kind statics.naturals statics.families :: types) (_ :: shown) _ values.2 final
      (aligned.wholePush _) ((readsAll_cons I).mpr ⟨(reads_handle I).mpr ⟨values.1, rfl⟩, reads⟩)
      given
  | @drawn context last names everyone after later mine theirs type grounded _ ih =>
    intro rows types shown before values final aligned reads given
    exact ih (fun count body member => rows count body (List.mem_cons_of_mem _ member))
      (type :: types) (encode I.carrier _ values.1 :: shown) before values.2 final
      (aligned.wholePush type) ((readsAll_cons I).mpr ⟨reads_encode I _ values.1, reads⟩) given
  | @computed context last names everyone after later mine theirs task own shownAs type typed
      viewed shownView _ ih =>
    intro rows types shown before values final aligned reads given
    have unfolded : (judgedBy I known (actionMeaning bench [] shown shownAs) >>= fun value =>
        settles known bench theirs (value :: shown) (fields byName _ before values)) =
          pure final := given
    obtain ⟨value, judged, later⟩ := pure_of_bind unfolded
    obtain ⟨same, checked⟩ :=
      action_checked typed (fun _ _ found => aligned.wholePosition found) shownView
    have typeEq : type = (statementOf shownAs).type := by
      injection same with head _
      injection head
    have safe := checkStatement_safe (I := I) d.place bindings bench.environment bench.naturals
      fits (statementOf shownAs) ⟨[], []⟩ [] types shown checked reads
    rw [evalStatement_statementOf] at safe
    obtain ⟨outcome, quietly⟩ :
        ∃ outcome, actionMeaning bench [] shown shownAs = orEnd outcome := by
      cases shownAs with
      | compute type value => exact ⟨_, rfl⟩
      | call type slot sizes arguments =>
        obtain ⟨declared, found, silent⟩ :=
          shared_reads (has := has) task typed shownView
        exact quiet_call (quiet slot declared found silent) _ _ _ _ _
    rw [quietly] at safe judged
    cases outcome with
    | error which =>
      rw [show (orEnd (.error which) : Process I (Val I.carrier)) = exit which from rfl,
        judgedBy_exit] at judged
      exact nomatch congrArg OptionT.run judged
    | ok found =>
      rw [show (orEnd (.ok found) : Process I (Val I.carrier)) = pure found from rfl,
        judgedBy_pure] at judged
      have valued : found = value := pure_inj judged
      subst valued
      exact ih (fun count body member => rows count body (List.mem_cons_of_mem _ member))
        (type :: types) (found :: shown) before values final (aligned.wholePush type)
        ((readsAll_cons I).mpr ⟨typeEq ▸ safe, reads⟩) later
  | @told context last names everyone after later mine theirs check sizes joint own shownAs
      viewed shownView _ ih =>
    intro rows types shown before values final aligned reads given
    have unfolded : (judgedBy I known (callMeaning bench.environment bench.naturals [] shown check
        sizes shownAs >>= checked) >>= fun _ =>
          settles known bench theirs shown (fields byName _ before values)) = pure final := given
    obtain ⟨_, _, later⟩ := pure_of_bind unfolded
    exact ih (fun count body member => rows count body (List.mem_cons_of_mem _ member))
      types shown before values final aligned reads later
  | @row context last names everyone after later mine theirs step node loop count body middle
      between typed viewed shownAs isRow type carried binds unseen stands _ ih =>
    intro rows types shown before values final aligned reads given
    have typeEq := rows count body List.mem_cons_self isRow step context node everyone between
      type carried typed shownAs binds
    refine ih (fun count body member => rows count body (List.mem_cons_of_mem _ member))
      (type :: types) (encode I.carrier (rowType _ _) values.1 :: shown) before values.2 final
      ?_ ((readsAll_cons I).mpr ⟨?_, reads⟩) given
    · rw [binds, stands, List.cons_append, List.map_cons, List.map_append]
      exact (aligned.wholeSkip _ (·.type) carried unseen).wholePush type
    · show Demonstrandum.Reads I
        ((⟨bench.naturals, bench.environment.families⟩ : Scale).type [] type) _
      rw [typeEq]
      exact reads_encode I (rowType _ _) values.1
  | @spoken context last names everyone after later mine theirs type allowed joint position
      checked viewed _ ih =>
    intro rows types shown before values final aligned reads given
    exact ih (fun count body member => rows count body (List.mem_cons_of_mem _ member))
      (type :: types) (encode I.carrier _ values.1 :: shown) before values.2 final
      (aligned.wholePush type) ((readsAll_cons I).mpr ⟨reads_encode I _ values.1, reads⟩) given
  | @given context last names everyone after later mine theirs type grounded _ ih =>
    intro rows types shown before values final aligned reads given
    exact ih (fun count body member => rows count body (List.mem_cons_of_mem _ member))
      (type :: types) (encode I.carrier _ values.1 :: shown) before values.2 final
      (aligned.wholePush type) ((readsAll_cons I).mpr ⟨reads_encode I _ values.1, reads⟩) given
  | @kept context last names everyone after later mine theirs role effects task own type typed
      viewed _ ih =>
    intro rows types shown before values final aligned reads given
    refine ih rows types shown before values final ?_ reads given
    rw [List.map_cons, List.length_cons, ← wholeLevels_bind]
    exact aligned.keep type
  | @performed context last names everyone after later mine theirs role allowed type key statics
      joint own checked viewed _ ih =>
    intro rows types shown before values final aligned reads given
    refine ih rows types shown before values final ?_ reads given
    rw [List.map_cons, List.length_cons, ← wholeLevels_bind]
    exact aligned.keep type

/-! ## The two ends of a view -/

/-- **The types of what a group starts with**: that of the claim, under that of the witness of each
of its roles. -/
theorem aligned_types (signature : DescriptionSignature) (has : Nat → Bool) :
    Aligned (wholeLevels ((startOf signature).map (·.type)).length)
      ((startOf signature).map (·.type))
      (GroupLevels.bindAll ⟨[], 0⟩ has (startOf signature))
      (signature.claim ::
        ((signature.roles.zipIdx.filter (has ·.2)).map (·.1)).map (·.witness)).reverse := by
  have first : Aligned (wholeLevels ([] : List Ty).length) [] ⟨[], 0⟩ ([] : List Ty) :=
    Aligned.nil
  have start := (first.wholePush signature.claim).wholeEach has (·.type)
    (signature.roles.zipIdx.map fun (entry, role) =>
      (⟨.roles [role], entry.witness⟩ : Bound)).reverse
  rw [bindAll_startOf]
  have types : (startOf signature).map (·.type) =
      (signature.roles.zipIdx.map fun (entry, role) =>
        (⟨.roles [role], entry.witness⟩ : Bound)).reverse.map (·.type) ++ [signature.claim] := by
    simp only [startOf, List.map_append, List.map_cons, List.map_nil]
  have held : (signature.claim ::
      ((signature.roles.zipIdx.filter (has ·.2)).map (·.1)).map (·.witness)).reverse =
      ((signature.roles.zipIdx.map fun (entry, role) =>
        (⟨.roles [role], entry.witness⟩ : Bound)).reverse.filter
          (·.holders.heldBy has)).map (·.type) ++ [signature.claim] := by
    rw [List.reverse_cons, List.filter_reverse, List.map_reverse, List.filter_map, List.map_map,
      List.map_map]
    refine congrArg (fun entries => List.reverse (List.map _ entries) ++ _)
      (List.filter_congr fun entry _ => ?_)
    simp [Holders.heldBy]
  rw [types, held]
  exact start

/-- **Where a description starts, everyone holds the claim**, of the type of the claim in the
joint environment. -/
theorem aligned_claim (signature : DescriptionSignature) :
    Aligned (wholeLevels ((startOf signature).map (·.type)).length)
      ((startOf signature).map (·.type))
      (GroupLevels.bindAll ⟨[], 0⟩ ([] : List Nat).contains (startOf signature))
      [signature.claim] := by
  have start := aligned_types signature ([] : List Nat).contains
  rwa [List.filter_eq_nil_iff.mpr fun entry _ => by simp] at start

/-- **The output claim that the decision of a round settles on is of its type**, where the steps
of the two views are paired from the start of the description, at a claim of its type. -/
theorem reads_view {d : Description} {has : Nat → Bool} {bench : Bench I} {scale : Scale}
    (scaled : scale = ⟨bench.naturals, bench.environment.families⟩)
    {bindings : List (List OperationKey)}
    (fits : Fits I d.place bindings bench.environment bench.naturals)
    (quiet : ∀ (slot : Nat) (declared : Signature), d.slots[slot]? = some declared →
      declared.interface = ⟨[], []⟩ → ∀ filler, bench.environment.slots[slot]? = some filler →
      ∀ sizes values, ∃ outcome, filler sizes values = orEnd outcome)
    (known : Known I) {mine theirs : List Local} {last : List Bound}
    {names after later : GroupLevels} {joint shown : Nat}
    (paired : Paired d has (startOf d.signature) names
      (GroupLevels.bindAll ⟨[], 0⟩ ([] : List Nat).contains (startOf d.signature))
      mine theirs last after later)
    (positionTheirs : later.position joint = .ok shown)
    (output : Joint.matchesAt last .everyone joint d.signature.output = true)
    (rows : ∀ count body, .loop count [] [] (.mk body []) ∈ theirs →
      isRow (.loop count [] [] (.mk body [])) = true → RowTyped d scale count body)
    (claim : El I.carrier (scale.type [] d.signature.claim))
    (values : Values I (Name OracleLabel) (wireOf scale theirs)) (result : Val I.carrier)
    (given : (settles known bench theirs [encode I.carrier _ claim] (fields byName _ [] values) >>=
      fun held => (OptionT.mk (some held[shown]?) : OptionT Option (Val I.carrier))) =
        pure result) :
    ∃ typed, result = encode I.carrier (scale.type [] d.signature.output) typed := by
  obtain ⟨final, settled, found⟩ := pure_of_bind given
  have found : final[shown]? = some result := Option.some.inj (congrArg OptionT.run found)
  have start : ReadsAll I (groundAll bench.naturals bench.environment.families []
      [d.signature.claim]) [encode I.carrier _ claim] := by
    subst scaled
    exact (readsAll_cons I).mpr ⟨reads_encode I _ claim, rfl⟩
  obtain ⟨finalTypes, aligned, reads⟩ := reads_paired scaled fits quiet known paired rows
    [d.signature.claim] _ [] values final (aligned_claim d.signature) start settled
  have typed : (last.map (·.type))[joint]? = some d.signature.output := by
    unfold Joint.matchesAt at output
    split at output
    · rename_i entry here
      simp only [Bool.and_eq_true, beq_iff_eq] at output
      rw [List.getElem?_map, here, Option.map_some, output.2]
    · cases output
  rw [aligned.wholePosition positionTheirs] at typed
  obtain ⟨value, there, read⟩ := ReadsAll.at I reads shown
    (d.signature.output.eval bench.naturals bench.environment.families [])
    (by rw [List.getElem?_map, typed]; rfl)
  rw [found] at there
  cases there
  subst scaled
  unfold Demonstrandum.Reads at read
  obtain ⟨typedValue, decoded⟩ := Option.isSome_iff_exists.mp read
  exact ⟨typedValue, (encode_of_decode I.carrier _ _ _ decoded).symm⟩

end

end Demonstrandum.Source.Round
