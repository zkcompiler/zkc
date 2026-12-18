module

public import QuodSchemes.OpenedEntry.Generated
public import QuodSchemes.OpenedEntry.Relation
public import Demonstrandum.Theory.Provider.Route
import VCVio.EvalDist.ProbabilityBounds

/-!
# An entry opened: the evidence at the ideal game

At the ideal game of the interaction at names, a payload stands behind the handle that the
opening hears, and the decision reads it. The hearing there is closed (`ideal_hearing`): a
payload of the kind's label, and then one block of three coins, two positions and the natural
below the size (`idealHearing_blocks`). Where the interpretation applies the check's functions
as their laws, the decision accepts exactly where the payload's answer at the sum of the two
positions passes the check (`ideal_accepts_iff`), so a false claim only where that answer is
the natural drawn (`ideal_accepts`).

So the record of soundness at the ideal interaction (`idealSound`) holds where the claim is
valid or the path is a payload, two positions and a natural that is the answer at their sum: at
each coin of the block the rest of the block is drawn, and the natural, drawn last and uniform
below the size, is the answer at the position with at most one in the size, whatever the
position is and however it is distributed. The route from the ideal game (`evidence`) follows by
`Demonstrandum.RoundByRound.idealRoute` with one block.
-/

namespace QuodSchemes.OpenedEntry.Evidence

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodLibrary.Provider
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Generated
open QuodSchemes.OpenedEntry.Relation

/- The hearer in hand is read through its equations; the elaborator does not compute it. -/
attribute [local irreducible] Generated.hearer

@[expose] public section

variable {I : Interpretation vocabulary}

/-! ## The ideal hearing -/

/-- The interaction at names of the scheme's programs read at chunks, at tagged claims. -/
noncomputable abbrev idealNames (I : Interpretation vocabulary) (profile : Nat) :
    NamedInteraction (List UInt8) OracleLabel (CoinTypeOf vocabulary) (CoinOf I) (QueryPosition I)
      (AnswerOf I) (List UInt8 × El I.carrier .bool) (Val I.carrier) (Val I.carrier) :=
  (namesOf I profile hearer decision [] .bool).comap
    (Prod.snd : List UInt8 × El I.carrier .bool → El I.carrier .bool)

/-- The view of the opening at two positions and a natural drawn: the first handle, the two
positions and the natural. -/
def openedView (first second : Fin length) (drawn : Fin size) : Val I.carrier :=
  .tuple [encode I.carrier handleType ⟨0⟩, .nat first.val, .nat second.val, .nat drawn.val]

/-- The hearing of the opening at the ideal game after a handle of the kind's label and two
positions: the natural below the size. -/
def targetHearing {Handle : OracleLabel → Type} (held : Handle entriesLabel)
    (first second : Fin length) :
    Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Handles OracleLabel Handle) :=
  .coin targetCoin fun drawn => .done (openedView first second drawn, [⟨entriesLabel, held⟩])

/-- The hearing of the opening at the ideal game after a handle of the kind's label and the first
position: the second position and the natural below the size. -/
def secondHearing {Handle : OracleLabel → Type} (held : Handle entriesLabel) (first : Fin length) :
    Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Handles OracleLabel Handle) :=
  .coin positionCoin fun second => targetHearing held first second

/-- The hearing of the opening at the ideal game after a handle of the kind's label: one block of
the two positions and the natural below the size. -/
def positionHearing {Handle : OracleLabel → Type} (held : Handle entriesLabel) :
    Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Handles OracleLabel Handle) :=
  .coin positionCoin fun first => secondHearing held first

/-- The hearing of the opening at the ideal game, at a representation of handles: a handle of
the kind's label, and then the two positions and the natural below the size. -/
def idealHearing {Handle : OracleLabel → Type} :
    Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Handles OracleLabel Handle) :=
  .hear fun message =>
    match message with
    | .plain _ => .reject
    | .oracle label held =>
      if same : label = entriesLabel then positionHearing (same ▸ held) else .reject

/-- **The hearing of the opening, positioned**, is the closed form: a plain chunk reads as no
handle, and a commitment reads as one only at the kind's label. -/
theorem ideal_hearing {Handle : OracleLabel → Type} (profile : Nat) :
    (openingHearing (heardChunk I profile)).positioned ([] : Handles OracleLabel Handle) =
      idealHearing := by
  simp only [openingHearing, Hearing.positioned, idealHearing]
  congr 1
  funext message
  cases message with
  | plain chunk =>
    have absent : heardChunk I profile handleType (Heard.named 0 (.plain chunk :
        Heard (List UInt8) OracleLabel Handle)) = none :=
      heardChunk_handle I profile entriesLabel _ (by simp [Heard.named, Heard.kind])
    simp only [List.length_nil, absent]
    rfl
  | oracle label held =>
    by_cases same : label = entriesLabel
    · subst same
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_self _)]
      rfl
    · have absent : heardChunk I profile handleType (Heard.named 0 (.oracle label held :
          Heard (List UInt8) OracleLabel Handle)) = none :=
        heardChunk_handle I profile entriesLabel _ (by simpa [Heard.named, Heard.kind] using same)
      simp only [List.length_nil, absent, same, dite_false]
      rfl

/-- The ideal hearing has one block. -/
theorem idealHearing_blocks {Handle : OracleLabel → Type} :
    (idealHearing (I := I) (Handle := Handle)).blocksAtMost 1 := by
  intro message
  cases message with
  | plain _ => trivial
  | oracle label held =>
    by_cases same : label = entriesLabel
    · subst same
      exact fun _ _ _ => trivial
    · simp only [same, dite_false]
      trivial

/-! ## Paths of the ideal hearing -/

section Paths

variable {Handle : OracleLabel → Type}

/-- The path of a handle, two positions and a natural. -/
abbrev fullPath (held : Handle entriesLabel) (first second : Fin length) (drawn : Fin size) :
    Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I) :=
  [.heard (.oracle entriesLabel held), .coin positionCoin first, .coin positionCoin second,
    .coin targetCoin drawn]

/-- A path along which the hearing after a handle stands at a coin: none, the first position, or
the two. -/
theorem positionHearing_atCoin {held : Handle entriesLabel}
    {path : Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)}
    {hearing : Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Handles OracleLabel Handle)}
    (found : (positionHearing held).advance path = some hearing) (coin : hearing.atCoin = true) :
    (path = [] ∧ hearing = positionHearing held) ∨
      (∃ first : Fin length, path = [.coin positionCoin first] ∧
        hearing = secondHearing held first) ∨
      ∃ first second : Fin length, path = [.coin positionCoin first, .coin positionCoin second] ∧
        hearing = targetHearing held first second := by
  rcases path with _ | ⟨_ | ⟨said, first⟩, rest⟩
  · cases found
    exact .inl ⟨rfl, rfl⟩
  · cases found
  · simp only [positionHearing, Hearing.advance] at found
    split at found
    · rename_i same
      subst same
      rcases rest with _ | ⟨_ | ⟨said, second⟩, rest⟩
      · cases found
        exact .inr (.inl ⟨first, rfl, rfl⟩)
      · cases found
      · simp only [secondHearing, Hearing.advance] at found
        split at found
        · rename_i same
          subst same
          rcases rest with _ | ⟨_ | ⟨said, drawn⟩, rest⟩
          · cases found
            exact .inr (.inr ⟨first, second, rfl, rfl⟩)
          · cases found
          · simp only [targetHearing, Hearing.advance] at found
            split at found
            · rename_i same
              subst same
              rcases rest with _ | ⟨_, _⟩
              · cases found
                cases coin
              · cases found
            · cases found
        · cases found
    · cases found

/-- A path that the hearing after a handle follows to an end: the two positions and the
natural. -/
theorem positionHearing_done {held : Handle entriesLabel}
    {path : Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)}
    {transcript : Val I.carrier × Handles OracleLabel Handle}
    (found : (positionHearing held).advance path = some (.done transcript)) :
    ∃ (first second : Fin length) (drawn : Fin size),
      path = [.coin positionCoin first, .coin positionCoin second, .coin targetCoin drawn] ∧
        transcript = (openedView first second drawn, [⟨entriesLabel, held⟩]) := by
  rcases path with _ | ⟨_ | ⟨said, first⟩, rest⟩
  · cases found
  · cases found
  · simp only [positionHearing, Hearing.advance] at found
    split at found
    · rename_i same
      subst same
      rcases rest with _ | ⟨_ | ⟨said, second⟩, rest⟩
      · cases found
      · cases found
      · simp only [secondHearing, Hearing.advance] at found
        split at found
        · rename_i same
          subst same
          rcases rest with _ | ⟨_ | ⟨said, drawn⟩, rest⟩
          · cases found
          · cases found
          · simp only [targetHearing, Hearing.advance] at found
            split at found
            · rename_i same
              subst same
              rcases rest with _ | ⟨_, _⟩
              · cases found
                exact ⟨first, second, drawn, rfl, rfl⟩
              · cases found
            · cases found
        · cases found
    · cases found

/-- A path along which the ideal hearing stands at a coin: a handle of the kind's label, and
then nothing, the first position, or the two. -/
theorem idealHearing_atCoin
    {path : Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)}
    {hearing : Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Handles OracleLabel Handle)}
    (found : (idealHearing (I := I)).advance path = some hearing) (coin : hearing.atCoin = true) :
    ∃ held, (path = [.heard (.oracle entriesLabel held)] ∧ hearing = positionHearing held) ∨
      (∃ first : Fin length,
        path = [.heard (.oracle entriesLabel held), .coin positionCoin first] ∧
        hearing = secondHearing held first) ∨
      ∃ first second : Fin length,
        path = [.heard (.oracle entriesLabel held), .coin positionCoin first,
          .coin positionCoin second] ∧
        hearing = targetHearing held first second := by
  rcases path with _ | ⟨_ | ⟨_, _⟩, rest⟩
  · cases found
    cases coin
  · rename_i message
    rcases message with _ | ⟨label, held⟩
    · simp only [idealHearing, Hearing.advance] at found
      rcases rest with _ | ⟨_, _⟩
      · cases found
        cases coin
      · cases found
    · by_cases same : label = entriesLabel
      · subst same
        simp only [idealHearing, Hearing.advance, dite_true] at found
        refine ⟨held, ?_⟩
        rcases positionHearing_atCoin found coin with
          ⟨rfl, rfl⟩ | ⟨first, rfl, rfl⟩ | ⟨first, second, rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inl ⟨first, rfl, rfl⟩)
        · exact .inr (.inr ⟨first, second, rfl, rfl⟩)
      · simp only [idealHearing, Hearing.advance, same, dite_false] at found
        rcases rest with _ | ⟨_, _⟩
        · cases found
          cases coin
        · cases found
  · cases found

/-- A path that the ideal hearing follows to an end: a handle of the kind's label, the two
positions and the natural. -/
theorem idealHearing_done
    {path : Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)}
    {transcript : Val I.carrier × Handles OracleLabel Handle}
    (found : (idealHearing (I := I)).advance path = some (.done transcript)) :
    ∃ (held : Handle entriesLabel) (first second : Fin length) (drawn : Fin size),
      path = fullPath held first second drawn ∧
        transcript = (openedView first second drawn, [⟨entriesLabel, held⟩]) := by
  rcases path with _ | ⟨_ | ⟨_, _⟩, rest⟩
  · cases found
  · rename_i message
    rcases message with _ | ⟨label, held⟩
    · simp only [idealHearing, Hearing.advance] at found
      rcases rest with _ | ⟨_, _⟩
      · cases found
      · cases found
    · by_cases same : label = entriesLabel
      · subst same
        simp only [idealHearing, Hearing.advance, dite_true] at found
        obtain ⟨first, second, drawn, rfl, rfl⟩ := positionHearing_done found
        exact ⟨held, first, second, drawn, rfl, rfl⟩
      · simp only [idealHearing, Hearing.advance, same, dite_false] at found
        rcases rest with _ | ⟨_, _⟩
        · cases found
        · cases found
  · cases found

end Paths

/-! ## The ideal interaction -/

section Ideal

variable {Payload : OracleLabel → Type}
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

/-- The hearing of the ideal interaction is the closed form, at every representation of
handles. -/
theorem idealNames_hearing (Salt : OracleLabel → Type) (profile : Nat)
    (tagged : List UInt8 × El I.carrier .bool) :
    ((idealNames I profile).ideal Salt read).hearing tagged = idealHearing := by
  show ((namesOf I profile hearer decision [] .bool).hearing tagged.2).positioned [] = _
  rw [hearing_same, ideal_hearing]

/-- The hearing of the ideal interaction at acceptance is the closed form. -/
theorem idealAcceptance_hearing (profile : Nat) (tagged : List UInt8 × El I.carrier .bool) :
    ((idealNames I profile).acceptance.ideal (fun _ => Unit) read).hearing tagged =
      idealHearing := by
  show ((namesOf I profile hearer decision [] .bool).hearing tagged.2).positioned [] = _
  rw [hearing_same, ideal_hearing]

/-- **The ideal decision accepts exactly where the answer passes the check**, where the
interpretation applies the check's functions as their laws: the payload's answer at the sum of
the two positions is the natural drawn, or the claim is true and the answer is zero. -/
theorem ideal_accepts_iff (laws : CheckLaw I) (profile : Nat)
    (tagged : List UInt8 × El I.carrier .bool) (held : Unit × Payload entriesLabel)
    (first second : Fin length) (drawn : Fin size) :
    ((idealNames I profile).acceptance.ideal (fun _ => Unit) read).accepts tagged
        (openedView first second drawn, [⟨entriesLabel, held⟩]) () ↔
      passes (answerNat (read entriesLabel held.2 (positionAt (first + second)))) drawn
        tagged.2 = true := by
  change (simulateQ (reads read) (decideWith
    (byPosition ([⟨entriesLabel, held⟩] : Handles OracleLabel (Salted (fun _ => Unit) Payload)))
    ((fun _ => ()) <$> decidingOf I (meaning I decision []
      [.bool tagged.2, openedView first second drawn]))).run).run = some () ↔ _
  rw [deciding_same, openedView,
    opening_deciding laws (show Bool from tagged.2) ⟨0⟩ first second drawn,
    decidingAt_queryNode (I := I) ⟨0⟩ (first + second)]
  simp [decideWith, OptionT.run_bind, Option.elimM, byPosition, reads]
  split
  · rename_i passed
    exact iff_of_true (by simp) passed
  · rename_i failed
    exact iff_of_false (by simp) failed

/-- What passes the check: the answer is the natural drawn, or the claim is true and the answer is
zero. -/
theorem passes_iff (answer : Nat) (drawn : Fin size) (claim : Bool) :
    passes answer drawn claim = true ↔ answer = drawn.val ∨ (claim = true ∧ answer = 0) := by
  simp [passes]

/-- The ideal decision accepts a false claim only at a guess. -/
theorem ideal_accepts (laws : CheckLaw I) (profile : Nat)
    (tagged : List UInt8 × El I.carrier .bool) (held : Unit × Payload entriesLabel)
    (first second : Fin length) (drawn : Fin size)
    (accepted : ((idealNames I profile).acceptance.ideal (fun _ => Unit) read).accepts tagged
      (openedView first second drawn, [⟨entriesLabel, held⟩]) ()) :
    tagged.2 = true ∨ answerNat (read entriesLabel held.2 (positionAt (first + second))) =
      drawn.val := by
  rcases (passes_iff _ _ _).mp
    ((ideal_accepts_iff read laws profile tagged held first second drawn).mp accepted) with
    guessed | ⟨claimed, _⟩
  · exact .inr guessed
  · exact .inl claimed

end Ideal

/-! ## The record at the ideal interaction -/

section Record

variable {Payload : OracleLabel → Type}
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

section Drawn

variable [∀ type, SampleableType (CoinOf I type)]

/-- The block of coins after a handle: the two positions and then the natural, each uniform. -/
theorem positionHearing_block {Handle : OracleLabel → Type} (held : Handle entriesLabel) :
    Hearing.block (positionHearing (I := I) held) =
      ($ᵗ (CoinOf I positionCoin)) >>= fun first => ($ᵗ (CoinOf I positionCoin)) >>= fun second =>
        (fun drawn => (([.coin positionCoin first, .coin positionCoin second,
            .coin targetCoin drawn] :
            Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)),
          (.done (openedView first second drawn, [⟨entriesLabel, held⟩]) :
            Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
              (Val I.carrier × Handles OracleLabel Handle)))) <$>
          ($ᵗ (CoinOf I targetCoin)) := by
  simp only [positionHearing, secondHearing, targetHearing, Hearing.block, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_def]

/-- The block of coins after a handle and the first position: the second position and then the
natural, each uniform. -/
theorem secondHearing_block {Handle : OracleLabel → Type} (held : Handle entriesLabel)
    (first : Fin length) :
    Hearing.block (secondHearing (I := I) held first) =
      ($ᵗ (CoinOf I positionCoin)) >>= fun second =>
        (fun drawn => (([.coin positionCoin second, .coin targetCoin drawn] :
            Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)),
          (.done (openedView first second drawn, [⟨entriesLabel, held⟩]) :
            Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
              (Val I.carrier × Handles OracleLabel Handle)))) <$>
          ($ᵗ (CoinOf I targetCoin)) := by
  simp only [secondHearing, targetHearing, Hearing.block, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_def]

/-- The block of coins after a handle and the two positions: the natural, uniform. -/
theorem targetHearing_block {Handle : OracleLabel → Type} (held : Handle entriesLabel)
    (first second : Fin length) :
    Hearing.block (targetHearing (I := I) held first second) =
      (fun drawn => (([.coin targetCoin drawn] :
            Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)),
          (.done (openedView first second drawn, [⟨entriesLabel, held⟩]) :
            Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
              (Val I.carrier × Handles OracleLabel Handle)))) <$>
        ($ᵗ (CoinOf I targetCoin)) := by
  simp only [targetHearing, Hearing.block, map_eq_bind_pure_comp]
  rfl

/-- A uniform natural below the size is a given natural with at most one in the size. -/
theorem guess_le (answer : Nat) :
    Pr{let drawn ← $ᵗ (CoinOf I targetCoin)}[answer = Fin.val (n := size) drawn] ≤
      1 / (size : ENNReal) := by
  by_cases below : answer < size
  · calc _ ≤ Pr{let drawn ← $ᵗ (CoinOf I targetCoin)}[drawn = (⟨answer, below⟩ : Fin size)] :=
          prEvent_mono _ _ _ fun drawn equal => Fin.ext equal.symm
      _ = 1 / (size : ENNReal) :=
        (SampleableType.prEvent_uniformSample_eq_singleton_natCard
          (α := CoinOf I targetCoin) _).trans (by
            show ((Nat.card (Fin size) : Nat) : ENNReal)⁻¹ = _
            rw [Nat.card_eq_fintype_card, Fintype.card_fin, one_div])
  · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun drawn equal =>
      below (equal ▸ drawn.isLt)) zero_le

end Drawn

/-- The predicate of the record: the claim is valid, or the path is a handle of the kind's
label, two positions and the natural that the payload answers at their sum. -/
def guessed (tagged : List UInt8 × El I.carrier .bool)
    (path : Path (Heard (List UInt8) OracleLabel (Salted (fun _ => Unit) Payload))
      (CoinTypeOf vocabulary) (CoinOf I)) (_ : Unit) : Prop :=
  QuodLibrary.Provider.taggedValid I relationR [] .bool witnessType tagged ∨
    ∃ (held : Unit × Payload entriesLabel) (first second : Fin length) (drawn : Fin size),
      path = fullPath held first second drawn ∧
        answerNat (read entriesLabel held.2 (positionAt (first + second))) = drawn.val

/-- The guess along a path of a handle, two positions and a natural is the payload's answer at
the sum of the positions. -/
theorem guessed_at {tagged : List UInt8 × El I.carrier .bool}
    {held : Unit × Payload entriesLabel} {first second : Fin length} {drawn : Fin size}
    (invalid : ¬ QuodLibrary.Provider.taggedValid I relationR [] .bool witnessType tagged)
    (holds : guessed read tagged (fullPath held first second drawn) ()) :
    answerNat (read entriesLabel held.2 (positionAt (first + second))) = drawn.val := by
  rcases holds with valid | ⟨held', first', second', drawn', same, answered⟩
  · exact absurd valid invalid
  · simp only [fullPath, List.cons.injEq, Path.Step.heard.injEq, Heard.oracle.injEq, heq_eq_eq,
      true_and, and_true] at same
    obtain ⟨rfl, onFirst, onSecond, onDrawn⟩ := same
    rw [eq_of_heq (Path.Step.coin.inj onFirst).2, eq_of_heq (Path.Step.coin.inj onSecond).2,
      eq_of_heq (Path.Step.coin.inj onDrawn).2]
    exact answered

/-- **The record of soundness at the ideal interaction**, where the interpretation applies the
check's functions as their laws: a false claim becomes accepted only where the natural drawn is
the payload's answer at the sum of the positions, which a uniform natural below the size drawn
after the payload and the positions is with at most one in the size. -/
noncomputable def idealSound [∀ type, SampleableType (CoinOf I type)] (laws : CheckLaw I)
    (profile : Nat) :
    RoundByRound ((idealNames I profile).acceptance.ideal (fun _ => Unit) read)
      (fun tagged (_ : Unit) =>
        QuodLibrary.Provider.taggedValid I relationR [] .bool witnessType tagged)
      (fun _ (_ : Unit) => True) (Backward.unit _ (CoinTypeOf vocabulary) (CoinOf I) _)
      (fun _ _ => 1 / (size : ENNReal)) where
  holds := guessed read
  start _ _ held := ⟨(), rfl, held.resolve_right fun ⟨_, _, _, _, empty, _⟩ => by cases empty⟩
  heard _ path _ _ held := ⟨(), rfl, held.imp_right fun ⟨_, _, _, _, equal, _⟩ => by
    rcases path with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, rest⟩⟩⟩⟩ <;> simp at equal⟩
  finish tagged path transcript _ _ found accepted _ := ⟨(), rfl, by
    rw [idealAcceptance_hearing] at found
    obtain ⟨held, first, second, drawn, rfl, rfl⟩ := idealHearing_done found
    rcases ideal_accepts read laws profile tagged held first second drawn accepted with
      true | answered
    · obtain ⟨tag, stated⟩ := tagged
      cases true
      exact .inl (valid_true laws.zero tag)
    · exact .inr ⟨held, first, second, drawn, rfl, answered⟩⟩
  bound tagged path hearing found atCoin := by
    rw [idealAcceptance_hearing] at found
    by_cases valid : QuodLibrary.Provider.taggedValid I relationR [] .bool witnessType tagged
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun drawn event => ?_) zero_le
      obtain ⟨_, _, fresh⟩ := event
      exact fresh ⟨(), Backward.unit_along _ _ _ _, .inl valid⟩
    obtain ⟨held, ⟨rfl, rfl⟩ | ⟨first, rfl, rfl⟩ | ⟨first, second, rfl, rfl⟩⟩ :=
      idealHearing_atCoin found atCoin
    · rw [positionHearing_block]
      refine prEvent_bind_le_of_forall_le_of_support (m := ProbComp) _ _ _
        fun (first : Fin length) _ => ?_
      refine prEvent_bind_le_of_forall_le_of_support (m := ProbComp) _ _ _
        fun (second : Fin length) _ => ?_
      rw [prEvent_map]
      refine (prEvent_mono _ _ _ fun drawn event => ?_).trans
        (guess_le (answerNat (read entriesLabel held.2 (positionAt (first + second)))))
      obtain ⟨_, after, _⟩ := event
      exact guessed_at read valid after
    · rw [secondHearing_block]
      refine prEvent_bind_le_of_forall_le_of_support (m := ProbComp) _ _ _
        fun (second : Fin length) _ => ?_
      rw [prEvent_map]
      refine (prEvent_mono _ _ _ fun drawn event => ?_).trans
        (guess_le (answerNat (read entriesLabel held.2 (positionAt (first + second)))))
      obtain ⟨_, after, _⟩ := event
      exact guessed_at read valid after
    · rw [targetHearing_block, prEvent_map]
      refine (prEvent_mono _ _ _ fun drawn event => ?_).trans
        (guess_le (answerNat (read entriesLabel held.2 (positionAt (first + second)))))
      obtain ⟨_, after, _⟩ := event
      exact guessed_at read valid after

end Record

/-! ## The route from the ideal game -/

/-- The ideal hearing of the scheme's interaction has one block, at every representation of
handles. -/
theorem idealNames_blocks {Payload : OracleLabel → Type}
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (Salt : OracleLabel → Type) (profile : Nat) (tagged : List UInt8 × El I.carrier .bool) :
    (((idealNames I profile).ideal Salt read).hearing tagged).blocksAtMost 1 := by
  rw [idealNames_hearing]
  exact idealHearing_blocks

/-- **The evidence of the scheme at the ideal game**, at any read of payloads and any drawing,
where the interpretation applies the check's functions as their laws: no player that asks a
number of cells wins with more than that number and one, times the ratio of the drawing and one
in the size. -/
noncomputable def evidence [∀ type, SampleableType (CoinOf I type)] {Payload : OracleLabel → Type}
    [∀ label, DecidableEq (Payload label)] [DecidableEq (El I.carrier .bool)]
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (laws : CheckLaw I) (profile : Nat) (Com : OracleLabel → Type)
    [∀ label, DecidableEq (Com label)] (drawing : Drawing (CoinTypeOf vocabulary) (CoinOf I)) :
    Route ((idealNames I profile).idealGame Com read drawing
      (taggedValid I relationR [] .bool witnessType)) [] :=
  RoundByRound.idealRoute (idealSound read laws profile) Com drawing 1
    (idealNames_blocks read Com profile) (1 / (size : ENNReal)) fun _ _ => le_rfl

/-- The error of the evidence at a budget: the cells asked and one block, at the ratio of the
drawing and one in the size. -/
theorem evidence_error [∀ type, SampleableType (CoinOf I type)] {Payload : OracleLabel → Type}
    [∀ label, DecidableEq (Payload label)] [DecidableEq (El I.carrier .bool)]
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (laws : CheckLaw I) (profile : Nat) (Com : OracleLabel → Type)
    [∀ label, DecidableEq (Com label)] (drawing : Drawing (CoinTypeOf vocabulary) (CoinOf I))
    (budget : Budget) :
    (evidence read laws profile Com drawing).error budget [] =
      ((budget cells + 1 : Nat) : ENNReal) * (drawing.ratio * (1 / (size : ENNReal))) :=
  rfl

end

end QuodSchemes.OpenedEntry.Evidence
