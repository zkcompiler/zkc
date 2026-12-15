module

public import QuodSchemes.OpenedEntry.Generated
public import Demonstrandum.Theory.Provider.Route
import VCVio.EvalDist.ProbabilityBounds

/-!
# An entry opened: the evidence at the ideal game

At the ideal game of the interaction at names, a payload stands behind the handle that the
opening hears, and the decision reads it. The hearing there is closed (`ideal_hearing`): a
payload of the kind's label, and then one block of two coins, the position and the natural
below the size (`idealHearing_blocks`). Where the interpretation applies the tree unit's
comparison as its law, the decision accepts a false claim only where the payload's answer at
the position drawn is the natural drawn (`ideal_accepts`).

So the record of soundness at the ideal interaction (`idealSound`) holds where the claim is
valid or the path is a payload, a position and a natural that is its answer there: at the
coin of the position the block draws both coins, and at the coin of the natural it draws the
natural; either way the natural is uniform below the size and drawn after the payload and the
position, so it is the answer with at most one in the size. The route from the ideal game
(`evidence`) follows by `Demonstrandum.RoundByRound.idealRoute` with one block.
-/

namespace QuodSchemes.OpenedEntry.Evidence

open Demonstrandum Demonstrandum.Source Quod.Datum QuodLibrary.Tree OracleSpec OracleComp
open QuodSchemes.OpenedEntry.Protocol QuodSchemes.OpenedEntry.Generated

@[expose] public section

variable {I : Interpretation vocabulary}

/-! ## The ideal hearing -/

/-- The interaction at names of the scheme's programs read at chunks, at tagged claims. -/
noncomputable abbrev idealNames (I : Interpretation vocabulary) (profile : Nat) :
    NamedInteraction (List UInt8) OracleLabel (CoinTypeOf vocabulary) (CoinOf I) (QueryPosition I)
      (AnswerOf I) (List UInt8 × El I.carrier .bool) (Val I.carrier) (Val I.carrier) :=
  (namesOf I profile hearer decision [] .bool).comap
    (Prod.snd : List UInt8 × El I.carrier .bool → El I.carrier .bool)

/-- The view of the opening at a position and a natural drawn: the first handle, the position
and the natural. -/
def openedView (place : Fin length) (drawn : Fin size) : Val I.carrier :=
  .tuple [encode I.carrier handleType ⟨0⟩, .nat place.val, .nat drawn.val]

/-- The hearing of the opening at the ideal game after a handle of the kind's label: the natural
below the size, after the position. -/
def targetHearing {Handle : OracleLabel → Type} (held : Handle entriesLabel) (place : Fin length) :
    Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Handles OracleLabel Handle) :=
  .coin targetCoin fun drawn => .done (openedView place drawn, [⟨entriesLabel, held⟩])

/-- The hearing of the opening at the ideal game after a handle of the kind's label: one block of
the position and the natural below the size. -/
def positionHearing {Handle : OracleLabel → Type} (held : Handle entriesLabel) :
    Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Handles OracleLabel Handle) :=
  .coin positionCoin fun place => targetHearing held place

/-- The hearing of the opening at the ideal game, at a representation of handles: a handle of
the kind's label, and then the position and the natural below the size. -/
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
      exact fun _ _ => trivial
    · simp only [same, dite_false]
      trivial

/-! ## Paths of the ideal hearing -/

section Paths

variable {Handle : OracleLabel → Type}

/-- A path along which the hearing after a handle stands at a coin: none, or the position. -/
theorem positionHearing_atCoin {held : Handle entriesLabel}
    {path : Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)}
    {hearing : Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Handles OracleLabel Handle)}
    (found : (positionHearing held).advance path = some hearing) (coin : hearing.atCoin = true) :
    (path = [] ∧ hearing = positionHearing held) ∨
      ∃ place : Fin length, path = [.coin positionCoin place] ∧
        hearing = targetHearing held place := by
  rcases path with _ | ⟨_ | ⟨said, place⟩, rest⟩
  · cases found
    exact .inl ⟨rfl, rfl⟩
  · cases found
  · simp only [positionHearing, Hearing.advance] at found
    split at found
    · rename_i same
      subst same
      rcases rest with _ | ⟨_ | ⟨said, drawn⟩, rest⟩
      · cases found
        exact .inr ⟨place, rfl, rfl⟩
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

/-- A path that the hearing after a handle follows to an end: the position and the natural. -/
theorem positionHearing_done {held : Handle entriesLabel}
    {path : Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)}
    {transcript : Val I.carrier × Handles OracleLabel Handle}
    (found : (positionHearing held).advance path = some (.done transcript)) :
    ∃ (place : Fin length) (drawn : Fin size),
      path = [.coin positionCoin place, .coin targetCoin drawn] ∧
        transcript = (openedView place drawn, [⟨entriesLabel, held⟩]) := by
  rcases path with _ | ⟨_ | ⟨said, place⟩, rest⟩
  · cases found
  · cases found
  · simp only [positionHearing, Hearing.advance] at found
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
            exact ⟨place, drawn, rfl, rfl⟩
          · cases found
        · cases found
    · cases found

/-- A path along which the ideal hearing stands at a coin: a handle of the kind's label, and
then nothing or the position. -/
theorem idealHearing_atCoin
    {path : Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)}
    {hearing : Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
      (Val I.carrier × Handles OracleLabel Handle)}
    (found : (idealHearing (I := I)).advance path = some hearing) (coin : hearing.atCoin = true) :
    ∃ held, (path = [.heard (.oracle entriesLabel held)] ∧ hearing = positionHearing held) ∨
      ∃ place : Fin length,
        path = [.heard (.oracle entriesLabel held), .coin positionCoin place] ∧
        hearing = targetHearing held place := by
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
        rcases positionHearing_atCoin found coin with ⟨rfl, rfl⟩ | ⟨place, rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨place, rfl, rfl⟩
      · simp only [idealHearing, Hearing.advance, same, dite_false] at found
        rcases rest with _ | ⟨_, _⟩
        · cases found
          cases coin
        · cases found
  · cases found

/-- A path that the ideal hearing follows to an end: a handle of the kind's label, the position
and the natural. -/
theorem idealHearing_done
    {path : Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)}
    {transcript : Val I.carrier × Handles OracleLabel Handle}
    (found : (idealHearing (I := I)).advance path = some (.done transcript)) :
    ∃ (held : Handle entriesLabel) (place : Fin length) (drawn : Fin size),
      path = [.heard (.oracle entriesLabel held), .coin positionCoin place,
        .coin targetCoin drawn] ∧
        transcript = (openedView place drawn, [⟨entriesLabel, held⟩]) := by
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
        obtain ⟨place, drawn, rfl, rfl⟩ := positionHearing_done found
        exact ⟨held, place, drawn, rfl, rfl⟩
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

/-- **The ideal decision accepts exactly at a true claim or a guess**, where the interpretation
applies the tree unit's comparison as its law: the payload's answer at the position is the
natural drawn. -/
theorem ideal_accepts_iff (opened : OpenedLaw I) (profile : Nat)
    (tagged : List UInt8 × El I.carrier .bool) (held : Unit × Payload entriesLabel)
    (place : Fin length) (drawn : Fin size) :
    ((idealNames I profile).acceptance.ideal (fun _ => Unit) read).accepts tagged
        (openedView place drawn, [⟨entriesLabel, held⟩]) () ↔
      tagged.2 = true ∨ answerNat (read entriesLabel held.2 (positionAt place)) = drawn.val := by
  change (simulateQ (reads read) (decideWith
    (byPosition ([⟨entriesLabel, held⟩] : Handles OracleLabel (Salted (fun _ => Unit) Payload)))
    ((fun _ => ()) <$> decidingOf I (meaning I decision []
      [.bool tagged.2, openedView place drawn]))).run).run = some () ↔ _
  rw [deciding_same, openedView, opening_deciding opened (show Bool from tagged.2) ⟨0⟩ place drawn,
    decidingAt_queryNode (I := I) ⟨0⟩ place]
  simp [decideWith, OptionT.run_bind, Option.elimM, byPosition, reads]
  split
  · rename_i passed
    refine iff_of_true (by simp) ?_
    rcases Bool.or_eq_true_iff.mp passed with claimed | guessed
    · exact .inl claimed
    · exact .inr (of_decide_eq_true guessed)
  · rename_i failed
    refine iff_of_false (by simp) fun either => failed ?_
    rcases either with claimed | guessed
    · exact Bool.or_eq_true_iff.mpr (.inl claimed)
    · exact Bool.or_eq_true_iff.mpr (.inr (decide_eq_true guessed))

/-- The ideal decision accepts a false claim only at a guess. -/
theorem ideal_accepts (opened : OpenedLaw I) (profile : Nat)
    (tagged : List UInt8 × El I.carrier .bool) (held : Unit × Payload entriesLabel)
    (place : Fin length) (drawn : Fin size)
    (accepted : ((idealNames I profile).acceptance.ideal (fun _ => Unit) read).accepts tagged
      (openedView place drawn, [⟨entriesLabel, held⟩]) ()) :
    tagged.2 = true ∨ answerNat (read entriesLabel held.2 (positionAt place)) = drawn.val :=
  (ideal_accepts_iff read opened profile tagged held place drawn).mp accepted

end Ideal

/-! ## The record at the ideal interaction -/

/-- The scheme's witness: the vector. -/
abbrev witnessType : GroundTy := vector.eval [] [] []

/-- The relation's meaning is the claim. -/
theorem relation_meaning (stated : Bool) (witness : Val I.carrier) :
    meaning I relationR [] [.bool stated, witness] = pure (.bool stated) := rfl

/-- A true claim is valid, at any tag. -/
theorem valid_true (tag : List UInt8) :
    taggedValid I relationR [] .bool witnessType ((tag, true) : List UInt8 × El I.carrier .bool) :=
  ⟨fun _ => (0 : Nat), relation_meaning true _⟩


section Record

variable {Payload : OracleLabel → Type}
  (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)

section Drawn

variable [∀ type, SampleableType (CoinOf I type)]

/-- The block of coins after a handle: the position and then the natural, each uniform. -/
theorem positionHearing_block {Handle : OracleLabel → Type} (held : Handle entriesLabel) :
    Hearing.block (positionHearing (I := I) held) =
      ($ᵗ (CoinOf I positionCoin)) >>= fun place =>
        (fun drawn => (([.coin positionCoin place, .coin targetCoin drawn] :
            Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)),
          (.done (openedView place drawn, [⟨entriesLabel, held⟩]) :
            Hearing (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)
              (Val I.carrier × Handles OracleLabel Handle)))) <$>
          ($ᵗ (CoinOf I targetCoin)) := by
  simp only [positionHearing, targetHearing, Hearing.block, map_eq_bind_pure_comp, bind_assoc,
    pure_bind, Function.comp_def]

/-- The block of coins after a handle and a position: the natural, uniform. -/
theorem targetHearing_block {Handle : OracleLabel → Type} (held : Handle entriesLabel)
    (place : Fin length) :
    Hearing.block (targetHearing (I := I) held place) =
      (fun drawn => (([.coin targetCoin drawn] :
            Path (Heard (List UInt8) OracleLabel Handle) (CoinTypeOf vocabulary) (CoinOf I)),
          (.done (openedView place drawn, [⟨entriesLabel, held⟩]) :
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
label, a position and the natural that the payload answers there. -/
def guessed (tagged : List UInt8 × El I.carrier .bool)
    (path : Path (Heard (List UInt8) OracleLabel (Salted (fun _ => Unit) Payload))
      (CoinTypeOf vocabulary) (CoinOf I)) (_ : Unit) : Prop :=
  taggedValid I relationR [] .bool witnessType tagged ∨
    ∃ (held : Unit × Payload entriesLabel) (place : Fin length) (drawn : Fin size),
      path = [.heard (.oracle entriesLabel held), .coin positionCoin place,
        .coin targetCoin drawn] ∧
        answerNat (read entriesLabel held.2 (positionAt place)) = drawn.val

/-- The guess along a path of a handle, a position and a natural is the payload's answer at the
position. -/
theorem guessed_at {tagged : List UInt8 × El I.carrier .bool}
    {held : Unit × Payload entriesLabel} {place : Fin length} {drawn : Fin size}
    (invalid : ¬ taggedValid I relationR [] .bool witnessType tagged)
    (holds : guessed read tagged [.heard (.oracle entriesLabel held), .coin positionCoin place,
      .coin targetCoin drawn] ()) :
    answerNat (read entriesLabel held.2 (positionAt place)) = drawn.val := by
  rcases holds with valid | ⟨held', place', drawn', same, answered⟩
  · exact absurd valid invalid
  · simp only [List.cons.injEq, Path.Step.heard.injEq, Heard.oracle.injEq, heq_eq_eq, true_and,
      and_true] at same
    obtain ⟨rfl, onPlace, onDrawn⟩ := same
    rw [eq_of_heq (Path.Step.coin.inj onPlace).2, eq_of_heq (Path.Step.coin.inj onDrawn).2]
    exact answered

/-- **The record of soundness at the ideal interaction**, where the interpretation applies the
tree unit's comparison as its law: a false claim becomes accepted only where the natural drawn
is the payload's answer at the position, which a uniform natural below the size drawn after the
payload and the position is with at most one in the size. -/
noncomputable def idealSound [∀ type, SampleableType (CoinOf I type)] (opened : OpenedLaw I)
    (profile : Nat) :
    RoundByRound ((idealNames I profile).acceptance.ideal (fun _ => Unit) read)
      (fun tagged (_ : Unit) => taggedValid I relationR [] .bool witnessType tagged)
      (fun _ (_ : Unit) => True) (Backward.unit _ (CoinTypeOf vocabulary) (CoinOf I) _)
      (fun _ _ => 1 / (size : ENNReal)) where
  holds := guessed read
  start _ _ held := ⟨(), rfl, held.resolve_right fun ⟨_, _, _, empty, _⟩ => by cases empty⟩
  heard _ path _ _ held := ⟨(), rfl, held.imp_right fun ⟨_, _, _, equal, _⟩ => by
    rcases path with _ | ⟨_, _ | ⟨_, _ | ⟨_, rest⟩⟩⟩ <;> simp at equal⟩
  finish tagged path transcript _ _ found accepted _ := ⟨(), rfl, by
    rw [idealAcceptance_hearing] at found
    obtain ⟨held, place, drawn, rfl, rfl⟩ := idealHearing_done found
    rcases ideal_accepts read opened profile tagged held place drawn accepted with
      true | answered
    · obtain ⟨tag, stated⟩ := tagged
      cases true
      exact .inl (valid_true tag)
    · exact .inr ⟨held, place, drawn, rfl, answered⟩⟩
  bound tagged path hearing found atCoin := by
    rw [idealAcceptance_hearing] at found
    obtain ⟨held, ⟨rfl, rfl⟩ | ⟨place, rfl, rfl⟩⟩ := idealHearing_atCoin found atCoin
    · rw [positionHearing_block]
      by_cases valid : taggedValid I relationR [] .bool witnessType tagged
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun drawn event => ?_) zero_le
        obtain ⟨_, _, fresh⟩ := event
        exact fresh ⟨(), Backward.unit_along _ _ _ _, .inl valid⟩
      · refine prEvent_bind_le_of_forall_le_of_support (m := ProbComp) _ _ _ fun place _ => ?_
        rw [prEvent_map]
        refine (prEvent_mono _ _ _ fun drawn event => ?_).trans
          (guess_le (answerNat (read entriesLabel held.2 (positionAt place))))
        obtain ⟨_, after, _⟩ := event
        exact guessed_at read valid after
    · rw [targetHearing_block, prEvent_map]
      by_cases valid : taggedValid I relationR [] .bool witnessType tagged
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun drawn event => ?_) zero_le
        obtain ⟨_, _, fresh⟩ := event
        exact fresh ⟨(), Backward.unit_along _ _ _ _, .inl valid⟩
      · refine (prEvent_mono _ _ _ fun drawn event => ?_).trans
          (guess_le (answerNat (read entriesLabel held.2 (positionAt place))))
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
where the interpretation applies the tree unit's comparison as its law: no player that asks a
number of cells wins with more than that number and one, times the ratio of the drawing and one
in the size. -/
noncomputable def evidence [∀ type, SampleableType (CoinOf I type)] {Payload : OracleLabel → Type}
    [∀ label, DecidableEq (Payload label)] [DecidableEq (El I.carrier .bool)]
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (opened : OpenedLaw I) (profile : Nat) (Com : OracleLabel → Type)
    [∀ label, DecidableEq (Com label)] (drawing : Drawing (CoinTypeOf vocabulary) (CoinOf I)) :
    Route ((idealNames I profile).idealGame Com read drawing
      (taggedValid I relationR [] .bool witnessType)) [] :=
  RoundByRound.idealRoute (idealSound read opened profile) Com drawing 1
    (idealNames_blocks read Com profile) (1 / (size : ENNReal)) fun _ _ => le_rfl

/-- The error of the evidence at a budget: the cells asked and one block, at the ratio of the
drawing and one in the size. -/
theorem evidence_error [∀ type, SampleableType (CoinOf I type)] {Payload : OracleLabel → Type}
    [∀ label, DecidableEq (Payload label)] [DecidableEq (El I.carrier .bool)]
    (read : (label : OracleLabel) → Payload label → QueryPosition I label → AnswerOf I label)
    (opened : OpenedLaw I) (profile : Nat) (Com : OracleLabel → Type)
    [∀ label, DecidableEq (Com label)] (drawing : Drawing (CoinTypeOf vocabulary) (CoinOf I))
    (budget : Budget) :
    (evidence read opened profile Com drawing).error budget [] =
      ((budget cells + 1 : Nat) : ENNReal) * (drawing.ratio * (1 / (size : ENNReal))) :=
  rfl

end

end QuodSchemes.OpenedEntry.Evidence
