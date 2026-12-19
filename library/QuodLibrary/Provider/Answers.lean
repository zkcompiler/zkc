module

public import QuodLibrary.Provider.Share
public import QuodLibrary.Provider.Runs
public import Demonstrandum.Semantics.Binders.Search
public import Demonstrandum.Semantics.Bounded
import Demonstrandum.Semantics.Types.Size

/-!
# The law of the provider's answers

The answers of a provider reply to a query through a handle at a position: the commitment that
the handle names, then the first handle with that commitment whose openings hold the position,
and the item of the first such opening. This module says that of the code, at every commitment
and at every count of handles and of openings.

**The typed lookup** (`stateAnswer`) is that answer as a function of a typed state: the state is
the count, of each handle its commitment or none, and of each handle its openings or none
(`stateG`); an opening is its position, its item and what the commitment adds (`openedG`). The
written type of the provider's state evaluates to that type (`providerState_eval`), where the
written types of a commitment and of an opening evaluate to theirs.

**The law** (`queryCode_run`, `queryBody_answers`): the interpreter at the query's body, at a
typed state, a handle and a position below the length, is the reply by the typed lookup: the
state with the answer, or a rejection where there is none (`replied`). It is proved of the run of
the code, by the rules of the constructs, one piece of the code after another
(`openingRound_run`, `handleRound_run`, `queryArm_run`); the two searches are the first pick of
their rounds. The law asks of a commitment its ground type and the law of the function that
compares two, and of the opening nothing but its shape.

At a share of a commitment (`CommitmentShare.queryBody_answers`), two commitments agree where
they read as the same commitment of the theory, and the typed state is of the type that the
written type of the state over the commitment's code evaluates to
(`CommitmentShare.providerState_eval`).

SKELETON: real. Owed and not stated here: that the typed lookup is the answer of the theory's
table at what the state reads as; it is a part of the law of a provider's code
(`QuodLibrary.Provider.providerCodeLaw`).
-/

namespace QuodLibrary.Provider

open Quod.Datum Quod.Datum.Binders Demonstrandum OracleSpec OracleComp

public section

/-! ## The typed state and the typed lookup -/

section Typed

variable {c : Carriers} (comG itemG : GroundTy) (more : List GroundTy)

/-- The ground type of an opening heard: the position, the item and what the commitment adds. -/
abbrev openedG : GroundTy := .tuple (.nat :: itemG :: more)

/-- The ground type of the commitments of the handles: of each, its commitment or none. -/
abbrev commitmentsG (handles : Nat) : GroundTy :=
  .sequence handles fun _ => optionOf comG

/-- The ground type of the openings of the handles: of each, its openings or none. -/
abbrev tableG (handles openings : Nat) : GroundTy :=
  .sequence handles fun _ => optionOf (.sequence openings fun _ => openedG itemG more)

/-- The ground type of the provider's state: the count, the commitments and the openings. -/
abbrev stateG (handles openings : Nat) : GroundTy :=
  .tuple [.nat, commitmentsG comG handles, tableG itemG more handles openings]

variable {comG itemG more} (agree : El c comG → El c comG → Bool) {handles openings : Nat}

/-- The item of an opening, where its position is the one asked. -/
@[expose] def openingAnswer (asked : Nat) (opening : El c (openedG itemG more)) :
    Option (El c itemG) :=
  if natOf (firstOf (itemsOf opening)) = asked then some (firstOf (restOf (itemsOf opening)))
  else none

/-- The item at the position asked among a handle's openings, where the handle's commitment
agrees with the one asked. -/
@[expose] def handleAnswer (root : El c comG) (asked : Nat) (made : El c (optionOf comG))
    (held : El c (optionOf (.sequence openings fun _ => openedG itemG more))) :
    Option (El c itemG) :=
  match readOption made with
  | none => none
  | some own =>
    if agree own root = true then
      match readOption held with
      | none => none
      | some listed => firstFound openings fun position =>
        openingAnswer asked (itemAt listed position)
    else none

/-- The answer at a handle below the bound and a position: at the handle's commitment, the first
handle whose commitment agrees with it and whose openings hold the position. -/
@[expose] def nameAnswer (commitments : El c (commitmentsG comG handles))
    (table : El c (tableG itemG more handles openings)) (name : Fin handles) (asked : Nat) :
    Option (El c itemG) :=
  match readOption (itemAt commitments name) with
  | none => none
  | some root => firstFound handles fun position =>
    handleAnswer agree root asked (itemAt commitments position) (itemAt table position)

/-- **The typed lookup**: the answer of a state at the name of a handle and a position. -/
@[expose] def stateAnswer (state : El c (stateG comG itemG more handles openings))
    (name asked : Nat) : Option (El c itemG) :=
  if below : name < handles then
    nameAnswer agree (firstOf (restOf (itemsOf state)))
      (firstOf (restOf (restOf (itemsOf state)))) ⟨name, below⟩ asked
  else none

end Typed

/-! ## The written type of the state -/

section Written

variable {comG itemG : GroundTy} {more : List GroundTy}

/-- A sequence of a literal length, of an item with one ground type wherever it is evaluated. -/
theorem literalSequence_eval (item : Ty) (ground : GroundTy) (count : Nat)
    (evaluated : ∀ naturals families indices, item.eval naturals families indices = ground)
    (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (Ty.sequence item (.literal count)).eval naturals families indices =
      .sequence count fun _ => ground := by
  simp only [Ty.eval, evaluated]
  rw [Size.eval_literal]

/-- A value that may be absent, of a type with one ground type wherever it is evaluated. -/
theorem absent_eval (inner : Ty) (ground : GroundTy)
    (evaluated : ∀ naturals families indices, inner.eval naturals families indices = ground)
    (naturals : List Nat) (families : List (List Nat → GroundTy)) (indices : List Nat) :
    (Ty.variant [Core.unit, inner]).eval naturals families indices = optionOf ground := by
  simp only [Ty.eval, Ty.evalAll, Core.unit, evaluated, optionOf]

/-- **The written type of the provider's state evaluates to the type of the typed state**,
where the written type of a commitment and of an opening evaluate to theirs. -/
theorem providerState_eval (com opening : Ty)
    (evaluated : ∀ naturals families indices, com.eval naturals families indices = comG)
    (opened : ∀ naturals families indices,
      opening.eval naturals families indices = openedG itemG more)
    (handles openings : Nat) (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) :
    (providerState com opening handles openings).eval naturals families indices =
      stateG comG itemG more handles openings := by
  have commitments := literalSequence_eval _ _ handles (absent_eval com comG evaluated)
  have table := literalSequence_eval _ _ handles
    (absent_eval _ _ (literalSequence_eval opening _ openings opened))
  unfold providerState commitmentsType tableType commitmentSlot openingsSlot
  rw [Ty.eval]
  simp only [Ty.evalAll, commitments, table]
  rfl

end Written

/-! ## The law of the code -/

section Law

variable {v : Vocabulary} {I : Interpretation v} {comG itemG : GroundTy} {more : List GroundTy}
  (agree : El I.carrier comG → El I.carrier comG → Bool) {handles openings : Nat}
  (environment : Environment I) (naturals indices : List Nat)

/-- An answer, or a rejection where there is none. -/
@[expose] def answerOr : Option (El I.carrier itemG) → Process I (Val I.carrier)
  | none => exit .reject
  | some answer => pure (encode I.carrier itemG answer)

/-- A reply: the state and the answer, or a rejection where there is none. -/
@[expose] def replied (state : Val I.carrier) :
    Option (El I.carrier itemG) → Process I (Val I.carrier)
  | none => exit .reject
  | some answer => pure (.tuple [state, encode I.carrier itemG answer])

/-- The round over an opening, at a position below the length, is the item of the opening where
its position is the one asked. -/
theorem openingRound_run (item : Ty) (length : Nat) (asked : Fin length)
    (opening : El I.carrier (openedG itemG more)) :
    (openingRound item length (.nat asked.val) (.tuple [])
        (encode I.carrier _ opening)).run I environment naturals indices =
      pure (encode I.carrier (optionOf itemG)
        (writeOption (openingAnswer asked.val opening))) := by
  unfold openingRound openingAnswer
  simp only [Code.run_ret, Code.run_compute, Code.run_branch, Expression.value, projectAt,
    inScope, orEnd, List.mapM_cons, List.mapM_nil, List.map_nil, sized_literal, except_bind_ok,
    exceptBind_ok, except_pure_ok, pure_bind, List.getElem?_cons_zero, List.getElem?_cons_succ,
    encode_nat, encode_tuple, encodeAll_cons,
    I.apply_boundedIs length (natOf (firstOf (itemsOf opening))) asked]
  by_cases hit : natOf (firstOf (itemsOf opening)) = asked.val <;>
    simp only [hit, ↓reduceIte, decide_true, decide_false] <;> rfl

variable (same : Key)
  (compares : ∀ left right : El I.carrier comG,
    I.apply same ⟨[], []⟩ [encode I.carrier comG left, encode I.carrier comG right] =
      .ok (.bool (agree left right)))

include compares

/-- The round over a handle is the item at the position asked among the handle's openings,
where its commitment agrees with the one asked: the search of its openings is the first pick. -/
theorem handleRound_run (item : Ty) (length : Nat) (asked : Fin length)
    (root : El I.carrier comG) (made : El I.carrier (optionOf comG))
    (held : El I.carrier (optionOf (.sequence openings fun _ => openedG itemG more))) :
    (handleRound same item length openings (encode I.carrier _ root) (.nat asked.val)
        (.tuple []) (encode I.carrier _ held) (encode I.carrier _ made)).run I environment
        naturals indices =
      pure (encode I.carrier (optionOf itemG)
        (writeOption (handleAnswer agree root asked.val made held))) := by
  unfold handleRound handleAnswer
  simp only [Code.run_optional, Code.run_ret, Code.run_compute, Expression.value, orEnd,
    bind_pure]
  cases readOption made with
  | none => rfl
  | some own =>
    simp only [Code.run_ret, Code.run_compute, Code.run_branch, Expression.value, orEnd,
      List.mapM_nil, List.map_nil, exceptBind_ok, except_pure_ok, pure_bind, bind_pure,
      compares own root]
    by_cases agreed : agree own root = true
    · simp only [agreed, ↓reduceIte, Code.run_optional, Code.run_ret, Code.run_compute,
        Expression.value, orEnd, bind_pure]
      cases readOption held with
      | none => rfl
      | some listed =>
        dsimp only
        rw [Code.run_find environment naturals (found := itemG) _ _ _ _ _ _ _ _ openings
          (sized_literal _ _ _) (fun round => [encode I.carrier _ (itemAt listed round)])
          (fun round => itemsAt_one _ _ listed round)
          (fun round => openingAnswer asked.val (itemAt listed round))
          (fun round => by
            simp only [Round.run_item, Round.run_code]
            exact openingRound_run environment naturals _ item length asked
              (itemAt listed round))]
        simp only [Code.run_optional, Code.run_ret, Code.run_compute, Expression.value, orEnd,
          bind_pure]
        cases firstFound openings fun round => openingAnswer asked.val (itemAt listed round) <;>
          rfl
    · simp only [agreed, Bool.false_eq_true, ↓reduceIte]
      rfl

variable (com : Ty)
  (evaluated : ∀ naturals families indices, com.eval naturals families indices = comG)

include evaluated

omit compares in
/-- The family of the type of a handle's commitment or none, at every static environment. -/
theorem commitmentSlot_family (families : List (List Nat → GroundTy)) :
    Ty.family naturals families indices (commitmentSlot com) = fun _ => optionOf comG := by
  funext
  simp only [Ty.family, commitmentSlot, Ty.eval, Ty.evalAll, Core.unit, evaluated, optionOf]

/-- The arm at the name of a handle below the bound is the answer at the name, or a rejection
where there is none: the search of the handles is the first pick. -/
theorem queryArm_run (item : Ty) (length : Nat) (asked : Fin length) (name : Fin handles)
    (commitments : El I.carrier (commitmentsG comG handles))
    (table : El I.carrier (tableG itemG more handles openings)) :
    (queryArm com same item length handles openings name.val (encode I.carrier _ table)
        (encode I.carrier _ commitments) (.nat asked.val)).run I environment naturals indices =
      answerOr (nameAnswer agree commitments table name asked.val) := by
  unfold queryArm nameAnswer
  simp only [Code.run_optional, Code.run_ret, Code.run_compute, Expression.value, orEnd,
    List.mapM_cons, List.mapM_nil, List.map_nil, List.map_cons, sized_literal, except_bind_ok,
    exceptBind_ok, except_pure_ok, pure_bind, bind_pure,
    commitmentSlot_family naturals indices com evaluated,
    apply_sequenceGet I _ name commitments]
  cases readOption (itemAt commitments name) with
  | none => exact rejected_run I environment naturals indices _
  | some root =>
    dsimp only
    rw [Code.run_find environment naturals (found := itemG) _ _ _ _ _ _ _ _ handles
      (sized_literal _ _ _)
      (fun round => [encode I.carrier _ (itemAt commitments round),
        encode I.carrier _ (itemAt table round)])
      (fun round => itemsAt_two _ _ _ commitments table round)
      (fun round => handleAnswer agree root asked.val (itemAt commitments round)
        (itemAt table round))
      (fun round => by
        simp only [Round.run_item, Round.run_code]
        exact handleRound_run agree environment naturals _ same compares item length asked root
          (itemAt commitments round) (itemAt table round))]
    simp only [Code.run_optional, Code.run_ret, bind_pure]
    cases firstFound handles fun round =>
      handleAnswer agree root asked.val (itemAt commitments round) (itemAt table round) with
    | none => exact rejected_run I environment naturals indices _
    | some answer => rfl

/-- **The run of the query's code at a typed state is the reply by the typed lookup**: the
state with the answer of the lookup at the handle's name and the position, or a rejection where
there is none. -/
theorem queryCode_run (opening item : Ty) (length : Nat) (asked : Fin length) (written : Ty)
    (state : El I.carrier (stateG comG itemG more handles openings)) (kind : Key)
    (sizes : List Nat) (types : List GroundTy) (name : Nat) :
    (queryCode com opening same item length handles openings written (encode I.carrier _ state)
        (.handle kind sizes types name) (.nat asked.val)).run I environment naturals indices =
      replied (encode I.carrier _ state) (stateAnswer agree state name asked.val) := by
  unfold queryCode stateAnswer
  simp only [Code.run_ret, Code.run_compute, Code.run_natural, Expression.value, projectAt,
    nameOf, inScope, orEnd, pure_bind, bind_pure, List.getElem?_cons_zero,
    List.getElem?_cons_succ, encode_tuple, encodeAll_cons, Code.runArm_generated]
  by_cases below : name < handles
  · simp only [List.getElem?_range below, dite_eq_left below,
      queryArm_run agree environment naturals indices same compares com evaluated item length
        asked ⟨name, below⟩]
    cases nameAnswer agree _ _ ⟨name, below⟩ asked.val with
    | none => simp only [answerOr, replied, exit_bind]
    | some answer => simp only [answerOr, replied, pure_bind]
  · have outside : (List.range handles)[name]? = none :=
      List.getElem?_eq_none (by simpa using below)
    simp only [outside, below, ↓reduceDIte, rejected_run, exit_bind, replied]

/-- **The interpreter at the query's body, at a typed state, a handle and a position below the
length, is the reply by the typed lookup.** -/
theorem queryBody_answers (opening item : Ty) (length : Nat) (asked : Fin length) (written : Ty)
    (state : El I.carrier (stateG comG itemG more handles openings)) (kind : Key)
    (sizes : List Nat) (types : List GroundTy) (name : Nat) :
    evalBody I environment naturals
        (queryBody com opening same item length handles openings written) indices
        [.nat asked.val, .handle kind sizes types name, encode I.carrier _ state] =
      replied (encode I.carrier _ state) (stateAnswer agree state name asked.val) :=
  (queryBody_run I environment naturals indices com opening same item length handles openings
    written _ _ _).trans
    (queryCode_run agree environment naturals indices same compares com evaluated opening item
      length asked written state kind sizes types name)

end Law

/-! ## At a share of a commitment -/

section Share

variable {v : Vocabulary} {X Seed A D : Type} [DecidableEq X] [SampleableType Seed]
  [DecidableEq A] [DecidableEq D] [SampleableType D]
  {a : ProviderTable v X Seed A D} {code : CommitmentCode} {Payload : OracleLabel → Type}
  {C : Hashed.Checking A D (List UInt8) OracleLabel (QueryPosition a.library.interpretation)
    (AnswerOf a.library.interpretation) Payload} {label : OracleLabel}

/-- Whether two commitments of code read as the same commitment of the theory. -/
@[expose] def CommitmentShare.agree (share : CommitmentShare a code C label)
    (left right : El a.library.interpretation.carrier share.comG) : Bool :=
  decide (share.readCom left = share.readCom right)

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- The written type of the provider's state over a commitment's code evaluates to the type of
the typed state at the share's ground types. -/
theorem CommitmentShare.providerState_eval (share : CommitmentShare a code C label)
    (handles openings : Nat) (naturals : List Nat) (families : List (List Nat → GroundTy))
    (indices : List Nat) :
    (providerState code.com code.opening handles openings).eval naturals families indices =
      stateG share.comG share.itemG share.more handles openings :=
  Provider.providerState_eval code.com code.opening share.com_eval share.opening_eval handles
    openings naturals families indices

omit [DecidableEq X] [SampleableType Seed] [DecidableEq A] [SampleableType D] in
/-- **The law of the answers at a share of a commitment**: the interpreter at the query's body
over the commitment's code, at a typed state, is the reply by the typed lookup, where two
commitments agree as they read as the same commitment of the theory. -/
theorem CommitmentShare.queryBody_answers (share : CommitmentShare a code C label)
    (environment : Environment a.library.interpretation) (naturals indices : List Nat)
    (item : Ty) (length handles openings : Nat) (asked : Fin length) (written : Ty)
    (state : El a.library.interpretation.carrier
      (stateG share.comG share.itemG share.more handles openings))
    (kind : Key) (sizes : List Nat) (types : List GroundTy) (name : Nat) :
    evalBody a.library.interpretation environment naturals
        (queryBody code.com code.opening code.same item length handles openings written) indices
        [.nat asked.val, .handle kind sizes types name,
          encode a.library.interpretation.carrier _ state] =
      replied (encode a.library.interpretation.carrier _ state)
        (stateAnswer share.agree state name asked.val) :=
  Provider.queryBody_answers share.agree environment naturals indices code.same share.same_law
    code.com share.com_eval code.opening item length asked written state kind sizes types name

end Share

end

end QuodLibrary.Provider
