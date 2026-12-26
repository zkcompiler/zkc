module

public import Demonstrandum.Theory.Opening.HashOpenings

/-!
# The rules of two kinds of commitment, over one primitive or two

Two sets of rules (`Rules`, in `Opening.Core`) at two types of labels are one set at the sum of the
labels (`Rules.sum`). It reads and holds by side, and its check runs the left rules on the left
items (`takeLeft`) and then the right rules on the right items (`takeRight`), and joins the two
reports (`Report.join`): a pass where both pass, and otherwise a failure that keeps what each side
accepted, carried back by `inLeft` and `inRight`. The items are assertions at the sum of the labels
(`Joined`), whose commitments have decidable equality where each side's do (`sumDecidableEq`).
Provers join the same way (`Prover.sum`), and the sum of two provers that open is a prover that
opens (`sum_opens`).

A split of a game into two (`Split`) maps each player to a player of each part, keeps every
budget, and bounds the advantage by the sum of the parts' advantages. It is a route to the two
parts whose error is the sum (`Split.route`), and bounds of the two parts bound the whole by
their sum (`Split.bounded`).

Rules over a primitive extend to a larger primitive that contains it (`Rules.extend`): the check
is lifted, and an extracting holding reads the part of the log that a trim map keeps.
`Prover.extend` lifts a prover, and the extension keeps the law of opening (`extend_opens`), at
the answers restricted to the smaller primitive (`restrictAnswers`). Two
sets of rules over two primitives are one set over the sum of the primitives (`Rules.separate`):
each is extended with its side of the log (`leftLog` and `rightLog`), and
the two are summed. `twoClasses` joins counted classes of queries of each primitive into classes
of queries of the sum.

SKELETON: real.
-/

namespace Demonstrandum

open OracleSpec OracleComp

@[expose] public section

/-! ## The log of two primitives, one at a time -/

/-- The queries of a log of two primitives that are of the left one, in order. -/
def leftLog {ι κ : Type} {prim : OracleSpec.{0, 0} ι} {other : OracleSpec.{0, 0} κ} :
    QueryLog (prim + other) → QueryLog prim
  | [] => []
  | ⟨.inl asked, reply⟩ :: rest => ⟨asked, reply⟩ :: leftLog rest
  | ⟨.inr _, _⟩ :: rest => leftLog rest

/-- The queries of a log of two primitives that are of the right one, in order. -/
def rightLog {ι κ : Type} {prim : OracleSpec.{0, 0} ι} {other : OracleSpec.{0, 0} κ} :
    QueryLog (prim + other) → QueryLog other
  | [] => []
  | ⟨.inl _, _⟩ :: rest => rightLog rest
  | ⟨.inr asked, reply⟩ :: rest => ⟨asked, reply⟩ :: rightLog rest

end

/-! ## The answers of a primitive held in a larger one -/

public section

section Lift

variable {ι κ : Type} {prim : OracleSpec.{0, 0} ι} {larger : OracleSpec.{0, 0} κ}
  [prim ⊂ₒ larger]

/-- The answers of a primitive held in a larger one, where the larger one answers as one
function: the answer to each query lifted into it. -/
@[expose] def restrictAnswers (answers : QueryImpl larger Id) : QueryImpl prim Id :=
  answers ∘ₛ ⟨fun asked => liftM (prim.query asked)⟩

/-- A computation lifted into a larger primitive, answered as one function, is the computation
answered by the restriction. -/
theorem simulateQ_liftComp_restrict (answers : QueryImpl larger Id) {α : Type}
    (computation : OracleComp prim α) :
    simulateQ answers (liftComp computation larger) =
      simulateQ (restrictAnswers answers) computation := by
  rw [liftComp_def, restrictAnswers, QueryImpl.simulateQ_compose]

end Lift

end

end Demonstrandum

namespace Demonstrandum.Opening

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

variable {L R : Type} {C Y I V E : L → Type} {D Z J W F : R → Type}
  (left : Rules prim C Y I V E) (right : Rules prim D Z J W F)

/-- Decidable equality at a sum of two families of types, from that of each family. -/
instance sumDecidableEq {C : L → Type} {D : R → Type} [∀ l, DecidableEq (C l)]
    [∀ r, DecidableEq (D r)] :
    ∀ k, DecidableEq (Sum.elim C D k)
  | .inl l => inferInstanceAs (DecidableEq (C l))
  | .inr r => inferInstanceAs (DecidableEq (D r))

/-- An assertion at the sum of two kinds of labels. -/
abbrev Joined (C I V E : L → Type) (D J W F : R → Type) :=
  Assertion (Sum.elim C D) (Sum.elim I J) (Sum.elim V W) (Sum.elim E F)

/-- An assertion of the left kind as a joined assertion. -/
def inLeft : Assertion C I V E → Joined C I V E D J W F
  | ⟨l, v⟩ => ⟨.inl l, v⟩

/-- An assertion of the right kind as a joined assertion. -/
def inRight : Assertion D J W F → Joined C I V E D J W F
  | ⟨r, v⟩ => ⟨.inr r, v⟩

/-- The assertion of the left kind in a joined assertion; none at the right kind. -/
def takeLeft : Joined C I V E D J W F → Option (Assertion C I V E)
  | ⟨.inl l, v⟩ => some ⟨l, v⟩
  | ⟨.inr _, _⟩ => none

/-- The assertion of the right kind in a joined assertion; none at the left kind. -/
def takeRight : Joined C I V E D J W F → Option (Assertion D J W F)
  | ⟨.inr r, v⟩ => some ⟨r, v⟩
  | ⟨.inl _, _⟩ => none

/-- The report of the sum from the reports of the two sides: a pass where both pass, and
otherwise a failure with what each side accepted. -/
def Report.join (items : List (Joined C I V E D J W F))
    (a : Report (Assertion C I V E)) (b : Report (Assertion D J W F)) :
    Report (Joined C I V E D J W F) :=
  if a.passed && b.passed then .pass else
    .fail ((a.accepted (items.filterMap takeLeft)).map inLeft ++
           (b.accepted (items.filterMap takeRight)).map inRight)

/-- The rules of two kinds of labels over one primitive: each side reads and holds by its own
rules, and the check runs the left check on the left items and then the right check on the right
items. -/
def Rules.sum : Rules prim (Sum.elim C D) (Sum.elim Y Z)
    (Sum.elim I J) (Sum.elim V W) (Sum.elim E F) where
  read
    | .inl l => left.read l
    | .inr r => right.read r
  holding
    | .inl l => left.holding l
    | .inr r => right.holding r
  check items := do
    let first ← left.check (items.filterMap takeLeft)
    let second ← right.check (items.filterMap takeRight)
    pure (Report.join items first second)

/-- The prover of the summed rules: each side commits and presents by its own prover. -/
def Prover.sum (a : Prover prim C Y I E) (b : Prover prim D Z J F) :
    Prover prim (Sum.elim C D) (Sum.elim Y Z) (Sum.elim I J) (Sum.elim E F) where
  Kept := Sum.elim a.Kept b.Kept
  commit
    | .inl l => a.commit l
    | .inr r => b.commit r
  present
    | .inl l => a.present l
    | .inr r => b.present r

/-- The sum of two provers that open is a prover that opens the summed rules. -/
theorem sum_opens {a : Prover prim C Y I E} {b : Prover prim D Z J F}
    (first : Opens left a) (second : Opens right b) : Opens (left.sum right) (a.sum b) := by
  intro answers items issued
  have one : simulateQ answers (left.check (items.filterMap takeLeft)) = (pure .pass : Id _) := by
    apply first answers
    intro x inside
    obtain ⟨item, member, came⟩ := List.mem_filterMap.mp inside
    obtain ⟨l | r, value, pos, rfl⟩ := issued item member
    · exact ⟨l, value, pos, Option.some.inj came⟩
    · cases came
  have two : simulateQ answers (right.check (items.filterMap takeRight)) = (pure .pass : Id _) := by
    apply second answers
    intro x inside
    obtain ⟨item, member, came⟩ := List.mem_filterMap.mp inside
    obtain ⟨l | r, value, pos, rfl⟩ := issued item member
    · cases came
    · exact ⟨r, value, pos, Option.some.inj came⟩
  simp only [Rules.sum, simulateQ_bind, one, two, pure_bind]
  rfl

/-- A decomposition that exposes each player, preserves every budget and
adds the advantages. A route by itself would not constrain the error. -/
structure Split (source first second : Game) where
  firstPlayer : source.Player → first.Player
  secondPlayer : source.Player → second.Player
  firstWithin : ∀ budget player, source.within budget player →
    first.within budget (firstPlayer player)
  secondWithin : ∀ budget player, source.within budget player →
    second.within budget (secondPlayer player)
  le : ∀ player, source.advantage player ≤
    first.advantage (firstPlayer player) + second.advantage (secondPlayer player)

variable {whole one two : Game}

/-- A split as a route to its two parts, with the sum of their advantages as its error. -/
noncomputable def Split.route (split : Split whole one two) : Route whole [one, two] where
  constructions := (⟨split.firstPlayer, id, split.firstWithin⟩,
    ⟨split.secondPlayer, id, split.secondWithin⟩, ())
  error _ advantages := advantages.sum
  monotone _ _ _ related := List.Forall₂.sum_le_sum related
  bound _ player _ := by
    refine (split.le player).trans_eq ?_
    simp only [Constructions.advantages, List.sum_cons, List.sum_nil, add_zero]

/-- A split game is bounded by the sum of the bounds of its two parts. -/
theorem Split.bounded (split : Split whole one two) {f g : Budget → ENNReal}
    (a : one.bounded f) (b : two.bounded g) : whole.bounded (fun budget => f budget + g budget) :=
  fun budget player held => (split.le player).trans
    (add_le_add (a _ _ (split.firstWithin budget player held))
      (b _ _ (split.secondWithin budget player held)))

section Larger

variable {κ : Type} (larger : OracleSpec.{0, 0} κ) [prim ⊂ₒ larger]

/-- The rules over a larger primitive: the check is lifted, and an extracting holding extracts
at the log trimmed to the primitive. -/
def Rules.extend (trim : QueryLog larger → QueryLog prim) :
    Rules larger C Y I V E where
  read := left.read
  holding l :=
    match left.holding l with
    | .extracts ex => .extracts fun root log => ex root (trim log)
    | .binds => .binds
  check items := liftComp (left.check items) larger

/-- The prover over a larger primitive, with its commitments and its evidence lifted. -/
def Prover.extend (a : Prover prim C Y I E) : Prover larger C Y I E where
  Kept := a.Kept
  commit l v := liftComp (a.commit l v) larger
  present l v k pos := liftComp (a.present l v k pos) larger

/-- A prover that opens the rules opens their extension to a larger primitive. -/
theorem extend_opens (trim : QueryLog larger → QueryLog prim) {a : Prover prim C Y I E}
    (opens : Opens left a) : Opens (left.extend larger trim) (a.extend larger) := by
  intro answers items issued
  simp only [Rules.extend, simulateQ_liftComp_restrict]
  apply opens (restrictAnswers answers)
  intro x inside
  obtain ⟨l, value, pos, rfl⟩ := issued x inside
  exact ⟨l, value, pos, by
    simp only [honestAssertion, Prover.save, Prover.extend, Rules.extend,
      simulateQ_liftComp_restrict]⟩

end Larger

section Separate

variable {κ : Type} {other : OracleSpec.{0, 0} κ}
  (second : Rules other D Z J W F)
  [DecidableEq κ] [∀ i, SampleableType (other.Range i)]

/-- The rules of two kinds of labels over two primitives: each is extended to the sum of the
primitives at its side of the log, and the two are summed. -/
def Rules.separate :=
  (left.extend (prim + other) leftLog).sum (second.extend (prim + other) rightLog)

/-- The counted classes of queries of the sum of two primitives: a class of either primitive
counts its queries and none of the other's. -/
def twoClasses (a : List (Key × (ι → Bool))) (b : List (Key × (κ → Bool))) :
    List (Key × (ι ⊕ κ → Bool)) :=
  (a.map fun e => (e.1, Sum.elim e.2 (fun _ => false))) ++
    (b.map fun e => (e.1, Sum.elim (fun _ => false) e.2))

end Separate

end

end Demonstrandum.Opening
