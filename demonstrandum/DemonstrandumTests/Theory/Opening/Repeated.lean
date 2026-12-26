module

public import DemonstrandumTests.Theory.Opening.AcceptingRun
public import Demonstrandum.Theory.Opening.Acceptance

/-!
# Repeated openings at one tree position, and rules over two primitives

The rules of a hash tree of one bit at depth zero (`Repeated.policy`), under a hash function
with a single digest (`Repeated.functions`), and an interaction that hears one commitment and
asks its one position twice (`Repeated.names`). The compiled hearing, at the commitment and two
plain replies, ends at a transcript with two occurrences (`Repeated.read_twice`), and the
compiled decision accepts it with the two replies as its output, the second different from the
first or not (`Repeated.pass_twice`). Where the two replies differ, the check passes and the
occurrences break the rules at any table of what was seen (`Repeated.game_event`), which is a win
in the provider's game. A check of an opening whose path has one sibling too many, beside a good
opening, fails and keeps the good one (`Repeated.mixed`).

The verdict of the games at a transcript is the compiled decision's (`Rules.verdict_eq`): it says
yes at the two replies where no claim is valid (`Repeated.verdict_twice`), and no at a claim that is
valid (`Repeated.verdict_valid`) and where one path has a sibling too many
(`Repeated.verdict_mixed`).

Provers over two primitives: `Prover.separate` lifts each prover into the sum of the
primitives, the first at the left and the second at the right, and sums them, as
`Rules.separate` does for rules; its law follows from the laws of the two (`separate_opens`).
With one function for each side that answers differently (`distinct`), the one prover of a
flat bit used on both sides (`singleBit`) commits one input to two digests (`left_bit`,
`right_bit`), so each commitment uses its own side. The rules extract at the log of their own side:
of one digest, each side reads the bit that its own function was asked at (`each_log`). Under a hash
that answers both bits alike, the two openings of one commitment pass the check of the flat rules
and break them (`flat_event`).

At the folding protocol, the check of the rules is the conjunction of a test of each occurrence
(`Folding.separate_tests`, by `Separate.sum` and `Hash.separate`). The rules with the matrix and
the layers over two independent hash functions (`Folding.independent`) open with the separate
provers (`Folding.opens_independent`), and their provider's game is bounded by the losses of the
two hashes, each at its own key (`Folding.independent_bound`).
-/

namespace DemonstrandumTests.Theory.Opening

open Demonstrandum Demonstrandum.Opening Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {ι τ : Type} {prim : OracleSpec.{0, 0} ι}
  {Plain Label CoinType : Type} {Coin : CoinType → Type}
  {Position Reply Com Payload Evidence : Label → Type} {Claim View Output : Type}

namespace Repeated

/-- The positions of the one label: a single position. -/
abbrev At := fun _ : Unit => Fin 1
/-- The replies of the one label: a bit. -/
abbrev Bit := fun _ : Unit => Bool
/-- The evidence of the one label: a list of siblings with no content. -/
abbrev Siblings := fun _ : Unit => List Unit

/-- A bit as a leaf, as itself. -/
def identity : Encoding Bit Bool where
  put _ x := x
  get _ x := x
  roundtrip _ _ := rfl

/-- The layout of a tree of one leaf at depth zero. -/
abbrev singleton : Tree.Layout Unit := ⟨fun _ => 1, fun _ => 0, fun _ => le_rfl⟩

/-- The rules of the hash tree of one bit at depth zero. -/
def policy := (Tree.hash Unit identity singleton).rules

/-- The hash function with a single digest. -/
def functions : QueryImpl (TreeHash Bool Unit) Id := ⟨fun _ => ()⟩

/-- An interaction that hears one commitment and asks its one position twice, with the two
replies as its output. -/
def names : NamedInteraction (Bool × List Unit) Unit Unit (fun _ => Unit)
    At Bit Unit Unit (Bool × Bool) where
  hearing _ := .hear fun
    | .oracle () _ => .done ()
    | _ => .reject
  decision _ _ := OptionT.mk do
    let x ← liftM ((Queries Unit (Name Unit) At Bit).query ⟨(), 0, 0⟩)
    let y ← liftM ((Queries Unit (Name Unit) At Bit).query ⟨(), 0, 0⟩)
    pure (some (x, y))

/-- The format whose plain value is the reply and its siblings themselves. -/
def words : Format (Bool × List Unit) Bit Siblings := ⟨fun _ => some, fun _ => id, fun _ _ => rfl⟩

/-- The occurrence that opens the one position with the bit `x` and no siblings. -/
def assertion (x : Bool) : HashAssertion Unit At Bit Siblings := ⟨(), (), 0, x, []⟩

/-- The transcript of one commitment and the two replies `x` and `y`. -/
def transcript (x y : Bool) : Transcript (fun _ => Unit) At Bit Siblings Unit (Bool × Bool) :=
  (((), [⟨(), ()⟩]), (x, y), [assertion x, assertion y])

/-- A complete run of the compiled verifier. The second reply can differ. -/
theorem read_twice (x y : Bool) :
    ((policy.compile words names).hearing ()).advance
      [.heard (.oracle () ()), .heard (.plain (x, [])), .heard (.plain (y, []))] =
      some (.done (transcript x y)) := rfl

/-- The compiled decision accepts the transcript with both replies as its output, whether or
not they differ. -/
theorem pass_twice (x y : Bool) :
    ((policy.compile words names).answered functions).accepts () (transcript x y) (x, y) := rfl

/-- Where the two replies differ, the check passes and the occurrences break the rules at any
table of what was seen. -/
theorem game_event (seen : Seen (TreeHash Bool Unit) Unit (fun _ => Unit))
    (x y : Bool) (distinct : x ≠ y) :
    let items := [assertion x, assertion y]
    let report := (simulateQ functions (policy.check items)).run
    report = .pass ∧ policy.Broken seen (report.accepted items) := by
  refine ⟨rfl, .inl ?_⟩
  let ex := (Tree.hash Unit identity singleton).extract ()
  by_cases h : x = policy.read () (ex () (seen.logOf ⟨(), ()⟩)) 0
  · exact ⟨(), (), 0, y, [], List.mem_cons_of_mem _ List.mem_cons_self, ex, rfl,
      fun equal => distinct (h.trans equal.symm)⟩
  · exact ⟨(), (), 0, x, [], List.mem_cons_self, ex, rfl, h⟩

/-- A bad path does not erase the accepted sibling-free opening. -/
theorem mixed (x y : Bool) :
    (simulateQ functions (policy.check [⟨(), (), 0, x, [()]⟩, assertion y])).run =
      .fail [assertion y] := rfl

/-- A world of that hash function, with no state and no draw. -/
def world : QueryImpl (TreeHash Bool Unit) (StateT Unit ProbComp) := ⟨fun _ => pure ()⟩

/-- The verdict of the games of the rules (`Rules.verdict`) at the claims that are valid and a
transcript. It reads no path. -/
noncomputable abbrev verdict (valid : Unit → Prop)
    (tr : Transcript (fun _ => Unit) At Bit Siblings Unit (Bool × Bool)) :
    StateT Unit ProbComp Bool :=
  policy.verdict (Message := Unit) (CoinType := Unit) (Coin := fun _ => Unit) world valid () () []
    tr ()

/-- **The verdict of the games is the compiled decision's** (`Rules.verdict_eq`): where no claim is
valid, it says yes at the two replies, at which the decision gives an output. -/
theorem verdict_twice (x y : Bool) : verdict (fun _ => False) (transcript x y) = pure true := by
  have gives : simulateQ world ((policy.compile words names).decision () (transcript x y)).run =
      pure (some (x, y)) := rfl
  rw [verdict, policy.verdict_eq words names, gives]
  simp

/-- It says no at a claim that is valid. -/
theorem verdict_valid (x y : Bool) : verdict (fun _ => True) (transcript x y) = pure false := by
  have gives : simulateQ world ((policy.compile words names).decision () (transcript x y)).run =
      pure (some (x, y)) := rfl
  rw [verdict, policy.verdict_eq words names, gives]
  simp

/-- It says no where one path has a sibling too many, at which the decision gives no output, though
the check keeps the opening beside it (`mixed`). -/
theorem verdict_mixed (x y : Bool) :
    verdict (fun _ => False) (((), [⟨(), ()⟩]), (x, y), [⟨(), (), 0, x, [()]⟩, assertion y]) =
      pure false := by
  have gives : simulateQ world ((policy.compile words names).decision ()
      (((), [⟨(), ()⟩]), (x, y), [⟨(), (), 0, x, [()]⟩, assertion y])).run = pure none := rfl
  rw [verdict, policy.verdict_eq words names, gives]
  simp

end Repeated

section Independent

variable {L R : Type} {C Y I V E : L → Type} {D Z J W F : R → Type}
  (left : Rules prim C Y I V E) (right : Rules prim D Z J W F)
variable {κ : Type} {other : OracleSpec.{0, 0} κ} (second : Rules other D Z J W F)

/-- Select the inclusions before specializing. Even when the primitive types
coincide, one prover always targets the left and the other the right. -/
def _root_.Demonstrandum.Opening.Prover.separate
    (a : Prover prim C Y I E) (b : Prover other D Z J F) :=
  (a.extend (prim + other)).sum (b.extend (prim + other))

/-- Where each prover opens its rules, the separate provers open the separate rules. -/
theorem separate_opens {a : Prover prim C Y I E} {b : Prover other D Z J F}
    (one : Opens left a) (two : Opens second b) :
    Opens (left.separate second) (a.separate b) :=
  sum_opens _ _ (extend_opens left (prim + other) leftLog one)
    (extend_opens second (prim + other) rightLog two)

end Independent

namespace Folding

variable (Digest : Type) [DecidableEq Digest] (m n r t : Nat)

/-- The check of the folding rules passes exactly where the test of each occurrence, of the
matrix or of a layer, passes. -/
theorem separate_tests (functions : QueryImpl (family m n r Digest) Id) :
    Separate (rules Digest m n r) functions
      (sideTest
        (fun x => (simulateQ functions ((matrixHash Digest m n r).test x).run).run = some ⟨⟩)
        (fun x => (simulateQ functions ((layerHash Digest m n r).test x).run).run = some ⟨⟩)) :=
  Separate.sum functions _ _ ((matrixHash Digest m n r).separate functions)
    ((layerHash Digest m n r).separate functions)

/-- The folding rules with the matrix and the layers over two independent hash functions. -/
def independent :=
  (matrixHash Digest m n r).rules.separate (layerHash Digest m n r).rules

/-- The separate tree and flat provers open the rules over two hash functions. -/
theorem opens_independent :
    Opens (independent Digest m n r)
      ((Tree.prover Digest (columnEncoding m n r) (matrix n)).separate
        (Flat.prover Digest (layerEncoding Digest m n r))) :=
  separate_opens (matrixHash Digest m n r).rules (layerHash Digest m n r).rules
    (Tree.opens Digest (columnEncoding m n r) (matrix n))
    (Flat.opens Digest (layerEncoding Digest m n r) _)

open Quod.Datum

variable [Fintype Digest] [SampleableType Digest] (treeKey flatKey : Key)

/-- Equality of hash inputs is decidable. -/
local instance inputEq : DecidableEq (Leaf m n r ⊕ Digest × Digest) := inferInstance

/-- The provider's game of the rules over two hash functions is bounded by the losses of the
tree and of the flat hash, each at its own key. -/
theorem independent_bound :
    ((independent Digest m n r).game (tariff n r) (count r t) (work n r t)
      (family m n r Digest + family m n r Digest).randomOracle ∅
      (twoClasses (Hashed.classes _ treeKey) (Hashed.classes _ flatKey))).bounded (fun budget =>
        Hash.loss Digest treeKey 3 (count r t) (work n r t) budget +
        Hash.loss Digest flatKey 1 (count r t) (work n r t) budget) :=
  independentBound (matrixHash Digest m n r) treeKey (count r t) (work n r t)
    (layerHash Digest m n r) flatKey (Tree.sound Digest (columnEncoding m n r) (matrix n))
    (Flat.sound Digest (layerEncoding Digest m n r) _)

end Folding

/-- The two parts can send the same primitive input and obtain different
digests. This checks which inclusion each commitment actually uses. -/
def inputBit : Encoding (fun _ : Unit => Bool) Bool := ⟨fun _ => id, fun _ => id, fun _ _ => rfl⟩

/-- The flat prover of one bit, whose commitment is the hash of the bit. -/
def singleBit :
    Prover (Bool →ₒ Bool) (fun _ : Unit => Bool) (fun _ => Bool) (fun _ => Unit)
      (fun _ => Bool) :=
  Flat.prover Bool inputBit

/-- Two hash functions that answer differently: false at the left, true at the right. -/
def distinct : QueryImpl ((Bool →ₒ Bool) + (Bool →ₒ Bool)) Id :=
  ⟨fun | .inl _ => false | .inr _ => true⟩

/-- The left part commits by the left function. -/
theorem left_bit :
    (simulateQ distinct ((singleBit.separate singleBit).commit (.inl ()) true)).run.1 = false := rfl

/-- The right part commits by the right function. -/
theorem right_bit :
    (simulateQ distinct ((singleBit.separate singleBit).commit (.inr ()) true)).run.1 = true := rfl

/-- The rules of the flat hash of one bit, whose prover is `singleBit`. -/
def bitRules := (Flat.hash (Payload := fun _ : Unit => Bool) (Position := fun _ => Unit)
  (Reply := fun _ => Bool) Bool inputBit fun _ bit _ => bit).rules

/-- **The loss of a flat hash is needed** (`Hash.bounded`, at `Flat.sound`). Under a hash that
answers both bits alike, the two bits open the commitment to either, and the two openings, which the
check accepts, break the rules at any table of what was seen. -/
theorem flat_event (seen : Seen (Bool →ₒ Bool) Unit fun _ => Bool) :
    let items : List (Assertion (fun _ : Unit => Bool) (fun _ => Unit) (fun _ => Bool)
      fun _ => Bool) := [⟨(), true, (), true, true⟩, ⟨(), true, (), false, false⟩]
    let report := (simulateQ (⟨fun _ => true⟩ : QueryImpl (Bool →ₒ Bool) Id)
      (bitRules.check items)).run
    report = .pass ∧ bitRules.Broken seen (report.accepted items) := by
  refine ⟨rfl, .inl ?_⟩
  let extract :=
    (Flat.hash (Position := fun _ : Unit => Unit) Bool inputBit fun _ bit _ => bit).extract
  by_cases same : true = extract () true (seen.logOf ⟨(), true⟩)
  · exact ⟨(), true, (), false, false, List.mem_cons_of_mem _ List.mem_cons_self, extract (), rfl,
      fun other => Bool.noConfusion (same.trans other.symm)⟩
  · exact ⟨(), true, (), true, true, List.mem_cons_self, extract (), rfl, same⟩

/-- A log of two functions, asked at true and at false, with one digest. -/
def bothAsked : QueryLog ((Bool →ₒ Bool) + (Bool →ₒ Bool)) :=
  [⟨.inl true, false⟩, ⟨.inr false, false⟩]

/-- The rules over two functions extract each side at its own function's log (`Rules.extend`): of
one digest, the left side reads the bit that the left function was asked at, and the right side the
other. -/
theorem each_log :
    (∃ extract, (bitRules.separate bitRules).holding (.inl ()) = .extracts extract ∧
      extract false bothAsked = true) ∧
    ∃ extract, (bitRules.separate bitRules).holding (.inr ()) = .extracts extract ∧
      extract false bothAsked = false :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

end

end DemonstrandumTests.Theory.Opening
