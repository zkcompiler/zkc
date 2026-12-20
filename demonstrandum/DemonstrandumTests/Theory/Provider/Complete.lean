module

public import Demonstrandum.Theory.Provider.Complete
public import DemonstrandumTests.Theory.Provider
public import DemonstrandumTests.Theory.Provider.Tree
import DemonstrandumTests.Support.KernelRfl

/-!
The completeness of a compiled interaction, at the point shape of the provider tests: one oracle
message of four bits, a coin that names a position, and a decision that accepts where the bit
there is the claim. Its prover at payloads is a program: it says the vector all of whose bits
are the claim, awaits the position and returns the view (`pointSpeaks`). At the hash provider,
which opens, the compiled prover passes against every chooser and every answer of the hash
(`point_passes`): the transcript of the prover's run compiles (`point_compiles`), since the
decision asks one query, within the bound of one. At a chooser and the hash of the tests the run
is evaluated: the compiled prover commits the vector by asking the hash and says the commitment,
awaits the coin, and says the vector, which the compiled decision accepts.

The controls, one for each condition. The view returned: a prover that says the same path and
returns a view at another position has the compiled prover open that position, at the positions
provider, and the compiled decision's query is a refusal. Past the bound: at the positions
provider with the bound zero the decision's one query is over the bound, and the compiled run of
the same prover is rejected, since the opening phase opens no position.

Two payloads at one handle. At an interaction of two oracle messages whose decision reads the
second (`twice`), the prover says two different vectors. Its transcript compiles whatever the
commitments are (`twice_compiles`, `twice_tree_compiles`), so the compiled prover passes against
every chooser and every answer of the hash, at the hash provider (`twice_passes`) and at the tree
provider (`twice_tree_passes`). Under a hash that answers every query alike the two vectors have
one handle, and there the compiled run is evaluated and accepted: the check answers each name
from what was opened at it, so the second name is answered as the second vector reads.
-/

namespace DemonstrandumTests.Theory.Provider.Complete

open Demonstrandum OracleSpec OracleComp
open DemonstrandumTests.Theory.Provider

@[expose] public section

/-- The payloads of the point shape: a vector at its one label. -/
abbrev Payloads : Unit → Type := fun _ => Vec

/-- No own operation is answered: the provers of the tests have none. -/
def nothing : QueryImpl []ₒ Option := ⟨fun asked => asked.elim⟩

/-- The prover of the point shape at payloads: it says the vector all of whose bits are the
claim, awaits the position, and returns the view. -/
def pointSpeaks (Plain : Type) (claim : Bool) :
    Speaking []ₒ (Heard Plain Unit (Provider.Unsalted Payloads)) Positions (Nat × Fin 4) :=
  Speaking.say (.oracle () ((), fun _ => claim)) >>= fun _ =>
    Speaking.await () >>= fun position => pure (0, position)

/-- The run of the prover of the point shape: the vector, the coin drawn, and the view. -/
theorem pointSpeaks_said (Plain : Type) (claim : Bool)
    (draw : Path (Heard Plain Unit (Provider.Unsalted Payloads)) Unit Positions →
      (type : Unit) → Positions type) :
    Speaking.said nothing (fun path type => some (draw path type)) (pointSpeaks Plain claim) [] =
      some ((0, draw [.heard (.oracle () ((), fun _ => claim))] ()),
        [.heard (.oracle () ((), fun _ => claim)),
          .coin () (draw [.heard (.oracle () ((), fun _ => claim))] ())]) := by
  rw [pointSpeaks, Speaking.say, Speaking.said_say, Speaking.await, Speaking.said_coin]
  rfl

/-- **The transcript of the point shape compiles at the hash provider**: the view is the
transcript's, the bit at every position of the vector is the claim, and the decision asks one
query, within the bound of one. -/
theorem point_compiles (claim : Bool) (position : Fin 4) :
    (hashProvider Unit (Coin := Positions)).Compiles (fun _ => 1) (point Vec) claim
      ((0, position), [⟨(), ((), fun _ => claim)⟩]) (0, position) := by
  refine ⟨rfl, ⟨(), ?_⟩, ?_⟩
  · cases claim <;> fin_cases position <;> rfl
  · intro ⟨⟩
    revert position
    cases claim <;> decide

/-- **The compiled prover of the point shape passes at the hash provider**, against every chooser
of coins and every answer of the hash. -/
theorem point_passes (answers : QueryImpl HashSpec Id) (claim : Bool)
    (choose : Path (Heard Vec Unit fun _ => Digest) Unit Positions →
      (type : Unit) → Positions type) :
    Ends (((hashProvider Unit).compile (fun _ => 1) (point Vec)).hearing claim)
      (fun transcript (_ : Unit) => ∃ output,
        (((hashProvider Unit).compile (fun _ => 1) (point Vec)).answered answers).accepts claim
          transcript output)
      (Speaking.said (nothing + answering answers) (fun path type => some (choose path type))
        ((hashProvider Unit).speaking (fun _ => 1) (point Vec) (pointSpeaks Vec claim) claim)
        []) := by
  refine Provider.speaking_ends (hashProvider Unit) (hashProvider_opens Unit) answers (fun _ => 1)
    (point Vec) (pointSpeaks Vec claim) nothing claim choose ?_
  rw [pointSpeaks_said]
  exact Ends.some_iff.mpr ⟨_, rfl, point_compiles claim _⟩

/-- The vector all of whose bits are false. -/
def falses : Vec := fun _ => false

-- The run at the hash of the tests and a chooser of the position two, evaluated: the
-- commitment of the vector, the coin, and the vector said as plain.
example : Speaking.said (nothing + answering packing) (fun _ _ => some 2)
    ((hashProvider Unit).speaking (fun _ => 1) (point Vec) (pointSpeaks Vec false) false) [] =
      some ((), [.heard (.oracle () (pack falses)), .coin () 2, .heard (.plain falses)]) := rfl

-- The compiled hearing ends along that path, and the compiled decision accepts the transcript.
example : (((hashProvider Unit).compile (fun _ => 1) (point Vec)).hearing false).advance
    [.heard (.oracle () (pack falses)), .coin () 2, .heard (.plain falses)] =
      some (.done (((0, 2), [⟨(), pack falses⟩]), [falses])) := by
  simp [Provider.compile, NamedInteraction.over, Hearing.positioned, Hearing.bind, Hearing.advance,
    Heard.named, Heard.handles, Hearing.reading, plainOnly, Hearing.map, hearList_succ,
    hearList_zero, point, hashProvider]

example : (((hashProvider Unit).compile (fun _ => 1) (point Vec)).answered packing).accepts false
    (((0, 2), [⟨(), pack falses⟩]), [falses]) () := rfl

/-! ## The view returned is not the transcript's -/

/-- A prover that says what the prover of the point shape says and returns a view at the next
position. -/
def pointShifts (Plain : Type) (claim : Bool) :
    Speaking []ₒ (Heard Plain Unit (Provider.Unsalted Payloads)) Positions (Nat × Fin 4) :=
  Speaking.say (.oracle () ((), fun _ => claim)) >>= fun _ =>
    Speaking.await () >>= fun position => pure (0, position + 1)

-- Its path at payloads is the path of the prover of the point shape, at which the ideal
-- decision accepts.
example : (Speaking.said nothing (fun _ _ => some 2) (pointShifts (Fin 4 × Bool) false) []).map
    (·.2) = (Speaking.said nothing (fun _ _ => some 2) (pointSpeaks (Fin 4 × Bool) false) []).map
      (·.2) := rfl

-- At the positions provider, the compiled prover opens the position of the view returned, and
-- the compiled decision's query at the position of the coin is a refusal: rejected.
example : Speaking.said (nothing + answering pairing) (fun _ _ => some 2)
    (positionsProvider.speaking (fun _ => 1) (point (Fin 4 × Bool))
      (pointShifts (Fin 4 × Bool) false) false) [] =
      some ((), [.heard (.oracle () ![0, 2, 4, 6]), .coin () 2, .heard (.plain (3, false))]) :=
  rfl

example : ((positionsProvider.compile (fun _ => 1) (point (Fin 4 × Bool))).hearing false).advance
    [.heard (.oracle () ![0, 2, 4, 6]), .coin () 2, .heard (.plain (3, false))] =
      some (.done (((0, 2), [⟨(), ![0, 2, 4, 6]⟩]), [[(3, false)]])) := by
  simp [Provider.compile, NamedInteraction.over, Hearing.positioned, Hearing.bind, Hearing.advance,
    Heard.named, Heard.handles, Hearing.reading, plainOnly, Hearing.map, hearList_succ,
    hearList_zero, point, positionsProvider, hearEach]

example : ¬ ((positionsProvider.compile (fun _ => 1) (point (Fin 4 × Bool))).answered
    pairing).accepts false (((0, 2), [⟨(), ![0, 2, 4, 6]⟩]), [[(3, false)]]) () := by
  show ¬ (none : Option Unit) = some ()
  decide

-- The prover of the point shape opens the position of the coin there, and is accepted.
example : Speaking.said (nothing + answering pairing) (fun _ _ => some 2)
    (positionsProvider.speaking (fun _ => 1) (point (Fin 4 × Bool))
      (pointSpeaks (Fin 4 × Bool) false) false) [] =
      some ((), [.heard (.oracle () ![0, 2, 4, 6]), .coin () 2, .heard (.plain (2, false))]) :=
  rfl

example : ((positionsProvider.compile (fun _ => 1) (point (Fin 4 × Bool))).answered
    pairing).accepts false (((0, 2), [⟨(), ![0, 2, 4, 6]⟩]), [[(2, false)]]) () := by
  show (some () : Option Unit) = some ()
  rfl

/-! ## Past the bound -/

-- At the positions provider with the bound zero, the decision's one query is over the bound.
example : ((positionsProvider.askedAt (point (Fin 4 × Bool)) false
    ((0, 2), [⟨(), ((), falses)⟩])).countP fun query => decide (query.1 = ())) = 1 := by
  decide

-- The compiled run of the same prover opens no position, and the compiled decision refuses the
-- query: rejected.
example : Speaking.said (nothing + answering pairing) (fun _ _ => some 2)
    (positionsProvider.speaking (fun _ => 0) (point (Fin 4 × Bool))
      (pointSpeaks (Fin 4 × Bool) false) false) [] =
      some ((), [.heard (.oracle () ![0, 2, 4, 6]), .coin () 2]) := rfl

example : ((positionsProvider.compile (fun _ => 0) (point (Fin 4 × Bool))).hearing false).advance
    [.heard (.oracle () ![0, 2, 4, 6]), .coin () 2] =
      some (.done (((0, 2), [⟨(), ![0, 2, 4, 6]⟩]), [[]])) := rfl

example : ¬ ((positionsProvider.compile (fun _ => 0) (point (Fin 4 × Bool))).answered
    pairing).accepts false (((0, 2), [⟨(), ![0, 2, 4, 6]⟩]), [[]]) () := by
  show ¬ (none : Option Unit) = some ()
  decide

/-! ## Two payloads at one handle -/

/-- Two oracle messages of four bits and a coin that names a position; the decision asks the bit
of the second at the position and accepts where it is the claim. -/
def twice (Plain : Type) : NamedInteraction Plain Unit Unit Positions (fun _ => Fin 4)
    (fun _ => Bool) Bool (Nat × Fin 4) Unit where
  hearing := fun _ => .hear fun
    | .oracle () _ => .hear fun
      | .oracle () name => .coin () fun position => .done (name, position)
      | .plain _ => .reject
    | .plain _ => .reject
  decision := fun claim view => do
    let bit ← OptionT.lift (liftM ((Queries Unit (Name Unit) (fun _ => Fin 4)
      fun _ => Bool).query ⟨(), view.1, view.2⟩))
    if bit = claim then pure () else failure

/-- The prover of `twice` at payloads: first the vector of the negated claim, then the vector of
the claim; it awaits the position and returns the view, which names the second. -/
def twiceSpeaks (Plain : Type) (claim : Bool) :
    Speaking []ₒ (Heard Plain Unit (Provider.Unsalted Payloads)) Positions (Nat × Fin 4) :=
  Speaking.say (.oracle () ((), fun _ => !claim)) >>= fun _ =>
    Speaking.say (.oracle () ((), fun _ => claim)) >>= fun _ =>
      Speaking.await () >>= fun position => pure (1, position)

/-- The run of the prover of `twice`: the two vectors, the coin drawn, and the view. -/
theorem twiceSpeaks_said (Plain : Type) (claim : Bool)
    (draw : Path (Heard Plain Unit (Provider.Unsalted Payloads)) Unit Positions →
      (type : Unit) → Positions type) :
    Speaking.said nothing (fun path type => some (draw path type)) (twiceSpeaks Plain claim) [] =
      some ((1, draw [.heard (.oracle () ((), fun _ => !claim)),
          .heard (.oracle () ((), fun _ => claim))] ()),
        [.heard (.oracle () ((), fun _ => !claim)), .heard (.oracle () ((), fun _ => claim)),
          .coin () (draw [.heard (.oracle () ((), fun _ => !claim)),
            .heard (.oracle () ((), fun _ => claim))] ())]) := by
  rw [twiceSpeaks, Speaking.say, Speaking.said_say, Speaking.say, Speaking.said_say,
    Speaking.await, Speaking.said_coin]
  rfl

/-- **The transcript of `twice` compiles at the hash provider**: the view is the transcript's,
the bit of the second vector at every position is the claim, and the decision asks one query,
within the bound of one. Nothing is asked of the commitments of the two vectors. -/
theorem twice_compiles (claim : Bool) (position : Fin 4) :
    (hashProvider Unit (Coin := Positions)).Compiles (fun _ => 1) (twice Vec) claim
      ((1, position), [⟨(), ((), fun _ => !claim)⟩, ⟨(), ((), fun _ => claim)⟩]) (1, position) := by
  refine ⟨rfl, ⟨(), ?_⟩, ?_⟩
  · cases claim <;> fin_cases position <;> rfl
  · intro ⟨⟩
    revert position
    cases claim <;> decide

/-- **The compiled prover of `twice` passes at the hash provider**, against every chooser of
coins and every answer of the hash, the answers under which the two vectors have one digest
among them. -/
theorem twice_passes (answers : QueryImpl HashSpec Id) (claim : Bool)
    (choose : Path (Heard Vec Unit fun _ => Digest) Unit Positions →
      (type : Unit) → Positions type) :
    Ends (((hashProvider Unit).compile (fun _ => 1) (twice Vec)).hearing claim)
      (fun transcript (_ : Unit) => ∃ output,
        (((hashProvider Unit).compile (fun _ => 1) (twice Vec)).answered answers).accepts claim
          transcript output)
      (Speaking.said (nothing + answering answers) (fun path type => some (choose path type))
        ((hashProvider Unit).speaking (fun _ => 1) (twice Vec) (twiceSpeaks Vec claim) claim)
        []) := by
  refine Provider.speaking_ends (hashProvider Unit) (hashProvider_opens Unit) answers (fun _ => 1)
    (twice Vec) (twiceSpeaks Vec claim) nothing claim choose ?_
  rw [twiceSpeaks_said]
  exact Ends.some_iff.mpr ⟨_, rfl, twice_compiles claim _⟩

/-- The vector all of whose bits are true. -/
def trues : Vec := fun _ => true

-- At payloads, the run of the prover ends the interaction, with the view of the transcript,
-- and is accepted.
example : Speaking.said nothing (fun _ _ => some 2) (twiceSpeaks Vec true) [] =
    some ((1, 2), [.heard (.oracle () ((), falses)), .heard (.oracle () ((), trues)),
      .coin () 2]) := rfl

example : (((twice Vec).over (Provider.Unsalted Payloads)).hearing true).advance
    [.heard (.oracle () ((), falses)), .heard (.oracle () ((), trues)), .coin () 2] =
      some (.done ((1, 2), [⟨(), ((), falses)⟩, ⟨(), ((), trues)⟩])) := rfl

example : ((twice Vec).ideal (fun _ => Unit) (hashProvider Unit (Coin := Positions)).read).accepts
    true ((1, 2), [⟨(), ((), falses)⟩, ⟨(), ((), trues)⟩]) () := rfl

-- Under the hash that answers every vector alike, the two payloads have one handle.
example : (hashProvider Unit (Coin := Positions)).handleOf alike ⟨(), falses⟩ =
    (hashProvider Unit (Coin := Positions)).handleOf alike ⟨(), trues⟩ ∧ falses ≠ trues := by
  decide

-- The compiled run there, evaluated: both commitments are the same digest, then the coin and
-- the two vectors.
example : Speaking.said (nothing + answering alike) (fun _ _ => some 2)
    ((hashProvider Unit).speaking (fun _ => 1) (twice Vec) (twiceSpeaks Vec true) true) [] =
      some ((), [.heard (.oracle () 0), .heard (.oracle () 0), .coin () 2,
        .heard (.plain falses), .heard (.plain trues)]) := rfl

example : (((hashProvider Unit).compile (fun _ => 1) (twice Vec)).hearing true).advance
    [.heard (.oracle () 0), .heard (.oracle () 0), .coin () 2, .heard (.plain falses),
      .heard (.plain trues)] = some (.done (((1, 2), [⟨(), 0⟩, ⟨(), 0⟩]), [falses, trues])) := by
  simp [Provider.compile, NamedInteraction.over, Hearing.positioned, Hearing.bind, Hearing.advance,
    Heard.named, Heard.handles, Hearing.reading, plainOnly, Hearing.map, hearList_succ,
    hearList_zero, twice, hashProvider]

-- The check answers the second name from the second vector, whose bit is the claim: accepted.
example : (((hashProvider Unit).compile (fun _ => 1) (twice Vec)).answered alike).accepts true
    (((1, 2), [⟨(), 0⟩, ⟨(), 0⟩]), [falses, trues]) () := rfl

/-! ## Two payloads at one root of the tree provider -/

/-- A hash of the trees of the tests that answers every query alike. -/
def constant : QueryImpl Tree.TreeSpec Id := ⟨fun _ => 0⟩

/-- **The transcript of `twice` compiles at the tree provider**, as at the hash provider: nothing
is asked of the roots of the two vectors. -/
theorem twice_tree_compiles (claim : Bool) (position : Fin 4) :
    (Tree.treeProvider Unit (Coin := Positions)).Compiles (fun _ => 1) (twice Tree.Opening)
      claim ((1, position), [⟨(), ((), fun _ => !claim)⟩, ⟨(), ((), fun _ => claim)⟩])
      (1, position) := by
  refine ⟨rfl, ⟨(), ?_⟩, ?_⟩
  · cases claim <;> fin_cases position <;> rfl
  · intro ⟨⟩
    revert position
    cases claim <;> decide

/-- **The compiled prover of `twice` passes at the tree provider**, against every chooser of
coins and every answer of the hash, the answers under which the two vectors have one root among
them. -/
theorem twice_tree_passes (answers : QueryImpl Tree.TreeSpec Id) (claim : Bool)
    (choose : Path (Heard Tree.Opening Unit fun _ => Digest) Unit Positions →
      (type : Unit) → Positions type) :
    Ends (((Tree.treeProvider Unit).compile (fun _ => 1) (twice Tree.Opening)).hearing claim)
      (fun transcript (_ : Unit) => ∃ output,
        (((Tree.treeProvider Unit).compile (fun _ => 1) (twice Tree.Opening)).answered
          answers).accepts claim transcript output)
      (Speaking.said (nothing + answering answers) (fun path type => some (choose path type))
        ((Tree.treeProvider Unit).speaking (fun _ => 1) (twice Tree.Opening)
          (twiceSpeaks Tree.Opening claim) claim) []) := by
  refine Provider.speaking_ends (Tree.treeProvider Unit) (Tree.treeProvider_opens Unit) answers
    (fun _ => 1) (twice Tree.Opening) (twiceSpeaks Tree.Opening claim) nothing claim choose ?_
  rw [twiceSpeaks_said]
  exact Ends.some_iff.mpr ⟨_, rfl, twice_tree_compiles claim _⟩

-- Under the hash that answers every query alike, the two vectors of `twice` differ and have one
-- root, and the compiled prover passes there.
example (claim : Bool) (position : Fin 4) :
    (Tree.treeProvider Unit (Coin := Positions)).handleOf constant ⟨(), fun _ => !claim⟩ =
        (Tree.treeProvider Unit (Coin := Positions)).handleOf constant ⟨(), fun _ => claim⟩ ∧
      (fun _ => !claim : Vec) ≠ (fun _ => claim) ∧
      Ends (((Tree.treeProvider Unit).compile (fun _ => 1) (twice Tree.Opening)).hearing claim)
        (fun transcript (_ : Unit) => ∃ output,
          (((Tree.treeProvider Unit).compile (fun _ => 1) (twice Tree.Opening)).answered
            constant).accepts claim transcript output)
        (Speaking.said (nothing + answering constant) (fun _ _ => some position)
          ((Tree.treeProvider Unit).speaking (fun _ => 1) (twice Tree.Opening)
            (twiceSpeaks Tree.Opening claim) claim) []) :=
  ⟨by cases claim <;> decide, by cases claim <;> decide,
    twice_tree_passes constant claim fun _ _ => position⟩

-- The compiled run there at the position two, evaluated: the one root twice, the coin, and an
-- opening at each name, the second at the position of the query recorded there.
example : Speaking.said (nothing + answering constant) (fun _ _ => some 2)
    ((Tree.treeProvider Unit).speaking (fun _ => 1) (twice Tree.Opening)
      (twiceSpeaks Tree.Opening true) true) [] =
      some ((), [.heard (.oracle () 0), .heard (.oracle () 0), .coin () 2,
        .heard (.plain ⟨0, false, [0, 0]⟩), .heard (.plain ⟨2, true, [0, 0]⟩)]) := by
  kernel_rfl

example : (((Tree.treeProvider Unit).compile (fun _ => 1) (twice Tree.Opening)).hearing
    true).advance [.heard (.oracle () 0), .heard (.oracle () 0), .coin () 2,
      .heard (.plain ⟨0, false, [0, 0]⟩), .heard (.plain ⟨2, true, [0, 0]⟩)] =
      some (.done (((1, 2), [⟨(), 0⟩, ⟨(), 0⟩]),
        [[⟨0, false, [0, 0]⟩], [⟨2, true, [0, 0]⟩]])) := by
  kernel_rfl

-- The compiled decision accepts the transcript of that run.
example : (((Tree.treeProvider Unit).compile (fun _ => 1) (twice Tree.Opening)).answered
    constant).accepts true (((1, 2), [⟨(), 0⟩, ⟨(), 0⟩]),
      [[⟨0, false, [0, 0]⟩], [⟨2, true, [0, 0]⟩]]) () := rfl

end

end DemonstrandumTests.Theory.Provider.Complete
