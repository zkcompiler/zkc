module

public import Demonstrandum.Theory.Provider.Complete
public import DemonstrandumTests.Theory.Provider

/-!
The completeness of a compiled interaction, at the point shape of the provider tests: one oracle
message of four bits, a coin that names a position, and a decision that accepts where the bit
there is the claim. Its prover at payloads says the vector all of whose bits are the claim, so it
has a record of perfect completeness (`pointComplete`). At the hash provider, which opens, the
compiled prover passes against every chooser (`point_passes`): one oracle message has distinct
handles at every answer of the hash, and the decision asks one query, within the bound of one. At
a chooser and the hash of the tests the run is evaluated: the compiled prover says the commitment
of the vector, the coin is drawn, and it opens the vector, which the compiled decision accepts.

The controls, one for each hypothesis. Past the bound: at the positions provider with the bound
zero the decision's one query is over the bound, and the compiled run of the same prover is
rejected, since the opening phase opens no position and the query is a refusal. Two payloads at
one handle: at an interaction of two oracle messages whose decision reads the second, a hash that
answers every vector alike gives the two payloads one handle, and the compiled run is rejected,
since the check answers the second handle from the first payload, while the run at payloads
accepts.
-/

namespace DemonstrandumTests.Theory.Provider.Complete

open Demonstrandum OracleSpec OracleComp
open DemonstrandumTests.Theory.Provider

@[expose] public section

/-- The payloads of the point shape: a vector at its one label. -/
abbrev Payloads : Unit → Type := fun _ => Vec

/-- The prover of the point shape at payloads: the vector all of whose bits are the claim. -/
def pointSays (Plain : Type) (claim : Bool) :
    Path (Heard Plain Unit (Provider.Unsalted Payloads)) Unit Positions →
      Option (Heard Plain Unit (Provider.Unsalted Payloads)) :=
  fun _ => some (.oracle () ((), fun _ => claim))

/-- Where the interaction at payloads of the point shape ends, it has heard one vector and a
position. -/
theorem point_reaches (Plain : Type) (claim : Bool)
    (path : Path (Heard Plain Unit (Provider.Unsalted Payloads)) Unit Positions)
    (transcript : (Nat × Fin 4) × Handles Unit (Provider.Unsalted Payloads))
    (reached : (((point Plain).over (Provider.Unsalted Payloads)).hearing claim).advance path =
      some (.done transcript)) :
    ∃ vector position, transcript = ((0, position), [⟨(), ((), vector)⟩]) := by
  rcases path with _ | ⟨(_ | ⟨⟨⟩, ⟨⟨⟩, vector⟩⟩) | ⟨⟨⟩, _⟩,
      _ | ⟨(_ | _) | ⟨⟨⟩, position⟩, _ | _⟩⟩ <;>
    simp [NamedInteraction.over, point, Hearing.positioned, Hearing.advance, Heard.named,
      Heard.handles] at reached
  exact ⟨vector, position, reached.symm⟩

/-- The point shape at payloads is complete with no error: the vector all of whose bits are the
claim has the claim at every position. -/
noncomputable def pointComplete :
    Complete ((point Vec).ideal (fun _ => Unit) (hashProvider Unit (Coin := Positions)).read)
      (fun _ _ => ()) (fun _ (_ : Unit) => True) (fun _ (_ : Unit) => True) 0 where
  speak claim _ := pointSays Vec claim
  carry _ _ _ := some ()
  fails claim _ _ := by
    refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun ended inside failed => failed ?_)
    simp only [NamedInteraction.ideal, AskingInteraction.answered, NamedInteraction.over, point,
      Hearing.positioned, Hearing.honest, pointSays, Heard.named, Heard.handles] at inside
    simp at inside
    obtain ⟨position, rfl⟩ := inside
    refine ⟨?_, (), rfl, trivial⟩
    cases claim <;> fin_cases position <;> rfl

/-- **The compiled prover of the point shape passes at the hash provider**, against every chooser
of coins and every answer of the hash: one oracle message, one query within the bound of one. -/
theorem point_passes (answers : QueryImpl HashSpec Id) (claim : Bool)
    (choose : Path (Heard Vec Unit fun _ => Digest) Unit Positions →
      (type : Unit) → Positions type) :
    (((hashProvider Unit).compile (fun _ => 1) (point Vec)).answered answers).passes
      (fun _ _ => ()) (fun _ (_ : Unit) => True)
      ((point Vec).carried (pointSays Vec claim) (fun _ => some ()) claim) claim
      ((((hashProvider Unit).compile (fun _ => 1) (point Vec)).hearing claim).spokenPath
        ((hashProvider Unit).speaker answers (fun _ => 1) (point Vec) (pointSays Vec claim) claim)
        choose []) :=
  Provider.compile_spoken_passes (hashProvider Unit) (hashProvider_opens Unit) answers (fun _ => 1)
    (point Vec) (output := fun _ _ => ()) pointComplete (claim := claim) (witness := ()) trivial
    (fun path transcript _ reached => by
      obtain ⟨vector, position, rfl⟩ := point_reaches Vec claim path transcript reached
      simp [Provider.payloadsOf])
    (fun path transcript _ reached => by
      obtain ⟨vector, position, rfl⟩ := point_reaches Vec claim path transcript reached
      intro ⟨⟩
      clear reached
      revert vector position
      cases claim <;> decide)
    choose

/-- The vector all of whose bits are false. -/
def falses : Vec := fun _ => false

-- The run at the hash of the tests and a chooser of the position two, evaluated: the
-- commitment of the vector heard as its handle, the coin, and the vector opened.
example : ((((hashProvider Unit).compile (fun _ => 1) (point Vec)).hearing false).spokenPath
    ((hashProvider Unit).speaker packing (fun _ => 1) (point Vec) (pointSays Vec false) false)
    (fun _ _ => 2) []).map (fun ended =>
      (ended.2 : ((Nat × Fin 4) × Handles Unit fun _ => Digest) × List Vec)) =
      some (((0, 2), [⟨(), pack falses⟩]), [falses]) := by
  decide +kernel

-- The compiled decision accepts that transcript.
example : (((hashProvider Unit).compile (fun _ => 1) (point Vec)).answered packing).accepts false
    (((0, 2), [⟨(), pack falses⟩]), [falses]) () := rfl

/-! ## Past the bound -/

-- At the positions provider with the bound zero, the decision's one query is over the bound.
example : ((positionsProvider.askedAt (point (Fin 4 × Bool)) false
    ((0, 2), [⟨(), ((), falses)⟩])).countP fun query => decide (query.1.1 = ())) = 1 := by
  decide

-- The compiled run of the same prover opens no position, and the compiled decision refuses the
-- query: rejected.
example : ((positionsProvider.compile (fun _ => 0) (point (Fin 4 × Bool))).hearing false).spokenPath
    (positionsProvider.speaker pairing (fun _ => 0) (point (Fin 4 × Bool))
      (pointSays (Fin 4 × Bool) false) false) (fun _ _ => 2) [] =
      some ([.heard (.oracle () ![0, 2, 4, 6]), .coin () 2],
        (((0, 2), [⟨(), ![0, 2, 4, 6]⟩]), [[]])) := rfl

example : ¬ ((positionsProvider.compile (fun _ => 0) (point (Fin 4 × Bool))).answered
    pairing).accepts false (((0, 2), [⟨(), ![0, 2, 4, 6]⟩]), [[]]) () := by
  show ¬ (none : Option Unit) = some ()
  decide

/-! ## Two payloads at one handle -/

/-- Two oracle messages of four bits and a coin that names a position; the decision asks the bit
of the second at the position and accepts where it is the claim. -/
def twice : NamedInteraction Vec Unit Unit Positions (fun _ => Fin 4) (fun _ => Bool) Bool
    (Nat × Fin 4) Unit where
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
the claim. -/
def twiceSays (claim : Bool) :
    Path (Heard Vec Unit (Provider.Unsalted Payloads)) Unit Positions →
      Option (Heard Vec Unit (Provider.Unsalted Payloads))
  | [] => some (.oracle () ((), fun _ => !claim))
  | _ => some (.oracle () ((), fun _ => claim))

/-- A hash that answers every vector alike. -/
def flat : QueryImpl HashSpec Id := ⟨fun _ => 0⟩

/-- The vector all of whose bits are true. -/
def trues : Vec := fun _ => true

-- At payloads, the run of the prover is accepted.
example : ((twice.over (Provider.Unsalted Payloads)).hearing true).spokenPath (twiceSays true)
    (fun _ _ => 2) [] =
      some ([.heard (.oracle () ((), falses)), .heard (.oracle () ((), trues)), .coin () 2],
        ((1, 2), [⟨(), ((), falses)⟩, ⟨(), ((), trues)⟩])) := rfl

example : (twice.ideal (fun _ => Unit) (hashProvider Unit (Coin := Positions)).read).accepts true
    ((1, 2), [⟨(), ((), falses)⟩, ⟨(), ((), trues)⟩]) () := rfl

-- Under the flat hash, the two payloads have one handle.
example : (hashProvider Unit (Coin := Positions)).handleOf flat ⟨(), falses⟩ =
    (hashProvider Unit (Coin := Positions)).handleOf flat ⟨(), trues⟩ ∧ falses ≠ trues := by
  decide

-- The compiled run: both commitments are the same digest, and the check answers the second
-- handle from the first vector, whose bit is not the claim: rejected.
example : ((((hashProvider Unit).compile (fun _ => 1) twice).hearing true).spokenPath
    ((hashProvider Unit).speaker flat (fun _ => 1) twice (twiceSays true) true) (fun _ _ => 2)
    []).map (fun ended => (ended.2 : ((Nat × Fin 4) × Handles Unit fun _ => Digest) × List Vec)) =
      some (((1, 2), [⟨(), 0⟩, ⟨(), 0⟩]), [falses, trues]) := by
  decide +kernel

example : ¬ (((hashProvider Unit).compile (fun _ => 1) twice).answered flat).accepts true
    (((1, 2), [⟨(), 0⟩, ⟨(), 0⟩]), [falses, trues]) () := by
  show ¬ (none : Option Unit) = some ()
  decide

end

end DemonstrandumTests.Theory.Provider.Complete
