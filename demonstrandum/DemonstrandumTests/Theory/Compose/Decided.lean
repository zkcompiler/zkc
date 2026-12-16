module

public import Demonstrandum.Theory.Compose.Decided
public import DemonstrandumTests.Theory.Compose.Inside

/-!
Records of an interaction whose acceptance settles the relation, at a check of the claim.

The check draws a bit and accepts, with its claim as output, only a true claim: its export from
the implication has no error, though it draws a coin. The decision that hears a bit, draws one
and accepts every output has no such implication: at a false claim it accepts a true output.
-/

namespace DemonstrandumTests.Theory.Compose.Decided

open Demonstrandum OracleSpec OracleComp DemonstrandumTests.Theory.Compose.Seq
  DemonstrandumTests.Theory.Compose.Inside

@[expose] public section

/-- A check that draws a bit and accepts, with its claim as output, only a true claim. -/
def drawsAndChecks : Interaction Bool Unit Bit Bool Bool Bool where
  hearing _ := .coin () fun drawn => .done drawn
  accepts claim _ result := claim = true ∧ result = claim

-- `Backward.pulled_along`: the pulled maps keep the candidate along a path.
example (before segment : Path Bool Unit Bit) :
    (Backward.pulled (Message := Bool) (CoinType := Unit) (Coin := Bit)
      fun (_ : Bool) (_ : Bool) (witness : Unit) => witness).along true before segment () =
      some () :=
  Backward.pulled_along _ true before segment ()

/-- **Instance of `Export.ofAccepts`**: the check's acceptance gives its claim, so its export
has no error at any position, its coin included. -/
noncomputable def checkExport : Export drawsAndChecks holdsTrue holdsTrue :=
  Export.ofAccepts (fun _ _ witness => witness) fun _ _ _ _ _ _ accepted _ => accepted.1

example (claim : Bool) (path : Path Bool Unit Bit) : checkExport.error claim path = 0 := rfl

-- The extractor of the export takes the output's witness back to the claim's.
example : checkExport.back.extract true [.coin () false] true () = some () := rfl

/-- **Control of `Export.ofAccepts`**: the decision that accepts every output has no
implication from an accepted output to its claim, at any pull; it has no record of soundness at
the error one half either (`acceptsAll_no_record`). -/
theorem acceptsAll_not_settled (pull : Bool → Bool → Unit → Unit) :
    ¬ ∀ claim path transcript output witness,
      (acceptsAll.hearing claim).advance path = some (.done transcript) →
      acceptsAll.accepts claim transcript output → holdsTrue output witness →
        holdsTrue claim (pull claim output witness) := by
  intro settles
  exact Bool.noConfusion
    (settles false [.heard true, .coin () true] (true, true) true () rfl trivial rfl)

end

end DemonstrandumTests.Theory.Compose.Decided
