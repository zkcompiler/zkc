module

public import Quod.Description.Blocks
public import QuodLibrary.Transport.Datum
public import QuodSchemes.Record

/-!
# What the choices of a record over the line give

The bytes of a slot and the class of the queries (`slotOf`, `queriesOf`), and the number of blocks
of coins that the last protocol draws at static naturals (`blocks`). Definitions alone, so a
published statement can name them.
-/

namespace QuodSchemes.OverLine

open Quod.Datum QuodLibrary.Transport

@[expose] public section

/-- The bytes of a slot that choices over the line give: the one number of the transport. -/
def slotOf (choices : DeploymentChoices) : Nat :=
  match choices.carrier with
  | .line _ transport => transport.arguments.headD 0
  | _ => 0

/-- The class of the queries of the hash of the line, under the key of the transport's use. -/
def queriesOf (choices : DeploymentChoices) : Key :=
  match choices.carrier with
  | .line _ transport => transport.key.counted hashClass
  | _ => hashClass

/-- The number of blocks of coins that the last protocol of a record draws at static naturals; zero
where it does not stand at them. -/
def blocks (text : Scheme) (naturals : List Nat) : Nat :=
  ((text.stages.getLast?.bind fun stage =>
    stage.tally blockTally naturals (0, false)).map blocksOf).getD 0

end

end QuodSchemes.OverLine
