module

public import QuodSchemesTests.Support.Deployments
public import QuodLibraryTests.Transport.Opening.InHandReads

/-! The entry routes of the verifier in hand at the two one-stage schemes. At the scheme at the tree
and at the scheme at the payload in the clear, the verifier in hand has the entry route to the
game over wire messages that the provider's transfer starts from (`inHandTree`, `inHandClear`):
its premise is the comparison of the verifier in hand with the line of wire messages
(`Tree.inHand_reads`, `Clear.inHand_reads`). The routes end where `treeRoute` and `clearRoute` end,
so what follows them follows these. -/

@[expose] public section

namespace QuodSchemesTests.Specialized

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp
open QuodLibraryTests.Transport.Opening
open QuodLibraryTests.Commitment.Premises
open QuodLibraryTests.Commitment.Premises.Finite
open scoped Classical

section TreeExample

open QuodLibraryTests.Commitment.Premises.Tree

/-- The entry route of the verifier in hand at the services of the tree, to the provider's game
over wire messages. -/
noncomputable def inHandTree :
    Route (services.model.sound (verifierAt Run.uses reader) relation [] claim .bytes witness)
      [start] :=
  services.entry drawing serviceApart serviceInstalled (verifierAt Run.uses reader) relation []
    claim .bytes witness provider taggedWire written ok read related inHand_reads

end TreeExample

section ClearExample

open QuodLibraryTests.Commitment.Premises.Clear

/-- The entry route of the verifier in hand at the services of the payload in the clear, to the
provider's game over wire messages. -/
noncomputable def inHandClear :
    Route (services.model.sound (verifierAt Run.clear reader) relation [] claim .bytes witness)
      [start] :=
  services.entry drawing serviceApart serviceInstalled (verifierAt Run.clear reader) relation []
    claim .bytes witness provider taggedWire written ok read related inHand_reads

end ClearExample

end QuodSchemesTests.Specialized

end
