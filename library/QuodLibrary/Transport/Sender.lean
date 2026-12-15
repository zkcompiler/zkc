module

public import QuodLibrary.Transport.Law

/-!
# The law of the sender of the line

The sender (`QuodLibrary.Transport.lineSender`) is the prover that the line's reader gives: of a
tag, a claim and a witness, it starts the line as the verifier's wrapper does (the statements
`lineStart` are the wrapper's), runs the speaking group's program under the package of the
sender, and gives the bytes said. The package's `getCoin` is the line package's `coin`
(`coinBody`): a block opens with one hash of the line of what was said, and the coin is read
from the next slot by the same decoder; its `send` appends to the line the frame of the chunk
of the value in the format of its type, the frame that `receive` appends where it hears that
chunk. So one writer of the line and one decoder serve the two sides.

Its law is the form of the wrapper's (`lineInstance_process`), with the writer of a proof of the
bridge (`Demonstrandum.lineWriter`) as its theory in place of the reader: the run of the sender
in hand is the speaking group's program run under the writer at the cell of the root and the
input, from nothing said, and the proof is the frames of what was said (`senderProcess`). With
the wrapper's equation and the law of the theory that the reader at a cell hears back, chunk by
chunk and coin by coin, what the writer at that cell said, it gives the law of the two sides:
the wrapper's run on the sender's proof is the decision at the transcript of the honest run
whose coins are drawn from the hash of the line.

SKELETON: the law of the sender in hand is a hole (`sender.law`); owed and not stated, the law
of the theory that the reader at a cell hears back what the writer at that cell said.
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v)

/-- The writer of a proof at the cell of a root and an input: the theory of the package of the
sender, as `lineTheory` is of the line package. -/
abbrev senderTheory {width capacity : Nat} (profile : Nat)
    (admitted : admits v (hash width capacity) [] [] = true) (root input : List UInt8) :=
  lineWriter I profile (lineDraw I width capacity) (lineCell I admitted root input)

/-- The theory's side of the sender's run: the speaking group's program run under the writer at
the root and the input, from nothing said and a closed block; the bytes of the proof are the
frames of what was said. -/
def senderProcess {width capacity : Nat} (profile : Nat)
    (admitted : admits v (hash width capacity) [] [] = true) (root input : List UInt8)
    (speaking : Process I (Val I.carrier)) : Process I (Val I.carrier) :=
  (fun ended => Val.bytes ⟨ended.2.proof.toArray⟩) <$>
    (simulateQ (senderTheory I profile admitted root input) speaking).run ⟨[], none⟩

end

public section

variable {v : Vocabulary} {I : Interpretation v} {width capacity : Nat}

set_option warn.sorry false in
/-- **The law of the sender**: the run of the sender in hand at a root, on a tag, a claim and a
witness, is the speaking group's program on the claim and the witness, at the instance's
naturals and the addresses of the roles, run under the writer of a proof at the cell of the root
and the input of the tag and the claim; the proof is the frames of what was said.

HOLE(sender.law): the steps of the body of the sender up to the run of its package, as in the
wrapper's equation (`lineInstance_process`), and the law of the package of the sender, that the
writer simulates it from the steps of `send` and `getCoin` (`getCoin` is the step of the line
package's `coin`), as `lineSimulates` is of the line package. -/
theorem senderInstance_process (install : LineInstallation I width capacity) (root : ByteArray)
    (profile : Nat) (speaker : Resolved) (naturals : List Nat) (roles : Nat)
    (claimType witnessType spokenType : Ty) (local_ : List OperationKey) (claim witness : GroundTy)
    (typed : claim = claimType.eval naturals [] [])
    (given : ElAll I.carrier [.bytes, claim, witness]) :
    meaning I (senderInstance root profile width capacity speaker naturals.length roles
        [claimType, witnessType, spokenType] local_) naturals (encodeAll I.carrier _ given) =
      senderProcess I profile install.admitted root.data.toList
        (lineInput I profile naturals claim given.1 given.2.1)
        (meaning I speaker (naturals ++ List.range roles)
          [encode I.carrier claim given.2.1, encode I.carrier witness given.2.2.1]) := sorry

end

end QuodLibrary.Transport
