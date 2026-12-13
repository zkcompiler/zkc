module

public import Quod.Description.Description

/-!
# The public transcript

A public branch records the arm and its transcript. A loop records one transcript
per round. A child contributes a single nested entry at each execution of a call.
Private traffic, local computation and deferred checks contribute no entries.
-/

namespace Quod.Datum

@[expose] public section

mutual

/-- What a step puts on the public wire. -/
def Step.wire : Step → List Ty
  | .own _ _ => []
  | .perform _ _ _ _ _ => []
  | .shared _ => []
  | .send _ type _ => [type]
  | .sendTo _ _ _ _ => []
  | .sendOracle _ kind statics _ => [.handle kind statics.naturals statics.families]
  | .coin _ type => [type]
  | .tell _ _ _ => []
  | .branch roles _ _ _ arms =>
    match roles with
    | .everyone => [.variant (Protocol.transcripts arms)]
    | .roles _ => []
  | .loop bound _ _ body => [.sequence body.transcript bound]
  | .invoke _ _ _ _ _ _ _ transcript => [transcript]
termination_by structural step => step

/-- What steps put on the public wire, in order. -/
def Step.wires : List Step → List Ty
  | [] => []
  | step :: rest => step.wire ++ Step.wires rest
termination_by structural steps => steps

/-- The type of the public transcript of a block. -/
def Protocol.transcript : Protocol → Ty
  | .mk steps _ => .tuple (Step.wires steps)
termination_by structural protocol => protocol

/-- The transcripts of the arms of a branch. -/
def Protocol.transcripts : List Protocol → List Ty
  | [] => []
  | protocol :: rest => protocol.transcript :: Protocol.transcripts rest
termination_by structural protocols => protocols

end

end

end Quod.Datum
