module

public import Quod.Description.Scheme
public import Quod.Printer.Datum

/-!
# The data of protocols and of schemes as terms of Lean

The terms that say a description, alone and with everything that it calls, a goal with its
algorithms, the numbers that goals read, what is chosen of a deployment, and a scheme of these. Each
part of a scheme says its type, so a module that has a name for the part can write the name there.
-/

namespace Quod.Printer

open Quod.Datum Written

public section

/-! ## Descriptions -/

instance : Prints Announcement where
  written
    | .fixed key => dot "fixed" [written key]
    | .sends index => dot "sends" [written index]

instance : Prints Role where
  written
    | ⟨publicVerifier, witness, result, own, says, tells⟩ =>
      .parts [written publicVerifier, written witness, written result, written own, written says,
        written tells]
  block := true

instance : Prints Holders where
  written
    | .everyone => dot "everyone" []
    | .roles roles => dot "roles" [written roles]

instance : Prints Bound where
  written | ⟨holders, type⟩ => .parts [written holders, written type]

instance : Prints Carried where
  written | ⟨holders, type, initial⟩ => .parts [written holders, written type, written initial]

instance : Prints Action where
  written
    | .compute type value => dot "compute" [written type, written value]
    | .call type slot naturals arguments =>
      dot "call" [written type, written slot, written naturals, written arguments]

mutual

def stepWritten : Step → Written
  | .own role action => dot "own" [written role, written action]
  | .perform role type key statics arguments =>
    dot "perform" [written role, written type, written key, written statics, written arguments]
  | .shared action => dot "shared" [written action]
  | .send sender type value => dot "send" [written sender, written type, written value]
  | .sendTo sender receiver type value =>
    dot "sendTo" [written sender, written receiver, written type, written value]
  | .sendOracle sender kind statics payload =>
    dot "sendOracle" [written sender, written kind, written statics, written payload]
  | .coin verifier type => dot "coin" [written verifier, written type]
  | .tell check naturals arguments =>
    dot "tell" [written check, written naturals, written arguments]
  | .branch roles form subject results arms =>
    dot "branch" [written roles, written form, written subject, written results,
      .list true (protocolsWritten arms)]
  | .loop bound carried over body =>
    dot "loop" [written bound, written carried, written over, protocolWritten body]
  | .invoke protocol naturals roles claim witnesses output results transcript =>
    dot "invoke" [written protocol, written naturals, written roles, written claim,
      written witnesses, written output, written results, written transcript]
termination_by structural step => step

def protocolWritten : Protocol → Written
  | .mk steps results => dot "mk" [.list true (stepsWritten steps), written results]
termination_by structural protocol => protocol

def stepsWritten : List Step → List Written
  | [] => []
  | first :: rest => stepWritten first :: stepsWritten rest
termination_by structural steps => steps

def protocolsWritten : List Protocol → List Written
  | [] => []
  | first :: rest => protocolWritten first :: protocolsWritten rest
termination_by structural protocols => protocols

end

instance : Prints Protocol where
  written := protocolWritten

instance : Prints DescriptionSignature where
  written
    | ⟨naturals, roles, claim, output, transcript, decisionInterface⟩ =>
      .known "DescriptionSignature" (.fields [("naturals", written naturals),
        ("roles", written roles), ("claim", written claim), ("output", written output),
        ("transcript", written transcript), ("decisionInterface", written decisionInterface)])
  block := true

instance : Prints Description where
  written
    | ⟨header, signature, protocols, body⟩ =>
      .known "Description" (.fields (headerFields header ++ [("protocols", written protocols),
        ("signature", (written signature).bare), ("body", written body)]))

mutual

def descriptionWritten : ResolvedDescription → Written
  | .mk source naturals families interfaces slots packages protocols =>
    .known "ResolvedDescription" (dot "mk" [
      written source, written naturals, written families, written interfaces, written slots,
      written packages, .list true (calledWritten protocols)])
termination_by structural description => description

def calledWritten : List (ResolvedDescription × List Size) → List Written
  | [] => []
  | (called, leading) :: rest =>
    .pair (descriptionWritten called) (written leading) :: calledWritten rest
termination_by structural called => called

end

instance : Prints ResolvedDescription where
  written := descriptionWritten

/-! ## Goals -/

instance : Prints Number where
  written
    | .values type => dot "values" [written type]
    | .setting use position => dot "setting" [written use, written position]

/-- The bound of a goal. -/
def errorWritten : Error → Written
  | .ratio numerator denominator => dot "ratio" [written numerator, written denominator]
  | .count queries => dot "count" [written queries]
  | .advantage reduction => dot "advantage" [written reduction]
  | .add left right => dot "add" [errorWritten left, errorWritten right]
  | .mul left right => dot "mul" [errorWritten left, errorWritten right]
  | .squareRoot inner => dot "squareRoot" [errorWritten inner]

instance : Prints Error where
  written := errorWritten

def countWritten : Count → Written
  | .natural value => dot "natural" [written value]
  | .queries counted => dot "queries" [written counted]
  | .add left right => dot "add" [countWritten left, countWritten right]
  | .mul left right => dot "mul" [countWritten left, countWritten right]

instance : Prints Count where
  written := countWritten

instance {Code : Type} [Prints Code] : Prints (Constructed Code) where
  written
    | ⟨generic, code, runs, calls⟩ =>
      .parts [written generic, written code, written runs, written calls]

instance {Code : Type} [Prints Code] : Prints (Reduction Code) where
  written
    | ⟨construction, problem, counts⟩ =>
      .parts [written construction, written problem, written counts]

instance {Code : Type} [Prints Code] : Prints (Goal Code) where
  written
    | ⟨property, construction, reductions, error⟩ => .fields [
      ("property", written property), ("construction", written construction),
      ("reductions", written reductions), ("error", written error)]
  block := true

/-! ## Deployments -/

instance : Prints UnitName where
  written | ⟨name, version⟩ => .parts [written name, written version]

instance : Prints Implementation where
  written
    | .named function => dot "named" [written function]

instance : Prints UnitUse where
  written
    | ⟨key, unit, arguments, implementations⟩ => .parts [
      written key, written unit, written arguments, written implementations]

instance : Prints CommitmentUse where
  written
    | ⟨kind, unit, arguments, implementations⟩ => .parts [
      written kind, written unit, written arguments, written implementations]

instance : Prints Carrier where
  written
    | .transcript => dot "transcript" []
    | .channel => dot "channel" []
    | .line purpose transport => dot "line" [written purpose, written transport]

instance : Prints DeploymentChoices where
  written
    | ⟨format, carrier, commitments, uses⟩ => .fields [
      ("format", written format), ("carrier", written carrier),
      ("commitments", written commitments), ("uses", written uses)]

/-! ## Schemes -/

instance : Prints Scheme where
  written
    | ⟨stages, relation, choices, numbers, goals⟩ => .fields [
      ("stages", .known "List ResolvedDescription" (written stages)),
      ("relation", written relation),
      ("choices", .known "DeploymentChoices" (written choices)),
      ("numbers", .known "List Number" (written numbers)),
      ("goals", .known "List (Goal Resolved)" (written goals))]

end

end Quod.Printer
