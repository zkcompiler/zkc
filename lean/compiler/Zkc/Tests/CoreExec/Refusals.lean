import Zkc.Tests.CoreExec.Fixtures

/-!
Native fail-closed declaration, session, retry, sample, layout, and law-keyed suite refusal
regressions asserting exact `Rule` identifiers across `deploy` and `deployIdeal`.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

private def deployFailsWith (env : SuiteEnv) (decl : Declaration) (r : Rule) : Bool :=
  match deploy deployEncoder env.admittedSuite decl with
  | .error errs => errs.any (fun e => decide (e.rule = r))
  | .ok _ => false

private def deployIdealFailsWith (env : SuiteEnv) (decl : Declaration) (r : Rule) : Bool :=
  match deployIdeal deployEncoder idealServiceKey env.admittedSuite decl with
  | .error errs => errs.any (fun e => decide (e.rule = r))
  | .ok _ => false

private def twoLawDeployFailsWith (env : SuiteEnv) (decl : Declaration) (r : Rule) : Bool :=
  match deploy twoLawEncoder env.admittedTwoLaw decl with
  | .error errs => errs.any (fun e => decide (e.rule = r))
  | .ok _ => false

def runRefusalsSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  -- Declaration and session controls
  expect "deploy_mismatched_kinds" <|
    deployFailsWith env { schnorrDecl with kinds := [.online] } .protocol
  expect "deployIdeal_mismatched_kinds" <|
    deployIdealFailsWith env { schnorrDecl with kinds := [.online] } .protocol
  expect "deploy_nonempty_context" <|
    deployFailsWith env { schnorrDecl with context := [⟨99⟩] } .protocol
  expect "deploy_nonempty_grinds" <|
    deployFailsWith env { schnorrDecl with grinds := [⟨8, []⟩] } .protocol
  expect "deploy_nonempty_commits" <|
    deployFailsWith env { schnorrDecl with commits := [⟨⟨1⟩, ⟨[], []⟩, none, none⟩] } .protocol
  expect "deploy_nonempty_pins" <|
    deployFailsWith env { schnorrDecl with pins := [⟨⟨[], ⟨12⟩⟩, ⟨1⟩, [0]⟩] } .protocol
  expect "deployIdeal_nonempty_context" <|
    deployIdealFailsWith env { schnorrDecl with context := [⟨99⟩] } .protocol
  expect "deployIdeal_nonempty_grinds" <|
    deployIdealFailsWith env { schnorrDecl with grinds := [⟨8, []⟩] } .protocol
  expect "deployIdeal_nonempty_commits" <|
    deployIdealFailsWith env { schnorrDecl with commits := [⟨⟨1⟩, ⟨[], []⟩, none, none⟩] } .protocol
  expect "deployIdeal_nonempty_pins" <|
    deployIdealFailsWith env { schnorrDecl with pins := [⟨⟨[], ⟨12⟩⟩, ⟨1⟩, [0]⟩] } .protocol
  expect "deploy_empty_sessionTag" <|
    deployFailsWith env { schnorrDecl with construction := .derived toySuite (some []) } .literal
  expect "deploy_nonbyte_sessionTag" <|
    deployFailsWith env { schnorrDecl with construction := .derived toySuite (some [300]) } .literal
  expect "deployIdeal_empty_sessionTag" <|
    deployIdealFailsWith env { schnorrDecl with construction := .derived toySuite (some []) } .literal
  expect "deployIdeal_nonbyte_sessionTag" <|
    deployIdealFailsWith env { schnorrDecl with construction := .derived toySuite (some [300]) } .literal
  expect "deploy_interactive_layout" <|
    deployFailsWith env { interactiveDecl with layout := some ⟨toyLayoutModule, [], []⟩ } .protocol
  expect "deploy_interactive_samples" <|
    deployFailsWith env { interactiveDecl with samples := some ⟨109⟩ } .protocol
  expect "deploy_interactive_offline_kind" <|
    deployFailsWith env { interactiveDecl with kinds := [.online, .offline] } .protocol
  expect "deploy_interactive_bad_prover" <|
    deployFailsWith env { interactiveDecl with prover := some 7 } .protocol
  expect "deploy_interactive_retry" <|
    deployFailsWith env { interactiveDecl with retry := some (2, ⟨[], ⟨409⟩⟩) } .attempt
  expect "deploy_authored_samples" <|
    deployFailsWith env { authoredDecl with samples := some ⟨109⟩ } .protocol
  expect "deploy_missing_layout" <|
    deployFailsWith env { schnorrDecl with layout := none } .callee
  expect "deploy_missing_suite_slots" <|
    deployFailsWith env { schnorrDecl with construction := .derived toyIdealOnlySuite none } .callee
  expect "deployIdeal_interactive" <|
    deployIdealFailsWith env interactiveDecl .protocol
  expect "deployIdeal_authored" <|
    deployIdealFailsWith env authoredDecl .protocol
  expect "deployIdeal_bogus_samples" <|
    deployIdealFailsWith env { schnorrDecl with samples := some ⟨9999⟩ } .callee
  expect "twoLaw_missing_nonzero_derive" <|
    twoLawDeployFailsWith env { twoLawDecl with construction := .derived twoLawSuiteIncomplete none } .callee

  -- Retry and layout controls
  expect "deploy_retry_verifier_attempt" <|
    deployFailsWith env { schnorrDecl with entry := ⟨208⟩, retry := some (4, ⟨[], ⟨909⟩⟩) } .attempt
  expect "deployIdeal_retry_verifier_attempt" <|
    deployIdealFailsWith env { schnorrDecl with entry := ⟨208⟩, retry := some (4, ⟨[], ⟨909⟩⟩) } .attempt
  expect "deploy_abort_outside_retry_target" <|
    deployFailsWith env { schnorrDecl with entry := ⟨209⟩, retry := some (4, ⟨[], ⟨940⟩⟩) } .attempt
  expect "deployIdeal_abort_outside_retry_target" <|
    deployIdealFailsWith env { schnorrDecl with entry := ⟨209⟩, retry := some (4, ⟨[], ⟨940⟩⟩) } .attempt
  expect "deploy_retry_bound_zero" <|
    deployFailsWith env { retrySchnorrDecl with retry := some (0, ⟨[], ⟨409⟩⟩) } .attempt
  expect "deployIdeal_retry_bound_zero" <|
    deployIdealFailsWith env { retrySchnorrDecl with retry := some (0, ⟨[], ⟨409⟩⟩) } .attempt
  expect "deploy_carry_unknown_site" <|
    deployFailsWith env { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨999⟩⟩], []⟩ } .protocol
  expect "deploy_carry_duplicate_site" <|
    deployFailsWith env
      { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩, ⟨[], ⟨13⟩⟩], []⟩ } .protocol
  expect "deploy_carry_wrong_kind" <|
    deployFailsWith env { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨12⟩⟩], []⟩ } .protocol
  expect "deploy_recover_unknown_site" <|
    deployFailsWith env
      { schnorrDecl with layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨999⟩⟩, ⟨108⟩)]⟩ } .protocol
  expect "deploy_recover_duplicate_site" <|
    deployFailsWith env
      { schnorrDecl with
        layout := some ⟨toyLayoutModule, [⟨[], ⟨13⟩⟩], [(⟨[], ⟨12⟩⟩, ⟨108⟩), (⟨[], ⟨12⟩⟩, ⟨108⟩)]⟩ } .protocol
  expect "deploy_recover_wrong_kind" <|
    deployFailsWith env
      { schnorrDecl with layout := some ⟨toyLayoutModule, [], [(⟨[], ⟨13⟩⟩, ⟨108⟩)]⟩ } .protocol
  expect "deploy_recover_on_branching" <|
    deployFailsWith env
      { branchingStreamingDecl with
        layout := some ⟨toyLayoutModule, [⟨[], ⟨513⟩⟩], [(⟨[], ⟨512⟩⟩, ⟨108⟩)]⟩ } .protocol
  expect "shape_noNestedAttempt_self" <|
    !Shape.noNestedAttempt (V := deployVocab) ⟨[], ⟨500⟩⟩ []
      (.attempt ⟨500⟩ [0] (.attempt ⟨500⟩ [0] .nil .nil) .nil)

end Zkc.Core.Tests.CoreExec
