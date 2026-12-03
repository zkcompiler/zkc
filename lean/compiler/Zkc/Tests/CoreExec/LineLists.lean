import Zkc.Tests.CoreExec.LineHelpers
import Zkc.Tests.Core.Deployment.LineGrind
import Zkc.Core.Program.OccurrenceLemmas
import Zkc.Core.Program.LineTag

/-!
Native regression suite for lists of lines that include non-scheme lines (the test grind):
verifying that line-added messages/coins sit at slots absent from scheme tables, that told values
are matched by form rather than teller key, and that no attempt mark leaves a role.
-/

namespace Zkc.Core.Tests.CoreExec

open Zkc.Core
open Zkc.Core.Tests.Deployment

private def grindKey : Key := LineTag.key (.grind 0) .line
private def guardedChallenge (site : Site) : Bool := decide (site = ⟨[], ⟨13⟩⟩)

private def grindOf (L : Lines deployVocab) : Line deployModel L.prover L.verifier :=
  Grind.line guardedChallenge DeployLaw.scalar dScalar grindKey L.apart

private def nonceWorld : Source deployModel := fun at_ τ =>
  match τ with
  | .nominal .scalar => some ((if at_.addedBy grindKey then 2 else 5 : Nat))
  | _ => none

private def grindEnds (env : SuiteEnv) (declaration : Declaration) (world : Source deployModel) :
    Option (List (Option Key × Occurrence) × Option Stop × Option (List Nat)) :=
  (env.linesOf declaration).bind fun L =>
    (schnorrInputs L.entry.ins 7 13).map fun ins =>
      let mine := hideAll deployModel L.prover ins
      let run := runProcess deployModel world L.prover
        (L.underSampler deployModel mine (L.provesUnder deployModel mine
          ((grindOf L).onProver :: L.proverLines deployModel .derived mine))) 512
      (askedOfWorld run.2,
        match run.1 with
        | .ended (.stopped why) => (some why, none)
        | .ended (.returned out) => (none, unitsOf deployModel L out.2)
        | _ => (none, none))

private def grindAsked : List (Option Key × Occurrence) :=
  [(none, ⟨[], ⟨10⟩⟩), (none, ⟨[.line grindKey], ⟨13⟩⟩)]

private def sampleAt (env : SuiteEnv) (declaration : Declaration) (at_ : Occurrence) :
    Option (Option Stop) :=
  (env.linesOf declaration).bind fun L =>
    match L.derived, schnorrInputs L.entry.ins 7 13 with
    | some d, some ins =>
        some (match d.sample deployModel L (hideAll deployModel L.prover ins) at_ .scalar
            dScalar with
          | .ok _ => none
          | .error why => some why)
    | _, _ => none

private def otherTeller : Key := LineTag.key (.grind 1) .prover
private def otherTellerOfVerifier : Key := LineTag.key (.grind 1) .verifier
private def otherOwn : Key := LineTag.key (.grind 1) .line

/-- The prover's side of a telling line of the asked world that tells under another key than
the scheme's, from the transcript before the run. -/
private def tellsElsewhere (L : Lines deployVocab) : RoleLine deployModel :=
  match L.derived, schnorrInputs L.entry.ins 7 13 with
  | some d, some ins =>
      (d.asking deployModel L idealServiceKey).proverLine L.verifier otherTeller otherOwn
        (d.firstAsked deployModel L
          (statementValues deployModel L.prover L.prover L.verifier
            (hideAll deployModel L.prover ins)))
  | _, _ => ⟨Unit, .error .undefined, Channel.pass (RSig deployModel) Stop Unit⟩

/-- The verifier's side of it. -/
private def tellsElsewhereOfVerifier (L : Lines deployVocab) : RoleLine deployModel :=
  match L.derived, schnorrInputs L.entry.ins 0 13 with
  | some d, some ins =>
      (d.asking deployModel L idealServiceKey).verifierLine L.prover otherTellerOfVerifier
        otherOwn
        (d.firstAsked deployModel L
          (statementValues deployModel L.verifier L.prover L.verifier
            (hideAll deployModel L.verifier ins)))
  | _, _ => ⟨Unit, .error .undefined, Channel.pass (RSig deployModel) Stop Unit⟩

private def provesWith (env : SuiteEnv) (declaration : Declaration) (world : Source deployModel)
    (line : Lines deployVocab → RoleLine deployModel) :
    Option (Option (List Nat) × List Occurrence) :=
  (env.linesOf declaration).bind fun L =>
    (schnorrInputs L.entry.ins 7 13).map fun ins =>
      let mine := hideAll deployModel L.prover ins
      let run := runProcess deployModel world L.prover
        (L.provesUnder deployModel mine [line L]) 512
      (match run.1 with
        | .ended (.returned out) => unitsOf deployModel L out.2
        | _ => none,
        run.2.filterMap fun
          | .gave _ _ [] at_ _ _ => some at_
          | _ => none)

private def verifiesWith (env : SuiteEnv) (declaration : Declaration) (world : Source deployModel)
    (proof : List Nat) (line : Lines deployVocab → RoleLine deployModel) : Option (Option Stop) :=
  (env.linesOf declaration).bind fun L =>
    match schnorrInputs L.entry.ins 0 13, asUnits deployModel L proof with
    | some ins, some units =>
        match (runProcess deployModel world L.verifier
            (L.verifiesUnder deployModel (hideAll deployModel L.verifier ins) units [line L])
            512).1 with
        | .ended (.returned _) => some none
        | .ended (.stopped why) => some (some why)
        | _ => none
    | _, _ => none

private def oneAttemptDecl : Declaration :=
  { retryPlainDecl with key := ⟨86⟩, retry := none }

private def marksAsked (env : SuiteEnv) (declaration : Declaration) : Option (List Occurrence) :=
  (env.linesOf declaration).bind fun L =>
    (schnorrInputs L.entry.ins 7 13).map fun ins =>
      (runProcess deployModel (fixedNonceSource 5) L.prover
        (L.proves deployModel .derived (hideAll deployModel L.prover ins)) 512).2.filterMap fun
        | .began _ at_ => some at_
        | .settled _ at_ => some at_
        | _ => none

private def verifierAttemptDecl : Declaration :=
  { schnorrDecl with key := ⟨89⟩, entry := ⟨208⟩ }

private def verifierMarksAsked (env : SuiteEnv) (declaration : Declaration) :
    Option (Option (Option Stop) × List Occurrence) :=
  (env.linesOf declaration).bind fun L =>
    (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13).bind fun proof =>
      match schnorrInputs L.entry.ins 0 13, asUnits deployModel L proof with
      | some ins, some units =>
          let run := runProcess deployModel (fixedNonceSource 5) L.verifier
            (L.verifies deployModel .derived (hideAll deployModel L.verifier ins) units) 512
          some
            (match run.1 with
              | .ended (.returned _) => some none
              | .ended (.stopped why) => some (some why)
              | _ => none,
              run.2.filterMap fun
                | .began _ at_ => some at_
                | .settled _ at_ => some at_
                | _ => none)
      | _, _ => none

def runLineListsSuite (env : SuiteEnv) : Nat × Array String := runChecks do
  expect "grind_message_has_no_entry" <|
    grindEnds env schnorrDecl nonceWorld == some (grindAsked, some .undefined, none) &&
    grindEnds env schnorrCarriedDecl nonceWorld == some (grindAsked, some .undefined, none) &&
    grindEnds env schnorrCompactDecl nonceWorld == some (grindAsked, some .undefined, none)

  expect "line_coin_has_no_sample" <|
    sampleAt env schnorrSamplesDecl ⟨[], ⟨10⟩⟩ == some none &&
    sampleAt env schnorrSamplesDecl ⟨[.line grindKey], ⟨10⟩⟩ == some (some .undefined) &&
    sampleAt env schnorrSamplesDecl ⟨[.line grindKey], ⟨13⟩⟩ == some (some .undefined) &&
    grindEnds env schnorrSamplesDecl noCoins == some ([], some .undefined, none)

  expect "told_by_its_form" <|
    provesWith env schnorrCarriedDecl (challenged 3) tellsElsewhere == some (some [9, 3, 4], []) &&
    (env.linesOf schnorrCarriedDecl).map (fun L =>
      linedProve deployModel 512 schnorrInputs (challenged 3) L 7 13
        (.asked idealServiceKey)) == some (some [9, 3, 4]) &&
    verifiesWith env schnorrCarriedDecl (challenged 3) [9, 3, 4] tellsElsewhereOfVerifier ==
      some none

  expect "no_mark_leaves_a_role" <|
    marksAsked env oneAttemptDecl == some [] &&
    marksAsked env retryPlainDecl == some [] &&
    verifierMarksAsked env verifierAttemptDecl == some (some none, [])

end Zkc.Core.Tests.CoreExec
