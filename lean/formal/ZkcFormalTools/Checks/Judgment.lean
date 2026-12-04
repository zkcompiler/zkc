import ZkcFormalTests.WrittenSubject

/-!
The judgment of a recipe's proof modules.

The checks of the written subjects that a recipe runs write each pair that they accept (the
module of the statements, the challenge and the proof module) into the shared folder (`ZKC_SUBJECTS`
or explicit `WrittenSubject.Context`). This step settles that folder as a Lake project and judges all
pairs in one run of `lake comparator`. With `ZKC_PARANOID` set, the comparator also runs every
other kernel that the toolchain bundles.
-/

namespace ZkcFormalTools.Checks.Judgment

open ZkcFormalTests ZkcFormalTests.WrittenSubject

def run (shared : System.FilePath) (paranoid : Bool) (cfg : SubjectProject.Config := {}) : IO Unit := do
  let (pairs, theorems) ← accepted shared
  if pairs.isEmpty then
    throw (IO.userError s!"the checks of the recipe noted no pair in {shared}")
  SubjectProject.expect shared acceptedLabel pairs theorems
  match ← SubjectProject.judge shared acceptedLabel paranoid cfg with
  | (.accepted, _) => pure ()
  | (.refused, said) =>
    throw (IO.userError s!"the judgment refuses the proof modules that the checks accepted\n{said}")
  | (.failed, said) =>
    throw (IO.userError s!"the proof modules that the checks accepted were not judged\n{said}")
  IO.println (s!"`lake comparator` accepts the {pairs.length} proof modules that the checks " ++
    s!"accepted: each of their {theorems.length} judged theorems has the statement of its " ++
    "challenge, the kernel accepts the solutions" ++
    (if paranoid then ", as does every other kernel that the toolchain bundles," else "") ++
    s!" and the theorems rest on {Zkc.Tools.Audit.allowedAxiomNames} at most.")

def main : IO Unit := do
  let some shared ← sharedSubjects?
    | throw (IO.userError "the judgment of a recipe needs the folder of its checks' pairs (ZKC_SUBJECTS)")
  let paranoid := (← IO.getEnv "ZKC_PARANOID").isSome
  run shared paranoid

end ZkcFormalTools.Checks.Judgment
