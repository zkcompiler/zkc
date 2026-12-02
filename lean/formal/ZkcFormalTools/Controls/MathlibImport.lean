module

import Mathlib.Tactic.Linter.DirectoryDependency

/-! A control of the interactive audit: imports a lightweight Mathlib module. The interactive
import allowlist (`Init`, `Zkc.Core`, `ZkcFormal.ProcessJudgment`, `ZkcFormal.WorldObservation`)
must refuse this module under the outside-import rule. -/
