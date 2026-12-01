import ZkcFormalTests.FixedTableSampling
import ZkcFormalTests.SourceProtocolRoots

namespace ZkcFormalTools.Checks.FixedTableSampling
open Zkc.Frontend ZkcFormalTests

def main : IO Unit := do
  let root := (← IO.currentDir) / "../.."
  let entry ← SourceProtocolRoots.replaceOnce (root / "examples/spot_check.zkc") "spec def committed(" "def committed("
  let assembly ← assemble #[entry] (SourcePairReadback.loadModule root .original)
  let state ← IO.ofExcept (Written.sourceState assembly)
  let #[scheme] := state.results.schemes.filter (·.name == "Checked") | throw (IO.userError "missing Checked scheme")
  let charge ← IO.ofExcept (Written.declaredDraw state ⟨scheme.protocol⟩ "positions")
  if amount : charge.ceiling = (3 / 4 : Rat)^40 then
    have bound := ZkcFormalTests.FixedTableSampling.writtenBound charge amount
    let _ := bound
    IO.println "Verified fixed-table sampling with the closed positions ceiling"
  else throw (IO.userError "wrong closed positions ceiling")

end ZkcFormalTools.Checks.FixedTableSampling
