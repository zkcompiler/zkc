import Zkc.Tests.Frontend.SyntaxHarness
import Zkc.Frontend.Driver.SourcePhases
import Zkc.Frontend.Syntax.Parser

/-!
# Oracle event name resolution

Checks that real source oracle declarations (`send ... as oracle<N>`, deferred and immediate
`query`, `open` claims, and unknown query openers) retain their roles, event parts, deferred
modes, and resolved operand binders through assembly and name resolution.
-/

namespace Zkc.Tests.Frontend

open Zkc.Frontend

def oracleNamesSuite : TestM Unit := do
  let lines := [
    "module oracle_names",
    "protocol Probe roles(P,V,W)(xs: [bool; 2] @P, i: nat @(P,V,W)):",
    "    h <- send xs from P to V,W as oracle<2>",
    "    a <- query h from W at i deferred",
    "    b <- query h from V at i",
    "    #[site(discharge)]",
    "    open a, h at i == b",
    "    bad <- query h from Unknown at i",
    ""]
  let file := "oracle_names.zkc"
  let input : SourceInput := ⟨file, Syntax.parseString file ("\n".intercalate lines)⟩
  let assembly ← assemble #[input] fun _ => pure none
  let resolved := resolveProgram assembly
  let some (_, id) := assembly.program.declarations.zipIdx.find?
      (fun (d, _) => d.name.any (·.text == "Probe"))
    | failure "oracle event fixture did not parse"; return
  let some d := resolved.lowered[id]?
    | failure "missing resolved oracle"; return
  let .protocol head body _ := d.content
    | failure "expected oracle protocol"; return
  expectTrue (d.unknownRoles.toList.map (·.text) == ["Unknown"])
    "query opener must resolve in the roster"
  expectTrue (head.events.map (fun e => (e.name, e.parts.toList)) == #[
    (some "h", ["value"]), (some "a", ["rows"]), (some "b", ["rows", "opening"]),
    (some "discharge", ["opening"]), (some "bad", ["rows", "opening"])])
    "oracle sites or parts lost"
  let #[.event _ _ (some h) _ _ (.oracleSend _ (some 0) #[1, 2] (.number _ 2)),
        .event _ _ (some a) _ _ (.query (.local _ h1) (some 2) (.local _ i1) true),
        .event _ _ (some b) _ _ (.query (.local _ h2) (some 1) (.local _ i2) false),
        .event _ _ none _ _ (.openClaims #[.pending _ (.local _ av),
          .opening _ (.local _ hv) (.local _ pos) (.local _ bv)]), _] := body
    | failure "lost oracle role, mode, operands, or claim order"; return
  expectTrue (h.id == h1 && h1 == h2 && h2 == hv && i1 == i2 && i2 == pos &&
      a.id == av && b.id == bv)
    "oracle claims must retain their resolved operand binders"

end Zkc.Tests.Frontend
