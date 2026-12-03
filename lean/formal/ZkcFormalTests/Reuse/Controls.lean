import ZkcFormalTests.Reuse.Manual
import ZkcFormalTests.Reuse.Automatic

namespace ZkcFormalTests.Reuse
open Zkc.Core Zkc.Frontend SourceProtocolRoots SourcePairReadback

private def shifted {V : Zkc.Core.Vocabulary} (red : Key) (offset : Nat) : Definition V → Definition V
  | .protocol k roles ins outs (.mk names steps exit) =>
    let move := fun (site : Key) => Key.mk (offset + site.number)
    let step := fun (inst : Instruction (ProtocolRaw V) (List Role)) => match inst with
      | .op key ns op args => .op (move key) ns op args
      | .guard key who cond why => .guard (move key) who cond why
      | other => other
    let block := fun (inst : Instruction (ProtocolRaw V) (List Role)) => match inst with
      | .block key i ns (.mk params code result) => .block (move key) i ns (.mk params (code.map step) result)
      | other => other
    .protocol k roles ins outs (.mk names (if k == red then steps.map block else steps) exit)
  | other => other

private def modifyCore (c : CheckedRoot) (edit : Definition c.emission.bindings.vocabulary → Definition c.emission.bindings.vocabulary) :
    IO ReadbackFixture := do
  let e := { c.emission with named := ⟨c.emission.named.definitions.map edit⟩ }
  let .ok evidence := (e.package ⟨[],[],[],[],[]⟩).checkEvidence | throw (IO.userError "Core refused control")
  return ⟨c.id,c.state,e,evidence⟩

/-- Alternate installation order. Each timed call obtains its subject from an IO reference. -/
private def compare (label : String) (automatic manual : Unit → Bool) (expectedA expectedM : Bool) (samples : Nat) : IO Unit := do
  let a ← IO.mkRef automatic
  let m ← IO.mkRef manual
  for i in [:samples+1] do
    let order := if i % 2 == 0 then [("automatic",a,expectedA),("manual",m,expectedM)] else [("manual",m,expectedM),("automatic",a,expectedA)]
    for (method,f,expected) in order do
      let action ← f.get
      let start ← IO.monoNanosNow
      let observed := action ()
      unless observed == expected do throw (IO.userError s!"{label} {method} produced {observed}, expected {expected}")
      let stop ← IO.monoNanosNow
      if i > 0 then IO.println s!"REUSE,{label},{method},{i},{observed},{stop-start}"
  IO.println s!"VERDICT,{label},{expectedA},{expectedM}"

private def sumCase (label : String) (c : ReadbackFixture) (affine expected : Bool) (samples : Nat)
    (expectedManual : Bool := expected) (offset : Nat := 0) : IO Unit :=
  compare label (fun _ => (Automatic.sumcheck c ⟨6⟩ ⟨93⟩ affine).isSome)
    (fun _ => (Manual.sumcheck c affine offset).isSome) expected expectedManual samples

private def gkrCase (label : String) (c : CheckedRoot) (args : List Name) (loopKey : Key) (expected : Bool) (samples : Nat) : IO Unit :=
  let claim : Emit.LocalApplication := ⟨33,[.binder 0,.binder 1,.bounded 4 6,.binder 4]⟩
  compare label (fun _ => ((Automatic.gkr c ⟨16⟩ ⟨11⟩ args loopKey).bind (atSource (c := c) · claim)).isSome)
    (fun _ => ((Manual.gkr c args loopKey).bind (atSource (c := c) · claim)).isSome) expected expected samples

def run (root : System.FilePath) (samples : Nat) (cache? : Option AdmitCache := none) : IO Unit := do
  for (variant,label,affine,expected) in [(Variant.original,"original",false,true),(.rename,"rename",false,true),
      (.affine,"affine-old-law",false,false),(.affine,"affine-new-law",true,true),(.reversed,"reversed",true,false)] do
    let c ← admitFixture root (.sumcheck 10 variant .none) cache?
    sumCase label c affine expected samples
    if variant == .original then
      sumCase "stale-claim" (← modifyCore c (staleSecondClaim ⟨6⟩)) false false samples
      sumCase "swapped-coordinates" (← modifyCore c (swapDraws ⟨6⟩ 10)) false false samples
      let relabelled ← modifyCore c (shifted ⟨6⟩ 200)
      sumCase "new-site-keys" relabelled false true samples false
      sumCase "updated-manual-keys" relabelled false true samples true 200
  for (label,edit) in [
      ("terminal-coordinate", SumcheckEdit.repeatFirstCoordinate),
      ("terminal-guard", SumcheckEdit.constantGuard)] do
    let c ← admitFixture root (.sumcheck 10 .original edit) cache?
    sumCase label c false false samples
  let c ← admitFixture root (.gkr .original .none) cache?
  gkrCase "layer" c [15,16,9] ⟨28⟩ true samples
  gkrCase "layer-wrong-operand" c [15,16,8] ⟨28⟩ false samples
  gkrCase "layer-wrong-loop" c [15,16,9] ⟨27⟩ false samples
  let changed ← admitFixture root (.gkr .original .gateBinding) cache?
  gkrCase "layer-wrong-primitive" changed [15,16,9] ⟨28⟩ false samples
  let fixed ← admitFixture root (.gkr .original .fixedLayer) cache?
  compare "constant-layer-executable" (fun _ => (Automatic.gkr fixed ⟨16⟩ ⟨11⟩ [15,16,9] ⟨28⟩).isSome)
    (fun _ => (Manual.gkr fixed [15,16,9] ⟨28⟩).isSome) true true samples
  gkrCase "constant-layer-source-claim" fixed [15,16,9] ⟨28⟩ false samples
  let rebound ← admitFixture root (.gkr .original .reboundSummand) cache?
  compare "rebound-layer-executable" (fun _ => (Automatic.gkr rebound ⟨16⟩ ⟨11⟩ [15,16,9] ⟨28⟩).isSome)
    (fun _ => (Manual.gkr rebound [15,16,9] ⟨28⟩).isSome) true true samples
  gkrCase "rebound-layer-source-claim" rebound [15,16,9] ⟨28⟩ false samples

end ZkcFormalTests.Reuse
