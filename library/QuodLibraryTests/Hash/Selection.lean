module

import QuodLibraryTests.Hash.Shared
import QuodLibrary.Hash.Spec
import QuodLibrary.Arithmetic.Spec
import Demonstrandum.Bridge.World.Ownership

/-!
Resolving a request checks the approved request and the assembly independently.
A new service can be well typed, owned and disjoint, yet still widen
the approved public interface.
-/

namespace QuodLibraryTests.Hash.Selection

open Demonstrandum Quod.Datum Shared

private def units := [firstUnit, secondUnit]
private def service : ServiceName := ⟨cache, Ideal.oracleKey, charge, [direct, group]⟩
private def single : ServiceName := { service with ports := [direct] }
private def other : ServiceName :=
  ⟨key% "other", Ideal.oracleKey, key% "other.queries", [group]⟩

example : shared.names = ⟨units.map (·.name), [service], []⟩ := rfl
example : Ownership.valid whole units = true := by decide +kernel
example : Ownership.valid whole [firstUnit] = false := by decide +kernel
example : Ownership.valid whole (units ++ [{ firstUnit with name := ⟨key% "copy", 1⟩ }]) =
    false := by decide +kernel
example : Ownership.valid whole [firstUnit, { secondUnit with name := ⟨firstUnit.name.key, 2⟩ }] =
    false := by decide +kernel

-- A fragment may refer to a declaration without providing it.
private def refers : UnitData := { firstUnit with fragment := whole }
example : Ownership.valid whole [refers, secondUnit] = true := by decide +kernel
example : Ownership.owns [refers, secondUnit] { group with owner := refers.name } = false :=
  by decide +kernel

private def different : Vocabulary := { first with operations := [{ raw with parameters := [] }] }
example : Ownership.valid whole
    [{ firstUnit with fragment := different, owned := different }, secondUnit] = false :=
  by decide +kernel

private def reversed : Vocabulary := { whole with operations := [grouped, raw] }
example : Ownership.valid whole [{ refers with owned := reversed }] = false := by decide +kernel
example : Ownership.valid whole [{ refers with fragment := reversed }, secondUnit] = false :=
  by decide +kernel

-- Even disjoint operations cannot carry conflicting versions, share an
-- instance by accident or silently charge a class that belongs to another.
example : Ownership.routes units [single, other] = true := by decide +kernel
example : Ownership.routes units [single, { other with instanceName := cache }] = false :=
  by decide +kernel
example : Ownership.routes units [single, { other with charge := charge }] = false :=
  by decide +kernel
example : Ownership.routes units [service, other] = false := by decide +kernel
example : Ownership.routes units [{ service with ports := [direct, direct] }] = false :=
  by decide +kernel
example : Ownership.routes units [{ service with ports := [] }] = false := by decide +kernel
example : Ownership.routes units [{ single with charge := key% "sample" }] = false :=
  by decide +kernel
example : Ownership.routes units
    [{ single with ports := [{ direct with owner := { direct.owner with version := 2 } }] }] =
    false := by decide +kernel

example : [Core.sample.key, Core.coin.key, Core.send.key, Core.getCoin.key,
    Core.sendTo.key, Core.receive.key, Core.receiveFrom.key,
    .ofKind (key% "x") .send, .ofKind (key% "x") .receive, .ofKind (key% "x") .query].any
      Ownership.available = false := by decide +kernel

-- A duplicated route fails even at its own exact names.
private def duplicate : Assembly whole :=
  { shared with services := shared.services ++ [.oracle other.instanceName other.charge
    [group] groupedPort] }

example : duplicate.resolve duplicate.names = none := by
  have bad : duplicate.valid = false := by decide +kernel
  simp [Assembly.resolve, bad]

private def limited : Assembly whole :=
  ⟨library, sampling, [.oracle cache charge [direct] rawPort]⟩

example : limited.valid = true := by decide +kernel
example : limited.model.asked = [Core.sample.key, raw.key] := rfl
example : separate.model.asked = [Core.sample.key, raw.key, grouped.key] := rfl
example : limited.resolve separate.names = none := Assembly.refused (by decide +kernel)
example : shared.resolve { shared.names with units := [firstUnit.name] } = none :=
  Assembly.refused (by decide +kernel)
example : shared.resolve { shared.names with units := [secondUnit.name, firstUnit.name] } = none :=
  Assembly.refused (by decide +kernel)
example : shared.resolve { shared.names with services :=
    [{ service with ports := [{ direct with projection := key% "constant" }, group] }] } = none :=
  Assembly.refused (by decide +kernel)

-- The field unit owns the field and four separate counters. The hash
-- owner uses its field declaration but supplies only the typed operation.

example (F : Type) [Field F] [DecidableEq F] :
    (QuodLibrary.Arithmetic.entry F).counters =
      [.function (key% "bool.and"), .function (key% "field.eq"),
       .function (key% "field.add"), .function (key% "field.mul")] := rfl

example : Ownership.valid { QuodLibrary.Arithmetic.vocabulary with operations := [QuodLibrary.Hash.challenge] }
    [QuodLibrary.Arithmetic.declarations, QuodLibrary.Hash.declarations] = true := by decide +kernel

end QuodLibraryTests.Hash.Selection
