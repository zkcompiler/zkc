module

public import Zkc.Core.Process.Each
public import Zkc.Core.Admission.Admit
public import Zkc.Core.Meaning.RoleKeeps
import Zkc.Core.Facts.Contracts.ProjectedControl
import Zkc.Core.Facts.Contracts.ProjectedOperations
import Zkc.Core.Program.ContextLemmas

public section

/-!
The validity of a role of an admitted program.

A reply to a role's effect is valid when its value is (`ValidReply`); an effect's payload is
valid when what it gives or asks with is (`ROp.ValidPayload`). For a role of an admitted
program on valid inputs, on every path of valid replies: it never stops `undefined`
(`rolesSafe_validReply`, which is what the admission's tables give: `checkedTables` is stated
over the valid replies), every payload that it sends is valid, and what it returns is valid
(`roleMeaning_validPayload`, and both together in `roleMeaning_each_valid`). The statement
that a deployed role never stops `undefined` stands on these.
-/

namespace Zkc.Core

/-! ## `ValidReply`, `ROp.ValidPayload`, and `Process.Each` under a lift and a frame -/

section
variable {V : Vocabulary} (M : Model V)

/-- Outgoing values carried by a role effect are valid in model `M`. -/
@[expose] def ROp.ValidPayload : ROp M → Prop
  | .give _ _ _ τ x => M.Valid τ x
  | .own _ _ _ _ payload _ => payload.All M.Valid
  | _ => True

/-! ## `rolesSafe_validReply`: admitted role safety under `ValidReply M` -/

section ValidReplySafety
open BodyAnalysis BodyAnalysis.RoleContracts BodyAnalysis.HeaderContracts

unseal fnMeaning roleMeaning protocolMeaning in
/-- Every role of an admitted program never stops `undefined` and returns valid values against
every valid reply (`ValidReply M`, which does not ask that a coin is in the support of its
law): what the admission's tables give (`checkedTables`). -/
theorem rolesSafe_validReply {named : NamedProgram V} {assoc : Association} {a : Admitted V}
    (accepted : admit named assoc = .ok a) {hdr : ProtocolHeader V}
    (callee : Member a.program.headers.protocols hdr) (r : Role) (path : List Frame)
    (args : HList (RV M r) hdr.ins) (valid : args.All (RV.Valid M r)) :
    (roleMeaning M a.program callee r path args).Every (ValidReply M)
      (fun ys => ys.All (RV.Valid M r)) (· ≠ .undefined) := by
  have checked := admitFrom_accepted .empty (.empty V) [] named.definitions a.program a.annotation.bounds rfl
    (admit_ok accepted).1
  have roles := (checkedTables M a.program.defs
    (List.nodup_append.mp a.program.distinct).1 (acceptedBodies _ checked)).2
  exact roles hdr callee r path args valid

end ValidReplySafety

/-! ## `roleMeaning_validPayload`: outgoing effect payloads are valid -/

section ValidPayload

/-- **The structure of values keeps validity.** -/
theorem validLaw : ValueLaw M M.Valid where
  nat := fun _ => trivial
  seq := fun _ _ _ sized items => ⟨items, sized⟩
  pick := fun _ alternatives c valid => Tys.pick_valid alternatives c valid

/-- Every operation of every role of definitions whose functions keep validity keeps it. -/
private theorem defs_rolesKeep_valid :
    ∀ {hs : Headers V} (defs : Defs V hs), FnTable.KeepsValidity (Defs.fnTable M defs) →
      Defs.RolesKeep M.Valid (fun _ => True) (fun _ _ => True) defs
  | _, .nil, _ => trivial
  | _, .fn _ _ _ _ rest _, keeps => defs_rolesKeep_valid rest (fun h f => keeps h (.tail f))
  | _, .protocol _ _ _ _ rest, keeps =>
      ⟨fun _ => Term.everyOp_of_all
          (fun o => by
            cases o with
            | compute R op operands types mine here =>
                exact fun args outs valid run => localOp_valid _ keeps op args outs valid run
            | _ => trivial) _,
        defs_rolesKeep_valid rest keeps⟩

unseal fnMeaning roleMeaning protocolMeaning in
/-- Every outgoing `.give` and `.own` payload emitted by an admitted role program on valid inputs
and valid replies is valid in `M`. -/
theorem roleMeaning_validPayload (a : Admitted V) {hdr : ProtocolHeader V}
    (callee : Member a.program.headers.protocols hdr) (r : Role) (path : List Frame)
    (args : HList (RV M r) hdr.ins) (valid : args.All (RV.Valid M r)) :
    (roleMeaning M a.program callee r path args).Each (ValidReply M) (ROp.ValidPayload M)
      (fun ys => ys.All (RV.Valid M r)) (fun _ => True) :=
  Process.Each.mono (fun op _ ok => by cases op <;> exact ok)
    (fun op kept => by
      cases op with
      | give => exact kept.2
      | own => exact kept.2
      | _ => trivial)
    (fun _ ok => ok) (fun _ ok => ok)
    (Defs.rTable_keeps (validLaw M) a.program.defs
      (defs_rolesKeep_valid M a.program.defs (a.assured M).2.1) hdr callee r path args valid)

/-- Combined role safety and payload validity under `ValidReply M`. -/
theorem roleMeaning_each_valid {named : NamedProgram V} {assoc : Association} {a : Admitted V}
    (accepted : admit named assoc = .ok a) {hdr : ProtocolHeader V}
    (callee : Member a.program.headers.protocols hdr) (r : Role) (path : List Frame)
    (args : HList (RV M r) hdr.ins) (valid : args.All (RV.Valid M r)) :
    (roleMeaning M a.program callee r path args).Each (ValidReply M) (ROp.ValidPayload M)
      (fun ys => ys.All (RV.Valid M r)) (· ≠ .undefined) :=
  Process.Each.mono (fun _ _ h => h) (fun _ h => h.2) (fun _ h => h.1) (fun _ h => h.1)
    (Process.Each.and
      (Process.Each.of_every (rolesSafe_validReply M accepted callee r path args valid))
      (roleMeaning_validPayload M a callee r path args valid))

end ValidPayload

end

end Zkc.Core
