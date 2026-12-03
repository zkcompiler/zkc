module

public import Zkc.Core.Process.Each
public import Zkc.Core.Admission.Admit
import Zkc.Core.Facts.Body.Traversal
import Zkc.Core.Facts.Body.Verdicts
import Zkc.Core.Facts.Contracts.FunctionLaws
import Zkc.Core.Facts.Contracts.ProjectedControl
import Zkc.Core.Facts.Contracts.ProjectedOperations
import Zkc.Core.Facts.Contracts.RoleLaws
import Zkc.Core.Facts.Contracts.RoleOperationLaws
import Zkc.Core.Facts.Contracts.RoleReaderLaws
import Zkc.Core.Facts.Contracts.RoleSetting
import Zkc.Core.Meaning.Stops
import Zkc.Core.Meaning.Tables
import Zkc.Core.Projection.Addresses
import Zkc.Core.Program.ContextLemmas
import Zkc.Core.Program.OccurrenceLemmas

public section

/-!
The validity of a role of an admitted program.

A reply to a role's effect is valid when its value is (`ValidReply`); an effect's payload is
valid when what it gives or asks with is (`ROp.ValidPayload`). For a role of an admitted
program on valid inputs, on every path of valid replies: it never stops `undefined`
(`rolesSafe_validReply`), every payload that it sends is valid, and what it returns is valid
(`roleMeaning_validPayload`, and both together in `roleMeaning_each_valid`). The statement
that a deployed role never stops `undefined` stands on these.
-/

namespace Zkc.Core

/-! ## `ValidReply`, `ROp.ValidPayload`, and `Process.Each` under a lift and a frame -/

section
variable {V : Vocabulary} (M : Model V)

/-- A reply to a role effect is valid in model `M` (requiring only `M.Valid`, without coin-law
support). -/
@[expose] def ValidReply : (op : ROp M) → (RSig M).Reply op → Prop
  | .give .., _ => True
  | .get _ _ _ τ, v => M.Valid τ v
  | .own _ _ _ _ _ τ, v => M.Valid τ v
  | .hear _ _ _ τ, v => M.Valid τ v
  | .begin _, _ => True
  | .settle _, _ => True

theorem permitted_implies_validReply (op : ROp M) (reply : (RSig M).Reply op)
    (h : Permitted M op reply) : ValidReply M op reply := by
  cases op with
  | give => trivial
  | get => exact h
  | own kind =>
      cases kind with
      | coin => exact h.1
      | request => exact h
  | hear => exact h
  | «begin» => trivial
  | settle => trivial

/-- Outgoing values carried by a role effect are valid in model `M`. -/
@[expose] def ROp.ValidPayload : ROp M → Prop
  | .give _ _ _ τ x => M.Valid τ x
  | .own _ _ _ _ payload _ => payload.All M.Valid
  | _ => True

theorem Process.Each.liftLocal {H A : Type} {permitted : ∀ op, (RSig M).Reply op → Prop}
    {opOk : ROp M → Prop} {onDone : A → Prop} {onHalt : H → Prop}
    (f : Stop → H) : ∀ (p : Local A),
    p.Every (fun _ _ => True) onDone (fun why => onHalt (f why)) →
    (liftLocal (S := RSig M) f p).Each permitted opOk onDone onHalt
  | .done _, h => h
  | .halt _, h => h
  | .call op _, _ => nomatch op


/-! ## `rolesSafe_validReply`: admitted role safety under `ValidReply M` -/

section ValidReplySafety
open BodyAnalysis BodyAnalysis.RoleContracts BodyAnalysis.HeaderContracts

private def RCalleesValid {headers : List (ProtocolHeader V)} (roles : RTable M headers) : Prop :=
  ∀ hdr (callee : Member headers hdr) (j : Role) (path : List Frame) (args : HList (RV M j) hdr.ins),
    args.All (RV.Valid M j) →
    (roles hdr callee j path args).Every (ValidReply M) (fun outs => outs.All (RV.Valid M j))
      (· ≠ .undefined)

private theorem every_mapR_validReply {B : Type} (ρ : Role → Role) {P : B → Prop} {R : Stop → Prop} :
    ∀ (p : Program M B),
      (mapR M ρ p).Every (ValidReply M) P R ↔ p.Every (ValidReply M) P R
  | .done _ => Iff.rfl
  | .halt _ => Iff.rfl
  | .call (.give ..) k => forall_congr' fun u => imp_congr_right fun _ => every_mapR_validReply ρ (k u)
  | .call (.get ..) k => forall_congr' fun u => imp_congr_right fun _ => every_mapR_validReply ρ (k u)
  | .call (.own ..) k => forall_congr' fun u => imp_congr_right fun _ => every_mapR_validReply ρ (k u)
  | .call (.hear ..) k => forall_congr' fun u => imp_congr_right fun _ => every_mapR_validReply ρ (k u)
  | .call (.begin ..) k => forall_congr' fun u => imp_congr_right fun _ => every_mapR_validReply ρ (k u)
  | .call (.settle ..) k => forall_congr' fun u => imp_congr_right fun _ => every_mapR_validReply ρ (k u)

private theorem application_safe_valid {hs : Headers V} (r : Role)
    (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
    (rcallees : RCalleesValid M roles) {hdr : ProtocolHeader V}
    (callee : Member hs.protocols hdr) (peers : List Role) (distinct : peers.Nodup)
    (covers : peers.length = hdr.roles) (operands : List (LTy V))
    (fits : Fits operands (hdr.ins.map (LTy.map (RoleMap.ofList peers distinct).to)))
    (key : Key) (path : List Frame) (args : HList (RV M r) operands)
    (valid : args.All (RV.Valid M r)) :
    ((roleSem M r fns roles).op key (.apply callee peers distinct covers operands fits) path args).Every
      (ValidReply M) (fun ys => ys.All (RV.Valid M r)) (· ≠ .undefined) := by
  let roleMap := RoleMap.ofList peers distinct
  change Process.Every (S := RSig M) (ValidReply M) _ _ ((mapR M roleMap.to
    (roles _ callee (roleMap.back r) (path ++ [.application key])
      (enterAll M roleMap r (fitAllRV M fits args)))).map (leaveAll M roleMap r))
  rw [Process.map_eq_bind, Process.every_bind, every_mapR_validReply]
  exact Process.every_mono _ _ (fun ys v => leaveAll_valid M roleMap r ys v) (fun _ h => h)
    (rcallees _ callee _ _ _ (enterAll_valid M roleMap r _ (fitAllRV_valid M fits args valid)))

private def validSetting {hs : Headers V} (catalog : FunctionContracts hs.fns) (r : Role)
    (definition : Key) (fns : FnTable M hs.fns) (roles : RTable M hs.protocols) :
    Setting (roleDialect V hs r) (RoleRaw V) where
  cfg := config catalog r definition []
  sem := roleSem M r fns roles
  notes := []
  permitted := ValidReply M
  R := roleReading M r
  Run := RoleReturns M r fns roles
  Valid := RoleValueValid M r
  undefined := (· = .undefined)
  domain := roleDomainLawful M r fns roles catalog.distinct
  F := []

private theorem rcallees_of_valid {headers : List (ProtocolHeader V)} {roles : RTable M headers}
    (h : RCalleesValid M roles) : RCallees M roles := by
  intro hdr callee j path args valid
  exact Process.Each.every
    (Process.Each.mono (permitted_implies_validReply M) (fun _ h => h) (fun _ h => h)
      (fun _ h => h) (Process.Each.of_every (h hdr callee j path args valid)))

private theorem observedOperand_valid {hs : Headers V} (catalog : FunctionContracts hs.fns)
    (r : Role) (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
    {ins res} (op : RoleOp V hs r ins res) {i} (observed : (rules catalog r).observedOperand op = some i)
    {key path} {args : HList (RV M r) ins} {ys : HList (RV M r) res}
    (ran : (roleOp M r fns roles key op path args).CanReturn (ValidReply M) ys)
    {x y} (src : ((roleSem M r fns roles).dyns args)[i]? = some x)
    (dst : ((roleSem M r fns roles).dyns ys)[0]? = some y) :
    (roleReading M r).Agrees x y := by
  suffices eq : heldValue M r x = heldValue M r y by
    exact ⟨by simp [roleReading, eq], by simp [roleReading, eq], eq⟩
  cases op with
  | keep holders same =>
      by_cases here : r ∈ holders
      · have atZero : 0 = i := Option.some.inj (by simpa only [rules, here, ↓reduceIte] using observed)
        subst i
        obtain ⟨v, rfl⟩ := HList.one args
        cases ran
        cases src
        cases dst
        simp [heldValue, here, same.mpr here, reveal_carry]
      · simp [rules, here] at observed
  | give kind getters here =>
      cases observed
      obtain ⟨v, rfl⟩ := HList.one args
      cases ran with
      | call _ _ _ next =>
          cases next
          cases src
          cases dst
          have resultHere := Holders.mem_ofList.mpr (List.mem_append_right getters here)
          simp [heldValue, here, resultHere, reveal_hide]
  | _ => cases observed

private theorem effect_valid {hs : Headers V} (catalog : FunctionContracts hs.fns) (r : Role)
    (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
    (callees : Callees M fns) (rcallees : RCalleesValid M roles)
    {ins outs} (op : RoleOp V hs r ins outs) (ordered : roleShared op = false)
    (key : Key) (path : List Frame) (args : HList (RV M r) ins)
    (valid : ∀ v ∈ (roleSem M r fns roles).dyns args, RoleValueValid M r v)
    (required : (rules catalog r).Required (roleSem M r fns roles) (roleReading M r)
      (RoleReturns M r fns roles) (RoleValueValid M r) op args) :
    let sem := roleSem M r fns roles
    (sem.op key op path args).Every (ValidReply M)
      (fun ys => (∀ v ∈ sem.dyns ys, RoleValueValid M r v) ∧
        (rules catalog r).Ensured sem (roleReading M r) (RoleReturns M r fns roles)
          (RoleValueValid M r) op args ys)
      (· ≠ .undefined) := by
  dsimp only
  cases op with
  | absent | keep => cases ordered
  | compute R op ins types mine here =>
      subst types
      have c := compute_corr M r fns roles here args
      have eff := (catalog.lawful M fns callees (fun _ _ => True)).effect op ordered key path _
        ((corr_valid c).mp valid) (localRequired mine c required)
      change Process.Every _ _ _ (localOp M fns op (HList.ofLocated M (revealAll M here args))) at eff
      change Process.Every _ _ _ ((liftLocal id (localOp M fns op
        (HList.ofLocated M (revealAll M here args)))).map _)
      cases ran : localOp M fns op (HList.ofLocated M (revealAll M here args)) with
      | done returned =>
          rw [ran] at eff
          obtain ⟨ok, ens⟩ := eff
          have c' : Corr M r ((roleSem M r fns roles).dyns (hideAll M r (HList.located M R returned)))
              ((localSem M hs.fns fns).dyns returned) := by
            rw [located_outputs]
            exact corr_liftAt mine _
          exact ⟨(corr_valid c').mpr ok, roleEnsured mine (corr_append c c') ens⟩
      | halt stop => rw [ran] at eff; exact eff
      | call impossible => cases impossible
  | give kind getters here =>
      obtain ⟨v, rfl⟩ := HList.one args
      intro _ _
      refine ⟨?_, fun _ h => nomatch h⟩
      intro d m
      obtain rfl := List.mem_singleton.mp m
      exact (valid_hide M r (Holders.mem_ofList.mpr (List.mem_append_right _ here)) _).mpr
        (valid _ (List.mem_singleton.mpr rfl) here)
  | get τ H kind giver getters mine =>
      intro x vr
      refine ⟨?_, fun _ h => nomatch h⟩
      intro d m
      obtain rfl := List.mem_singleton.mp m
      exact (valid_hide M r (Holders.mem_ofList.mpr (List.mem_append_left _ mine)) _).mpr vr
  | own kind hearers operands τ typed here =>
      intro x vr
      refine ⟨?_, fun _ h => nomatch h⟩
      intro d m
      obtain rfl := List.mem_singleton.mp m
      exact (valid_hide M r (Holders.mem_ofList.mpr (List.mem_cons_self ..)) _).mpr vr
  | hear kind owner hearers τ mine =>
      intro x vr
      refine ⟨?_, fun _ h => nomatch h⟩
      intro d m
      obtain rfl := List.mem_singleton.mp m
      exact (valid_hide M r (Holders.mem_ofList.mpr (List.mem_cons_of_mem _ mine)) _).mpr vr
  | apply callee peers distinct covers operands fits =>
      exact Process.every_mono _ _ (fun ys v => ⟨((roleSem M r fns roles).dyns_valid_iff ys).mpr v,
        fun _ h => nomatch h⟩) (fun _ h => h)
        (application_safe_valid M r fns roles rcallees callee peers distinct covers _ fits key path args
          (((roleSem M r fns roles).dyns_valid_iff args).mp valid))

private theorem role_begin_valid {hs : Headers V} (r : Role)
    (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
    (w : Holders) (key : Key) (path : List Frame) :
    ((roleSem M r fns roles).begin w key path).Every (ValidReply M)
      (fun n => RoleValueValid M r ⟨LTy.index w, n⟩) (fun stop => ¬ stop = Stop.undefined) := by
  show Process.Every _ _ _ (if r ∈ w then _ else _)
  split
  · next h =>
      intro n _
      exact (valid_hide M r (a := LTy.index w) h n).mpr trivial
  · next h => exact valid_out M r (a := LTy.index w) h _

private theorem role_settle_valid {hs : Headers V} (r : Role)
    (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
    (w : Holders) (key : Key) (path : List Frame) :
    ((roleSem M r fns roles).settle w key path).Every (ValidReply M)
      (fun _ => True) (fun stop => ¬ stop = Stop.undefined) := by
  show Process.Every _ _ _ (if r ∈ w then _ else _)
  split
  · intro _ _; trivial
  · trivial

private theorem validSettingLawful {hs : Headers V} (catalog : FunctionContracts hs.fns) (r : Role)
    (definition : Key) (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
    (callees : Callees M fns) (rcallees : RCalleesValid M roles) :
    (validSetting M catalog r definition fns roles).Lawful := by
  have base := RoleContracts.lawful catalog r M fns roles callees (rcallees_of_valid M rcallees)
  refine ⟨?_, (fun _ h => nomatch h), RoleContracts.requiresDefined catalog r definition [] M fns roles [] []⟩
  exact {
    observedOperand := fun {_ _} op {_} obs {_ _ _ _} ran {_ _} src dst =>
      observedOperand_valid M catalog r fns roles op obs ran src dst
    computes := base.computes
    functional := base.functional
    commutative := base.commutative
    toAssertionLaws := base.toAssertionLaws
    effect := fun op ord key path args val req =>
      effect_valid M catalog r fns roles callees rcallees op ord key path args val req
    condition := base.condition
    count := base.count
    pick := base.pick
    index := base.index
    indexAt := base.indexAt
    indexFromCount := base.indexFromCount
    indexNext := base.indexNext
    collect := base.collect
    begin := role_begin_valid M r fns roles
    settle := role_settle_valid M r fns roles
    stop := base.stop
  }

private theorem validReaderLawful {hs : Headers V} (catalog : FunctionContracts hs.fns) (r : Role)
    (definition : Key) (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
    (callees : Callees M fns) :
    (validSetting M catalog r definition fns roles).cfg.assertions.Lawful
      (validSetting M catalog r definition fns roles) :=
  roleAssertionTypes_lawful _ (assertionLaws catalog r M fns roles callees)
    (fun {_ _} op {_} printed => roleValueForm_written op printed)
    (fun passes _ typed => roleAssertionBool M fns roles passes typed)

private theorem checkedProjection_validReply {hs : Headers V} (catalog : FunctionContracts hs.fns)
    (r : Role) (header : ProtocolHeader V) {inputs : Names header.ins}
    (source : Prot V hs header inputs) (ok : ProtocolConditions header source)
    {bounds} (accepted : checkRole catalog r header (project r source) = .ok bounds)
    (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
    (callees : Callees M fns) (rcallees : RCalleesValid M roles)
    (path : List Frame) (values : HList (RV M r) header.ins) (valid : values.All (RV.Valid M r)) :
    ((project r source).denote (roleSem M r fns roles) path (Env.empty.extend inputs values)).Every
      (ValidReply M) (fun ys => ys.All (RV.Valid M r)) (· ≠ .undefined) := by
  let σ := validSetting M catalog r header.key fns roles
  have ⟨_, run⟩ := checkFacts_safe σ
    (validSettingLawful M catalog r header.key fns roles callees rcallees)
    (validReaderLawful M catalog r header.key fns roles callees)
    ⟨[], []⟩ inputs (project r source) bounds accepted (projectedAddresses_nodup r source ok.distinct)
    (fun _ _ h => nomatch h) path values (((roleSem M r fns roles).dyns_valid_iff values).mpr valid)
    (by simp [Contract.requires]) (noGivenFacts σ rfl _ _ _)
  exact Process.every_mono _ _ (fun ys kept => ((roleSem M r fns roles).dyns_valid_iff ys).mp kept.1)
    (fun _ h => h) run

theorem env_all_rv_valid {r : Role} {Γ : Ctx (LTy V)} {env : Env (RV M r) Γ}
    (hv : ∀ a (x : Var Γ a), RV.Valid M r a (env.get x)) :
    ∀ {items : List (LTy V)} (xs : HList (Var Γ) items), (env.all xs).All (RV.Valid M r)
  | [], .nil => trivial
  | _ :: _, .cons x rest => ⟨hv _ x, env_all_rv_valid hv rest⟩

private theorem outside_validReply {hs : Headers V} {parts : List Role} {r : Role}
    (outside : r ∉ parts) (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
    (rcallees : RCalleesValid M roles) :
    ∀ {Γ outs} (t : Term (protocolDialect V hs) Γ outs), Within parts t →
      ∀ path (env : Env (RV M r) Γ), (∀ τ (x : Var Γ τ), RV.Valid M r τ (env.get x)) →
      ((project r t).denote (roleSem M r fns roles) path env).Every (ValidReply M)
        (fun ys => ys.All (RV.Valid M r)) (· ≠ .undefined)
  | _, _, .ret xs, _, _, _, valid => env_all_rv_valid M valid xs
  | _, _, .op key o args results rest, w, path, env, valid => by
      have hTail := fun (ys : HList (RV M r) _) (v : ys.All (RV.Valid M r)) =>
        outside_validReply outside fns roles rcallees rest w.2 path _
          (Env.extend_preserves valid results ys v)
      cases o with
      | compute R op operands types held acts =>
          have no : r ∉ R := fun h => outside (w.1 r h)
          simp only [project, ProtocolOp.project, dite_eq_right no, Term.denote_op, Process.every_bind]
          exact hTail _ (nothings_valid M r _)
      | flow kind giver getters holds unique =>
          have ng : r ≠ giver := fun e => outside (e ▸ w.1.1)
          have ns : r ∉ getters := fun h => outside (w.1.2 r h)
          simp only [project, ProtocolOp.project, dite_eq_right ng, dite_eq_right ns, Term.denote_op,
            Process.every_bind]
          obtain ⟨x, rfl⟩ := HList.one args
          exact hTail _ ⟨(valid_carry M (by simp [Holders.mem_ofList, ns]) (env.get x)).mpr (valid _ x),
            trivial⟩
      | given kind owner hearers operands τ typed held unique =>
          have ng : r ≠ owner := fun e => outside (e ▸ w.1.1)
          have ns : r ∉ hearers := fun h => outside (w.1.2 r h)
          simp only [project, ProtocolOp.project, dite_eq_right ng, dite_eq_right ns, Term.denote_op,
            Process.every_bind]
          exact hTail _ (nothings_valid M r _)
      | narrow R among =>
          by_cases hIn : r ∈ R
          · simp only [project, ProtocolOp.project, dite_eq_left hIn, Term.denote_op, Process.every_bind]
            obtain ⟨x, rfl⟩ := HList.one args
            exact hTail _ ⟨(valid_carry M ⟨fun _ => hIn, fun _ => among r hIn⟩ (env.get x)).mpr
              (valid _ x), trivial⟩
          · simp only [project, ProtocolOp.project, dite_eq_right hIn, Term.denote_op, Process.every_bind]
            exact hTail _ (nothings_valid M r _)
      | apply callee peers distinct covers operands fits =>
          simp only [project, ProtocolOp.project, Term.denote_op, Process.every_bind]
          exact Process.every_mono _ _ hTail (fun _ h => h)
            (application_safe_valid M r fns roles rcallees callee peers distinct covers _ fits key
              path (env.all args) (env_all_rv_valid M valid args))
  | _, _, .guard _ ps _ _ _ rest, w, path, env, valid => by
      have no : r ∉ ps := fun h => outside (w.1 r h)
      simp only [project, dite_eq_right no]
      exact outside_validReply outside fns roles rcallees rest w.2 path env valid
  | _, _, .choose _ ps _ _ _ _ _ results rest, w, path, env, valid => by
      have no : r ∉ ps := fun h => outside (w.1 r h)
      simp only [project, dite_eq_right no, Term.denote_op, Process.every_bind]
      exact outside_validReply outside fns roles rcallees rest w.2.2.2 path _
        (Env.extend_preserves valid results _ (nothings_valid M r _))
  | _, _, .cases _ ps _ _ _ _ results rest, w, path, env, valid => by
      have no : r ∉ ps := fun h => outside (w.1 r h)
      simp only [project, dite_eq_right no, Term.denote_op, Process.every_bind]
      exact outside_validReply outside fns roles rcallees rest w.2.2 path _
        (Env.extend_preserves valid results _ (nothings_valid M r _))
  | _, _, .loop _ ps _ _ _ _ _ results rest, w, path, env, valid => by
      have no : r ∉ ps := fun h => outside (w.1 r h)
      simp only [project, dite_eq_right no, Term.denote_op, Process.every_bind]
      exact outside_validReply outside fns roles rcallees rest w.2.2 path _
        (Env.extend_preserves valid results _ (nothings_valid M r _))
  | _, _, .block _ _ body results rest, w, path, env, valid => by
      simp only [project, Term.denote_block, Process.every_bind]
      exact Process.every_mono _ _
        (fun ys v => outside_validReply outside fns roles rcallees rest w.2 path _
          (Env.extend_preserves valid results ys v))
        (fun _ h => h)
        (outside_validReply outside fns roles rcallees body w.1 _ env valid)
  | _, _, .attempt _ w0 _ inputs body results rest, w, path, env, valid => by
      have no : r ∉ w0 := fun h => outside (w.1 r h)
      simp only [project, Term.denote_attempt, roleSem, ite_eq_right no, Process.bind]
      rw [Process.every_bind]
      exact Process.every_mono _ _
        (fun ys v => outside_validReply outside fns roles rcallees rest w.2.2 path _
          (Env.extend_preserves valid results ys v))
        (fun _ h => h)
        (outside_validReply outside fns roles rcallees body w.2.1 path _
          (Env.extend_preserves valid inputs _ ⟨valid_out M r no _, trivial⟩))

private theorem checkedTables_validReply : ∀ {hs : Headers V} (defs : Defs V hs),
    (hs.fns.map (·.key)).Nodup → CheckedBodies defs →
    Callees M (Defs.fnTable M defs) ∧ RCalleesValid M (Defs.rTable M defs)
  | _, .nil, distinct, _ =>
      ⟨⟨distinct, (fun _ f => nomatch f), (fun _ f => nomatch f), (fun _ f => nomatch f)⟩,
       (fun _ p => nomatch p)⟩
  | _, .fn hdr inputs body ok rest _, distinct, checked => by
      obtain ⟨safe, earlier⟩ := checked
      have ⟨fns, roles⟩ := checkedTables_validReply rest (List.nodup_cons.mp distinct).2 earlier
      refine ⟨⟨distinct, ?_, ?_, Defs.fnTable_stops_undefined M _⟩, roles⟩
      · intro callee found
        cases found with
        | head => exact HeaderSummary.holds_tables (safe M _ fns)
        | tail found => exact HeaderSummary.holds_tables (fns.satisfies _ found)
      · intro callee found args outs valid ran
        cases found with
        | tail found => exact fns.keeps _ found args outs valid ran
        | head =>
            change body.denote (localSem M _ (Defs.fnTable M rest)) [] (Env.empty.extend inputs args) = .done outs at ran
            have kept := Term.denote_valid (Defs.fnTable M rest) fns.keeps body [] (Env.empty.extend inputs args)
              (Env.extend_valid (fun _ x => nomatch (Ctx.find?_empty x.name).symm.trans x.typed) inputs args valid)
            rw [ran] at kept
            exact kept
  | _, .protocol hdr inputs body ok rest, distinct, checked => by
      obtain ⟨⟨catalog, passes⟩, earlier⟩ := checked
      have ⟨fns, roles⟩ := checkedTables_validReply rest distinct earlier
      refine ⟨fns, ?_⟩
      intro callee found r path args valid
      cases found with
      | head =>
          by_cases declared : r ∈ List.range hdr.roles
          · obtain ⟨bounds, pass⟩ := passes r declared
            exact checkedProjection_validReply M catalog r hdr body ok pass
              (Defs.fnTable M rest) (Defs.rTable M rest) fns roles path args valid
          · exact outside_validReply M declared (Defs.fnTable M rest) (Defs.rTable M rest) roles
              body ok.within path _
              (Env.extend_preserves (fun _ x => nomatch (Ctx.find?_empty x.name).symm.trans x.typed)
                inputs args valid)
      | tail found => exact roles _ found r path args valid

unseal fnMeaning roleMeaning protocolMeaning in
/-- Every admitted role program never stops `.undefined` and returns valid values against ANY
valid reply (`ValidReply M`, not requiring coin-law support). -/
theorem rolesSafe_validReply {named : NamedProgram V} {assoc : Association} {a : Admitted V}
    (accepted : admit named assoc = .ok a) {hdr : ProtocolHeader V}
    (callee : Member a.program.headers.protocols hdr) (r : Role) (path : List Frame)
    (args : HList (RV M r) hdr.ins) (valid : args.All (RV.Valid M r)) :
    (roleMeaning M a.program callee r path args).Every (ValidReply M)
      (fun ys => ys.All (RV.Valid M r)) (· ≠ .undefined) := by
  have checked := admitFrom_accepted .empty [] named.definitions a.program a.annotation.bounds rfl
    (admit_ok accepted).1
  have roles := (checkedTables_validReply M a.program.defs
    (List.nodup_append.mp a.program.distinct).1 (acceptedBodies _ checked)).2
  exact roles hdr callee r path args valid

end ValidReplySafety

/-! ## `roleMeaning_validPayload`: outgoing effect payloads are valid -/

section ValidPayload

private theorem each_mapR_validPayload {B : Type} (ρ : Role → Role)
    {P : B → Prop} {R : Stop → Prop} :
    ∀ (p : Program M B),
      p.Each (ValidReply M) (ROp.ValidPayload M) P R →
      (mapR M ρ p).Each (ValidReply M) (ROp.ValidPayload M) P R
  | .done _, h => h
  | .halt _, h => h
  | .call (.give ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => each_mapR_validPayload ρ (k reply) (hk reply hr)⟩
  | .call (.get ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => each_mapR_validPayload ρ (k reply) (hk reply hr)⟩
  | .call (.own ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => each_mapR_validPayload ρ (k reply) (hk reply hr)⟩
  | .call (.hear ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => each_mapR_validPayload ρ (k reply) (hk reply hr)⟩
  | .call (.begin ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => each_mapR_validPayload ρ (k reply) (hk reply hr)⟩
  | .call (.settle ..) k, ⟨ho, hk⟩ => ⟨ho, fun reply hr => each_mapR_validPayload ρ (k reply) (hk reply hr)⟩

private theorem ofLocated_revealAll_valid {r : Role} :
    ∀ {items : List (LTy V)} (here : ∀ a ∈ items, r ∈ a.holders) (vs : HList (RV M r) items),
      vs.All (RV.Valid M r) → (HList.ofLocated M (revealAll M here vs)).All M.Valid
  | [], _, .nil, _ => trivial
  | a :: _, here, .cons _ vs, hv =>
      ⟨hv.1 (here a List.mem_cons_self),
       ofLocated_revealAll_valid (fun b hb => here b (List.mem_cons_of_mem _ hb)) vs hv.2⟩

private theorem computeArgs_revealAll_valid {r : Role} {operands : List (LTy V)}
    {ins : List V.Ty} (types : operands.map (·.ty) = ins) (here : ∀ a ∈ operands, r ∈ a.holders)
    (vs : HList (RV M r) operands) (hv : vs.All (RV.Valid M r)) :
    (computeArgs M types (revealAll M here vs)).All M.Valid := by
  subst types
  exact ofLocated_revealAll_valid M here vs hv

private theorem hideAll_located_valid {r : Role} (R : Holders) :
    ∀ {outs : List V.Ty} (vs : HList M.Val outs),
      vs.All M.Valid → (hideAll M r (HList.located M R vs)).All (RV.Valid M r)
  | [], .nil, _ => trivial
  | τ :: _, .cons v vs, hv => by
      refine ⟨?_, hideAll_located_valid R vs hv.2⟩
      intro hIn
      exact (BodyAnalysis.RoleContracts.valid_hide M r (a := ⟨τ, R⟩) hIn v).mpr hv.1 hIn

private theorem roleOp_validPayload {hs : Headers V} (r : Role)
    (fns : FnTable M hs.fns) (keeps : FnTable.KeepsValidity fns)
    (roles : RTable M hs.protocols)
    (rcallees : ∀ hdr (callee : Member hs.protocols hdr) (j : Role) (path : List Frame)
      (args : HList (RV M j) hdr.ins), args.All (RV.Valid M j) →
      (roles hdr callee j path args).Each (ValidReply M) (ROp.ValidPayload M)
        (fun ys => ys.All (RV.Valid M j)) (fun _ => True))
    {ins res : List (LTy V)} (key : Key) (o : RoleOp V hs r ins res) (path : List Frame)
    (args : HList (RV M r) ins) (hv : args.All (RV.Valid M r)) :
    (roleOp M r fns roles key o path args).Each (ValidReply M) (ROp.ValidPayload M)
      (fun ys => ys.All (RV.Valid M r)) (fun _ => True) := by
  cases o with
  | compute R op operands types mine here =>
      show ((liftLocal id (localOp M fns op (computeArgs M types (revealAll M here args)))).map
        (fun outs => hideAll M r (HList.located M R outs))).Each _ _ _ _
      rw [Process.Each.map_iff]
      cases hrun : localOp M fns op (computeArgs M types (revealAll M here args)) with
      | done outs =>
          have houts := localOp_valid fns keeps op _ outs
            (computeArgs_revealAll_valid M types here args hv) hrun
          exact hideAll_located_valid M R outs houts
      | halt _ => trivial
      | call op' _ => cases op'
  | absent items out => exact BodyAnalysis.RoleContracts.nothings_valid M r out
  | give kind getters here =>
      obtain ⟨v, rfl⟩ := HList.one args
      exact ⟨hv.1 here, fun _ _ => ⟨fun hIn =>
        (BodyAnalysis.RoleContracts.valid_hide M r hIn _).mpr (hv.1 here) hIn, trivial⟩⟩
  | get τ H kind giver getters mine =>
      exact ⟨trivial, fun x hx => ⟨fun hIn =>
        (BodyAnalysis.RoleContracts.valid_hide M r hIn _).mpr hx hIn, trivial⟩⟩
  | keep H same =>
      obtain ⟨v, rfl⟩ := HList.one args
      exact ⟨(BodyAnalysis.RoleContracts.valid_carry M same v).mpr hv.1, trivial⟩
  | own kind hearers operands τ typed here =>
      exact ⟨ofLocated_revealAll_valid M here args hv, fun x hx => ⟨fun hIn =>
        (BodyAnalysis.RoleContracts.valid_hide M r hIn _).mpr hx hIn, trivial⟩⟩
  | hear kind owner hearers τ mine =>
      exact ⟨trivial, fun x hx => ⟨fun hIn =>
        (BodyAnalysis.RoleContracts.valid_hide M r hIn _).mpr hx hIn, trivial⟩⟩
  | apply callee peers distinct covers operands fits =>
      let ρ := RoleMap.ofList peers distinct
      show ((mapR M ρ.to (roles _ callee (ρ.back r) (path ++ [.application key])
        (enterAll M ρ r (fitAllRV M fits args)))).map (leaveAll M ρ r)).Each _ _ _ _
      rw [Process.Each.map_iff]
      exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
        (fun ys hy => BodyAnalysis.RoleContracts.leaveAll_valid M ρ r ys hy) (fun _ _ => trivial)
        (each_mapR_validPayload M ρ.to _
          (rcallees _ callee _ _ _
            (BodyAnalysis.RoleContracts.enterAll_valid M ρ r _
              (BodyAnalysis.RoleContracts.fitAllRV_valid M fits args hv))))

private theorem env_extend_rv_valid {r : Role} {Γ : Ctx (LTy V)} {env : Env (RV M r) Γ}
    (hv : ∀ a (x : Var Γ a), RV.Valid M r a (env.get x)) :
    ∀ {items : List (LTy V)} (bound : Names items) (vals : HList (RV M r) items),
      vals.All (RV.Valid M r) → ∀ a (x : Var (Γ.extend bound) a),
      RV.Valid M r a ((env.extend bound vals).get x)
  | [], .nil, .nil, _, _, x => hv _ x
  | σ :: _, .cons n rest, .cons v vs, hvs, a, x =>
      env_extend_rv_valid (fun b y => by
        by_cases hEq : y.name = n
        · have hTy : σ = b := by
            have ht := y.typed; rw [Ctx.find?_insert, ite_eq_left hEq] at ht
            exact Option.some.inj ht
          subst hTy
          show RV.Valid M r σ ((env.insert n v) y.name σ y.typed)
          rw [eq_of_heq (Env.insert_at_bound env n v hEq y.typed)]
          exact hvs.1
        · show RV.Valid M r b ((env.insert n v) y.name b y.typed)
          rw [Env.insert_at_other env n v hEq y.typed]
          exact hv b ⟨y.name, by
            have ht := y.typed; rw [Ctx.find?_insert, ite_eq_right hEq] at ht; exact ht⟩)
        rest vs hvs.2 a x

private theorem pushAll_rv_valid {r : Role} :
    ∀ {each : List (LTy V)} {acc : HList (fun a => List (RV M r a)) each}
      {step : HList (RV M r) each} {k : Nat},
      HList.All (fun a xs => (∀ v ∈ xs, RV.Valid M r a v) ∧ xs.length = k) acc →
      step.All (RV.Valid M r) →
      HList.All (fun a xs => (∀ v ∈ xs, RV.Valid M r a v) ∧ xs.length = k + 1)
        (HList.push acc step)
  | [], .nil, .nil, _, _, _ => trivial
  | _ :: _, .cons xs rest, .cons v vs, _, hacc, hstep => by
      refine ⟨⟨fun w hw => ?_, by simp [hacc.1.2]⟩, pushAll_rv_valid hacc.2 hstep.2⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hstep.1
      · exact hacc.1.1 w hw

private theorem collected_rv_valid {hs : Headers V} (r : Role)
    (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
    (size : Option Nat) (count : Nat) (hsize : ∀ n, size = some n → count = n) :
    ∀ {each : List (LTy V)} (acc : HList (fun a => List (RV M r a)) each),
      HList.All (fun a xs => (∀ v ∈ xs, RV.Valid M r a v) ∧ xs.length = count) acc →
      ((roleSem M r fns roles).collected size acc).All (RV.Valid M r)
  | [], .nil, _ => trivial
  | a :: _, .cons xs rest, hacc =>
      ⟨BodyAnalysis.RoleContracts.role_collect M r fns roles size a xs.reverse
          (fun n hn => by rw [List.length_reverse]; exact hacc.1.2.trans (hsize n hn))
          (fun v hv => hacc.1.1 v (List.mem_reverse.mp hv)),
       collected_rv_valid r fns roles size count hsize rest hacc.2⟩

private theorem hlist_all_append {α : Type} {F : α → Type} {P : ∀ a, F a → Prop} :
    ∀ {as bs : List α} {xs : HList F as} {ys : HList F bs},
      xs.All P → ys.All P → (xs.append ys).All P
  | [], _, .nil, _, _, hy => hy
  | _ :: _, _, .cons _ _, _, hx, hy => ⟨hx.1, hlist_all_append hx.2 hy⟩

private theorem hlist_split_all {α : Type} {F : α → Type} {P : ∀ a, F a → Prop} :
    ∀ (as : List α) {bs : List α} (xs : HList F (as ++ bs)),
      xs.All P → (HList.split as xs).1.All P ∧ (HList.split as xs).2.All P
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: as, _, .cons _ rest, h =>
      let ih := hlist_split_all as rest h.2
      ⟨⟨h.1, ih.1⟩, ih.2⟩

private theorem iterate_each {σ : Type} {Inv : σ → Prop}
    {step : Nat → σ → Process (RSig M) Stop σ}
    (hstep : ∀ i s, Inv s → (step i s).Each (ValidReply M) (ROp.ValidPayload M) Inv (fun _ => True)) :
    ∀ (n i : Nat) (s : σ), Inv s →
      (Process.iterate n step i s).Each (ValidReply M) (ROp.ValidPayload M) Inv (fun _ => True)
  | 0, _, _, hs => hs
  | n + 1, i, s, hs => by
      simp only [Process.iterate]
      rw [Process.Each.bind_iff]
      exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
        (fun s' hs' => iterate_each hstep n (i + 1) s' hs') (fun _ _ => trivial)
        (hstep i s hs)

mutual
  private theorem term_role_validPayload {hs : Headers V} (r : Role)
      (fns : FnTable M hs.fns) (keeps : FnTable.KeepsValidity fns)
      (roles : RTable M hs.protocols)
      (rcallees : ∀ hdr (callee : Member hs.protocols hdr) (j : Role) (path : List Frame)
        (args : HList (RV M j) hdr.ins), args.All (RV.Valid M j) →
        (roles hdr callee j path args).Each (ValidReply M) (ROp.ValidPayload M)
          (fun ys => ys.All (RV.Valid M j)) (fun _ => True)) :
      ∀ {Γ outs} (t : Term (roleDialect V hs r) Γ outs) (path : List Frame) (env : Env (RV M r) Γ),
        (∀ a (x : Var Γ a), RV.Valid M r a (env.get x)) →
        (t.denote (roleSem M r fns roles) path env).Each (ValidReply M) (ROp.ValidPayload M)
          (fun ys => ys.All (RV.Valid M r)) (fun _ => True)
    | _, _, .ret exit, _, env, hv => env_all_rv_valid M hv exit
    | _, _, .op key o operands results rest, path, env, hv => by
        rw [Term.denote_op, Process.Each.bind_iff]
        exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun ys hys => term_role_validPayload r fns keeps roles rcallees rest path _
            (env_extend_rv_valid M hv results ys hys))
          (fun _ _ => trivial)
          (roleOp_validPayload M r fns keeps roles rcallees key o path (env.all operands)
            (env_all_rv_valid M hv operands))
    | _, _, .guard key w c ok why rest, path, env, hv => by
        rw [Term.denote_guard]
        cases (roleSem M r fns roles).holds ok (env.get c)
        · trivial
        · exact term_role_validPayload r fns keeps roles rcallees rest path env hv
    | _, _, .choose key w c ok gives onTrue onFalse results rest, path, env, hv => by
        rw [Term.denote_choose, Process.Each.bind_iff]
        have hArm : (bif (roleSem M r fns roles).holds ok (env.get c)
            then onTrue.denote (roleSem M r fns roles) path env
            else onFalse.denote (roleSem M r fns roles) path env).Each
           (ValidReply M) (ROp.ValidPayload M) (fun ys => ys.All (RV.Valid M r)) (fun _ => True) := by
          cases (roleSem M r fns roles).holds ok (env.get c)
          · exact term_role_validPayload r fns keeps roles rcallees onFalse path env hv
          · exact term_role_validPayload r fns keeps roles rcallees onTrue path env hv
        exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun ys hys => term_role_validPayload r fns keeps roles rcallees rest path _
            (env_extend_rv_valid M hv results ys hys))
          (fun _ _ => trivial) hArm
    | _, _, .cases key w x ok gives arms results rest, path, env, hv => by
        rw [Term.denote_cases, Process.Each.bind_iff]
        have hPick := BodyAnalysis.RoleContracts.role_pick M r fns roles ok (env.get x) (hv _ x)
        exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun ys hys => term_role_validPayload r fns keeps roles rcallees rest path _
            (env_extend_rv_valid M hv results ys hys))
          (fun _ _ => trivial)
          (arms_role_validPayload r fns keeps roles rcallees arms path env hv _ hPick)
    | _, _, .loop (carried := carried) (each := each) key w times gives initial inputs body results rest,
        path, env, hv => by
        rw [Term.denote_loop, Process.Each.bind_iff]
        let count := (roleSem M r fns roles).times times env
        have hEmpty : ∀ (es : List (LTy V)),
            HList.All (fun a xs => (∀ v ∈ xs, RV.Valid M r a v) ∧ xs.length = 0)
              (HList.empties (V := RV M r) es) := by
          intro es
          induction es with
          | nil => trivial
          | cons _ _ ih => exact ⟨⟨(fun _ h => nomatch h), rfl⟩, ih⟩
        have hIter : ∀ (n i : Nat) (s : (roleSem M r fns roles).LoopState carried each),
            s.1.All (RV.Valid M r) ∧
              HList.All (fun a xs => (∀ v ∈ xs, RV.Valid M r a v) ∧ xs.length = i) s.2 →
            (Process.iterate n ((roleSem M r fns roles).loopStep w inputs
              (fun at_ inside => body.denote (roleSem M r fns roles) at_ inside) key path env) i s).Each
              (ValidReply M) (ROp.ValidPayload M)
              (fun st => st.1.All (RV.Valid M r) ∧
                HList.All (fun a xs => (∀ v ∈ xs, RV.Valid M r a v) ∧ xs.length = i + n) st.2)
              (fun _ => True) := by
          intro n
          induction n with
          | zero => intro i s hs; exact hs
          | succ m ih =>
              intro i s hs
              simp only [Process.iterate, Semantics.loopStep]
              rw [Process.Each.bind_iff, Process.Each.bind_iff]
              have hIdx : RV.Valid M r (LTy.index w) ((roleSem M r fns roles).index w i) := by
                intro hIn
                exact (BodyAnalysis.RoleContracts.valid_hide M r (a := LTy.index w) hIn i).mpr trivial hIn
              have hBody := term_role_validPayload r fns keeps roles rcallees body
                (path ++ [.iteration key i]) _
                (env_extend_rv_valid M hv inputs (.cons ((roleSem M r fns roles).index w i) s.1)
                  ⟨hIdx, hs.1⟩)
              exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
                (fun ys hys => by
                  have hsp := hlist_split_all carried ys hys
                  have hst' := ih (i + 1) ((HList.split carried ys).1, s.2.push (HList.split carried ys).2)
                    ⟨hsp.1, pushAll_rv_valid M hs.2 hsp.2⟩
                  simpa [Process.Each, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hst')
                (fun _ _ => trivial) hBody
        have hRun := hIter count 0 (env.all initial, HList.empties each)
          ⟨env_all_rv_valid M hv initial, hEmpty each⟩
        refine Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun st hst => term_role_validPayload r fns keeps roles rcallees rest path _
            (env_extend_rv_valid M hv results _
              (hlist_all_append hst.1
                (collected_rv_valid M r fns roles times.size count
                  (by
                    intro n hn
                    cases times with
                    | fixed m => cases hn; rfl
                    | value _ _ => cases hn)
                  st.2 (by simpa using hst.2)))))
          (fun _ _ => trivial) hRun
    | _, _, .block key number body results rest, path, env, hv => by
        rw [Term.denote_block, Process.Each.bind_iff]
        exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun ys hys => term_role_validPayload r fns keeps roles rcallees rest path _
            (env_extend_rv_valid M hv results ys hys))
          (fun _ _ => trivial)
          (term_role_validPayload r fns keeps roles rcallees body (path ++ [.iteration key number]) env hv)
    | _, _, .attempt key w owns inputs body results rest, path, env, hv => by
        rw [Term.denote_attempt, Process.Each.bind_iff]
        have hBeg : ((roleSem M r fns roles).begin w key path).Each (ValidReply M)
            (ROp.ValidPayload M) (fun n => RV.Valid M r (LTy.index w) n) (fun _ => True) := by
          show Process.Each (S := RSig M) _ _ _ _ (if r ∈ w then _ else _)
          split
          · next hIn =>
              refine ⟨trivial, fun n _ => ?_⟩
              exact (BodyAnalysis.RoleContracts.valid_hide M r (a := LTy.index w) hIn n).mpr trivial
          · next hOut => exact BodyAnalysis.RoleContracts.valid_out M r (a := LTy.index w) hOut _
        have hSet : ((roleSem M r fns roles).settle w key path).Each (ValidReply M)
            (ROp.ValidPayload M) (fun _ => True) (fun _ => True) := by
          show Process.Each (S := RSig M) _ _ _ _ (if r ∈ w then _ else _)
          split
          · exact ⟨trivial, fun _ _ => trivial⟩
          · trivial
        exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun n hn => by
            rw [Process.Each.bind_iff]
            exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
              (fun ys hys => by
                rw [Process.Each.bind_iff]
                exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
                  (fun _ _ => term_role_validPayload r fns keeps roles rcallees rest path _
                    (env_extend_rv_valid M hv results ys hys))
                  (fun _ _ => trivial) hSet)
              (fun _ _ => trivial)
              (term_role_validPayload r fns keeps roles rcallees body path _
                (env_extend_rv_valid M hv inputs (.cons n .nil) ⟨hn, trivial⟩)))
          (fun _ _ => trivial) hBeg
  private theorem arms_role_validPayload {hs : Headers V} (r : Role)
      (fns : FnTable M hs.fns) (keeps : FnTable.KeepsValidity fns)
      (roles : RTable M hs.protocols)
      (rcallees : ∀ hdr (callee : Member hs.protocols hdr) (j : Role) (path : List Frame)
        (args : HList (RV M j) hdr.ins), args.All (RV.Valid M j) →
        (roles hdr callee j path args).Each (ValidReply M) (ROp.ValidPayload M)
          (fun ys => ys.All (RV.Valid M j)) (fun _ => True)) :
      ∀ {Γ mid payloads} (arms : Arms (roleDialect V hs r) Γ mid payloads)
        (path : List Frame) (env : Env (RV M r) Γ),
        (∀ a (x : Var Γ a), RV.Valid M r a (env.get x)) →
        (p : Pick (RV M r) payloads) → p.All (RV.Valid M r) →
        (arms.denote (roleSem M r fns roles) path env p).Each (ValidReply M)
          (ROp.ValidPayload M) (fun ys => ys.All (RV.Valid M r)) (fun _ => True)
    | _, _, _, .nil, _, _, _, p, _ => nomatch p
    | _, _, _, .cons inputs arm _, path, env, hv, .here v, hp =>
        term_role_validPayload r fns keeps roles rcallees arm path (env.extend inputs (.cons v .nil))
          (env_extend_rv_valid M hv inputs (.cons v .nil) ⟨hp, trivial⟩)
    | _, _, _, .cons _ _ rest, path, env, hv, .there p, hp =>
        arms_role_validPayload r fns keeps roles rcallees rest path env hv p hp
end

private theorem defs_rTable_validPayload :
    ∀ {hs : Headers V} (defs : Defs V hs),
      FnTable.KeepsValidity (Defs.fnTable M defs) →
      ∀ hdr (callee : Member hs.protocols hdr) (r : Role) (path : List Frame)
        (args : HList (RV M r) hdr.ins), args.All (RV.Valid M r) →
        (Defs.rTable M defs hdr callee r path args).Each (ValidReply M) (ROp.ValidPayload M)
          (fun ys => ys.All (RV.Valid M r)) (fun _ => True)
  | _, .nil, _, _, p, _, _, _, _ => nomatch p
  | _, .fn _ _ _ _ rest _, keeps, hdr, callee, r, path, args, hv =>
      defs_rTable_validPayload rest (fun h f => keeps h (.tail f)) hdr callee r path args hv
  | _, .protocol hdr inputs body _ rest, keeps, _, callee, r, path, args, hv => by
      cases callee with
      | head =>
          exact term_role_validPayload M r (Defs.fnTable M rest) keeps (Defs.rTable M rest)
            (defs_rTable_validPayload rest keeps) (project r body) path _
            (env_extend_rv_valid M (fun _ x => nomatch (Ctx.find?_empty x.name).symm.trans x.typed)
              inputs args hv)
      | tail callee => exact defs_rTable_validPayload rest keeps _ callee r path args hv

unseal fnMeaning roleMeaning protocolMeaning in
/-- Every outgoing `.give` and `.own` payload emitted by an admitted role program on valid inputs
and valid replies is valid in `M`. -/
theorem roleMeaning_validPayload (a : Admitted V) {hdr : ProtocolHeader V}
    (callee : Member a.program.headers.protocols hdr) (r : Role) (path : List Frame)
    (args : HList (RV M r) hdr.ins) (valid : args.All (RV.Valid M r)) :
    (roleMeaning M a.program callee r path args).Each (ValidReply M) (ROp.ValidPayload M)
      (fun ys => ys.All (RV.Valid M r)) (fun _ => True) :=
  defs_rTable_validPayload M a.program.defs (a.assured M).2.1 hdr callee r path args valid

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
