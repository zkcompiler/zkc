module

public import Zkc.Core.Scheme.Proof.RoleProcess
import Zkc.Core.Facts.Contracts.ProjectedControl
import Zkc.Core.Facts.Contracts.ProjectedOperations
import Zkc.Core.Meaning.ShapeEvents
import Zkc.Core.Program.ContextLemmas
import Zkc.Core.Program.OccurrenceLemmas

public section

/-!
Outgoing payload validity (`roleMeaning_validPayload`) and shape-event matching of a role's
program (`roleMeaning_matchesShape`) for admitted programs. The protocol's own events are with
its meaning (`Zkc/Core/Meaning/ShapeEvents.lean`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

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

/-! ## `roleMeaning_matchesShape`: every emitted effect matches `hdr.shape.events` -/

end ValidPayload

section ShapeMatch

/-- A single role effect matches a `ShapeEvent` at role `r`. -/
@[expose] def ROp.MatchesShapeEvent (r : Role) (e : ShapeEvent V) : ROp M → Prop
  | .give kind getters at_ τ _ => e.site = at_.site ∧ e.τ = τ ∧ e.cls = .flow kind r getters
  | .get kind giver at_ τ =>
      giver ≠ r ∧ e.site = at_.site ∧ e.τ = τ ∧ ∃ getters, r ∈ getters ∧ e.cls = .flow kind giver getters
  | .own kind hearers at_ ins _ τ =>
      e.site = at_.site ∧ e.τ = τ ∧ e.cls = .given kind r hearers ∧ kind.Typed ins τ
  | .hear kind owner at_ τ =>
      owner ≠ r ∧ e.site = at_.site ∧ e.τ = τ ∧ ∃ hearers, r ∈ hearers ∧ e.cls = .given kind owner hearers
  | .begin _ => True
  | .settle _ => True

/-- Every non-attempt effect matches some event in `events` for role `r`. -/
@[expose] def ROp.MatchesShape (r : Role) (events : List (ShapeEvent V)) : ROp M → Prop
  | .begin _ => True
  | .settle _ => True
  | op => ∃ e ∈ events, ROp.MatchesShapeEvent M r e op

private theorem each_mapR_shape {B : Type} (ρ : RoleMap) (r : Role)
    (events : List (ShapeEvent V)) (events' : List (ShapeEvent V))
    (hMap : ∀ e ∈ events, ⟨e.site, e.cls.rename ρ.to, e.τ⟩ ∈ events') :
    ∀ (p : Program M B),
      p.Each (fun _ _ => True) (ROp.MatchesShape M (ρ.back r) events) (fun _ => True) (fun _ => True) →
      (mapR M ρ.to p).Each (fun _ _ => True) (ROp.MatchesShape M r events') (fun _ => True) (fun _ => True)
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call (.give kind getters at_ τ x) k, ⟨ho, hk⟩ =>
      let ⟨e, he, hSite, hTy, hCls⟩ := ho
      ⟨⟨⟨e.site, e.cls.rename ρ.to, e.τ⟩, hMap e he, hSite, hTy, by
          simp only [hCls, EventClass.rename, ρ.right r]⟩,
        fun u _ => each_mapR_shape ρ r events events' hMap (k u) (hk u trivial)⟩
  | .call (.get kind giver at_ τ) k, ⟨ho, hk⟩ =>
      let ⟨e, he, hNe, hSite, hTy, getters, hrIn, hCls⟩ := ho
      ⟨⟨⟨e.site, e.cls.rename ρ.to, e.τ⟩, hMap e he,
          fun heq => hNe (by have := congrArg ρ.back heq; rwa [ρ.left giver] at this),
          hSite, hTy, getters.map ρ.to,
          List.mem_map.mpr ⟨ρ.back r, hrIn, ρ.right r⟩, by simp only [hCls, EventClass.rename]⟩,
        fun y _ => each_mapR_shape ρ r events events' hMap (k y) (hk y trivial)⟩
  | .call (.own kind hearers at_ ins payload τ) k, ⟨ho, hk⟩ =>
      let ⟨e, he, hSite, hTy, hCls, hTyped⟩ := ho
      ⟨⟨⟨e.site, e.cls.rename ρ.to, e.τ⟩, hMap e he, hSite, hTy, by
          simp only [hCls, EventClass.rename, ρ.right r], hTyped⟩,
        fun y _ => each_mapR_shape ρ r events events' hMap (k y) (hk y trivial)⟩
  | .call (.hear kind owner at_ τ) k, ⟨ho, hk⟩ =>
      let ⟨e, he, hNe, hSite, hTy, hearers, hrIn, hCls⟩ := ho
      ⟨⟨⟨e.site, e.cls.rename ρ.to, e.τ⟩, hMap e he,
          fun heq => hNe (by have := congrArg ρ.back heq; rwa [ρ.left owner] at this),
          hSite, hTy, hearers.map ρ.to,
          List.mem_map.mpr ⟨ρ.back r, hrIn, ρ.right r⟩, by simp only [hCls, EventClass.rename]⟩,
        fun y _ => each_mapR_shape ρ r events events' hMap (k y) (hk y trivial)⟩
  | .call (.begin _) k, ⟨_, hk⟩ =>
      ⟨trivial, fun n _ => each_mapR_shape ρ r events events' hMap (k n) (hk n trivial)⟩
  | .call (.settle _) k, ⟨_, hk⟩ =>
      ⟨trivial, fun u _ => each_mapR_shape ρ r events events' hMap (k u) (hk u trivial)⟩

private theorem matchesShape_mono (r : Role) {ev₁ ev₂ : List (ShapeEvent V)}
    (hSub : ∀ e ∈ ev₁, e ∈ ev₂) {op : ROp M}
    (h : ROp.MatchesShape M r ev₁ op) : ROp.MatchesShape M r ev₂ op := by
  cases op with
  | «begin» | settle => trivial
  | give | get | own | hear =>
      obtain ⟨e, he, hm⟩ := h
      exact ⟨e, hSub e he, hm⟩

private theorem iterate_each_true {σ : Type} {opOk : ROp M → Prop}
    {step : Nat → σ → Process (RSig M) Stop σ}
    (hstep : ∀ i s, (step i s).Each (fun _ _ => True) opOk (fun _ => True) (fun _ => True)) :
    ∀ (n i : Nat) (s : σ),
      (Process.iterate n step i s).Each (fun _ _ => True) opOk (fun _ => True) (fun _ => True)
  | 0, _, _ => trivial
  | n + 1, i, s => by
      simp only [Process.iterate]
      rw [Process.Each.bind_iff]
      exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
        (fun s' _ => iterate_each_true hstep n (i + 1) s') (fun _ _ => trivial)
        (hstep i s)

private theorem liftLocal_each_true {A : Type} {opOk : ROp M → Prop} (p : Local A) :
    (liftLocal (S := RSig M) id p).Each (fun _ _ => True) opOk (fun _ => True) (fun _ => True) := by
  cases p with
  | done _ => trivial
  | halt _ => trivial
  | call op _ => cases op

private theorem project_matchesShape {hs : Headers V} (r : Role)
    (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
    (hProt : ∀ hdr ∈ hs.protocols, ∀ e ∈ hdr.shape.events [] id, e.cls.AllIn (List.range hdr.roles))
    (hCallee : ∀ hdr (callee : Member hs.protocols hdr) (j : Role) (path : List Frame)
      (args : HList (RV M j) hdr.ins),
      (roles hdr callee j path args).Each (fun _ _ => True)
        (ROp.MatchesShape M j (hdr.shape.events (Frame.applications path) id))
        (fun _ => True) (fun _ => True)) :
    ∀ {Γ outs} (t : Term (protocolDialect V hs) Γ outs) (path : List Frame) (env : Env (RV M r) Γ),
      ((project r t).denote (roleSem M r fns roles) path env).Each (fun _ _ => True)
        (ROp.MatchesShape M r ((shapeOf t).events (Frame.applications path) id))
        (fun _ => True) (fun _ => True)
  | _, _, .ret _, _, _ => trivial
  | _, _, .op key o args results rest, path, env => by
      have hRest := fun (ys : HList (RV M r) _) =>
        project_matchesShape r fns roles hProt hCallee rest path (env.extend results ys)
      cases o with
      | compute R op operands types held acts =>
          by_cases hIn : r ∈ R
          · simp only [project, ProtocolOp.project, dite_eq_left hIn, Term.denote_op, Process.Each.bind_iff]
            show Process.Each (S := RSig M) _ _ _ _ ((liftLocal id _).map _)
            rw [Process.Each.map_iff]
            exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
              (fun ys _ => hRest _) (fun _ _ => trivial) (liftLocal_each_true M _)
          · simp only [project, ProtocolOp.project, dite_eq_right hIn, Term.denote_op, Process.Each.bind_iff]
            exact hRest _
      | narrow R among =>
          by_cases hIn : r ∈ R
          · simp only [project, ProtocolOp.project, dite_eq_left hIn, Term.denote_op, Process.Each.bind_iff]
            obtain ⟨x, rfl⟩ := HList.one args
            exact hRest _
          · simp only [project, ProtocolOp.project, dite_eq_right hIn, Term.denote_op, Process.Each.bind_iff]
            exact hRest _
      | flow kind giver getters holds unique =>
          by_cases hg : r = giver
          · subst hg
            simp only [project, ProtocolOp.project, dite_true, Term.denote_op, Process.Each.bind_iff]
            obtain ⟨x, rfl⟩ := HList.one args
            refine ⟨⟨⟨⟨Frame.applications path, key⟩, (EventClass.flow kind r getters).rename id, _⟩,
              List.mem_cons_self, rfl, rfl, eventClass_rename_id (.flow kind r getters)⟩, fun _ _ => ?_⟩
            exact Process.Each.mono (fun _ _ h => h)
              (fun _ h => matchesShape_mono M r (fun e he => List.mem_cons_of_mem _ he) h)
              (fun _ _ => trivial) (fun _ _ => trivial) (hRest _)
          · by_cases hm : r ∈ getters
            · simp only [project, ProtocolOp.project, dite_eq_right hg, dite_eq_left hm,
                Term.denote_op, Process.Each.bind_iff]
              refine ⟨⟨⟨⟨Frame.applications path, key⟩, (EventClass.flow kind giver getters).rename id, _⟩,
                List.mem_cons_self, Ne.symm hg, rfl, rfl, getters, hm, eventClass_rename_id (.flow kind giver getters)⟩, fun _ _ => ?_⟩
              exact Process.Each.mono (fun _ _ h => h)
                (fun _ h => matchesShape_mono M r (fun e he => List.mem_cons_of_mem _ he) h)
                (fun _ _ => trivial) (fun _ _ => trivial) (hRest _)
            · simp only [project, ProtocolOp.project, dite_eq_right hg, dite_eq_right hm,
                Term.denote_op, Process.Each.bind_iff]
              obtain ⟨x, rfl⟩ := HList.one args
              exact Process.Each.mono (fun _ _ h => h)
                (fun _ h => matchesShape_mono M r (fun e he => List.mem_cons_of_mem _ he) h)
                (fun _ _ => trivial) (fun _ _ => trivial) (hRest _)
      | given kind owner hearers operands τ typed held unique =>
          by_cases ho : r = owner
          · subst ho
            simp only [project, ProtocolOp.project, dite_true, Term.denote_op, Process.Each.bind_iff]
            refine ⟨⟨⟨⟨Frame.applications path, key⟩, (EventClass.given kind r hearers).rename id, τ⟩,
              List.mem_cons_self, rfl, rfl, eventClass_rename_id (.given kind r hearers), typed⟩, fun _ _ => ?_⟩
            exact Process.Each.mono (fun _ _ h => h)
              (fun _ h => matchesShape_mono M r (fun e he => List.mem_cons_of_mem _ he) h)
              (fun _ _ => trivial) (fun _ _ => trivial) (hRest _)
          · by_cases hh : r ∈ hearers
            · simp only [project, ProtocolOp.project, dite_eq_right ho, dite_eq_left hh,
                Term.denote_op, Process.Each.bind_iff]
              refine ⟨⟨⟨⟨Frame.applications path, key⟩, (EventClass.given kind owner hearers).rename id, τ⟩,
                List.mem_cons_self, Ne.symm ho, rfl, rfl, hearers, hh, eventClass_rename_id (.given kind owner hearers)⟩, fun _ _ => ?_⟩
              exact Process.Each.mono (fun _ _ h => h)
                (fun _ h => matchesShape_mono M r (fun e he => List.mem_cons_of_mem _ he) h)
                (fun _ _ => trivial) (fun _ _ => trivial) (hRest _)
            · simp only [project, ProtocolOp.project, dite_eq_right ho, dite_eq_right hh,
                Term.denote_op, Process.Each.bind_iff]
              exact Process.Each.mono (fun _ _ h => h)
                (fun _ h => matchesShape_mono M r (fun e he => List.mem_cons_of_mem _ he) h)
                (fun _ _ => trivial) (fun _ _ => trivial) (hRest _)
      | @apply hdr callee peers distinct covers operands fits =>
          simp only [project, ProtocolOp.project, Term.denote_op, Process.Each.bind_iff]
          let ρ := RoleMap.ofList peers distinct
          have hApp : Frame.applications (path ++ [.application key]) = Frame.applications path ++ [key] := by
            rw [Frame.applications_append]; rfl
          have hCall := hCallee hdr callee (ρ.back r) (path ++ [.application key])
            (enterAll M ρ r (fitAllRV M fits (env.all args)))
          rw [hApp] at hCall
          have hMap : ∀ e ∈ hdr.shape.events (Frame.applications path ++ [key]) id,
              ⟨e.site, e.cls.rename ρ.to, e.τ⟩ ∈
                ((shapeOf (.op key (.apply callee peers distinct covers _ fits) args results rest)).events
                  (Frame.applications path) id) := by
            intro e he
            simp only [shapeOf, ProtocolOp.shape, Shape.events, List.mem_append]
            left
            rw [shape_events_map] at he ⊢
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
            refine List.mem_map.mpr ⟨e0, he0, ?_⟩
            have hall := hProt hdr (Member.mem callee) e0 he0
            have hCong := eventClass_rename_congr (parts := List.range hdr.roles)
              (f := fun j => peers.getD j j) (g := ρ.to) (fun j hj => by
                have hlt : j < peers.length := covers.symm ▸ List.mem_range.mp hj
                rw [list_getD_of_lt peers j j hlt, RoleMap.ofList_to peers distinct j hlt]) hall
            simp only [eventClass_rename_id]
            exact congrArg (fun c => ShapeEvent.mk _ c e0.τ) hCong
          have hMapped := each_mapR_shape M ρ r _ _ hMap _ hCall
          show Process.Each (S := RSig M) _ _ _ _ (Process.map (leaveAll M ρ r) _)
          rw [Process.Each.map_iff]
          exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
            (fun ys _ => Process.Each.mono (fun _ _ h => h)
              (fun _ h => matchesShape_mono M r (fun e he => by
                simp only [shapeOf, ProtocolOp.shape, Shape.events, List.mem_append]
                exact .inr he) h)
              (fun _ _ => trivial) (fun _ _ => trivial) (hRest _))
            (fun _ _ => trivial) hMapped
  | _, _, .guard key ps c ok why rest, path, env => by
      by_cases hIn : r ∈ ps
      · simp only [project, dite_eq_left hIn, Term.denote_guard]
        cases asBool M ok.1 (reveal M (ok.2.1 r hIn) (env.get c))
        · trivial
        · exact project_matchesShape r fns roles hProt hCallee rest path env
      · simp only [project, dite_eq_right hIn]
        exact project_matchesShape r fns roles hProt hCallee rest path env
  | _, _, .choose key ps c ok gives onTrue onFalse results rest, path, env => by
      have hRest := fun (ys : HList (RV M r) _) =>
        Process.Each.mono (fun _ _ h => h)
          (fun _ h => matchesShape_mono M r
            (ev₂ := (shapeOf (.choose key ps c ok gives onTrue onFalse results rest)).events
              (Frame.applications path) id)
            (fun e he => by simp only [shapeOf, Shape.events, List.mem_append]; exact .inr he) h)
          (fun _ _ => trivial) (fun _ _ => trivial)
          (project_matchesShape r fns roles hProt hCallee rest path (env.extend results ys))
      by_cases hIn : r ∈ ps
      · simp only [project, dite_eq_left hIn, Term.denote_choose, Process.Each.bind_iff]
        cases asBool M ok.1 (reveal M (ok.2.1 r hIn) (env.get c))
        · exact Process.Each.mono (fun _ _ h => h)
            (fun _ h => matchesShape_mono M r (fun e he => by
              simp only [shapeOf, Shape.events, Shapes.events, List.append_nil, List.mem_append]
              exact .inl (.inr he)) h)
            (fun ys _ => hRest ys) (fun _ _ => trivial)
            (project_matchesShape r fns roles hProt hCallee onFalse path env)
        · exact Process.Each.mono (fun _ _ h => h)
            (fun _ h => matchesShape_mono M r (fun e he => by
              simp only [shapeOf, Shape.events, Shapes.events, List.append_nil, List.mem_append]
              exact .inl (.inl he)) h)
            (fun ys _ => hRest ys) (fun _ _ => trivial)
            (project_matchesShape r fns roles hProt hCallee onTrue path env)
      · simp only [project, dite_eq_right hIn, Term.denote_op, Process.Each.bind_iff]
        exact hRest _
  | _, _, .cases key ps x ok gives arms results rest, path, env => by
      have hRest := fun (ys : HList (RV M r) _) =>
        Process.Each.mono (fun _ _ h => h)
          (fun _ h => matchesShape_mono M r
            (ev₂ := (shapeOf (.cases key ps x ok gives arms results rest)).events
              (Frame.applications path) id)
            (fun e he => by simp only [shapeOf, Shape.events, List.mem_append]; exact .inr he) h)
          (fun _ _ => trivial) (fun _ _ => trivial)
          (project_matchesShape r fns roles hProt hCallee rest path (env.extend results ys))
      by_cases hIn : r ∈ ps
      · simp only [project, dite_eq_left hIn, Term.denote_cases, Process.Each.bind_iff]
        exact Process.Each.mono (fun _ _ h => h)
          (fun _ h => matchesShape_mono M r (fun e he => by
            simp only [shapeOf, Shape.events, List.mem_append]; exact .inl he) h)
          (fun ys _ => hRest ys) (fun _ _ => trivial)
          (projectArms_matchesShape r fns roles hProt hCallee arms path env _)
      · simp only [project, dite_eq_right hIn, Term.denote_op, Process.Each.bind_iff]
        exact hRest _
  | _, _, .loop key ps times gives init inputs body results rest, path, env => by
      have hRest := fun (ys : HList (RV M r) _) =>
        Process.Each.mono (fun _ _ h => h)
          (fun _ h => matchesShape_mono M r
            (ev₂ := (shapeOf (.loop key ps times gives init inputs body results rest)).events
              (Frame.applications path) id)
            (fun e he => by simp only [shapeOf, Shape.events, List.mem_append]; exact .inr he) h)
          (fun _ _ => trivial) (fun _ _ => trivial)
          (project_matchesShape r fns roles hProt hCallee rest path (env.extend results ys))
      by_cases hIn : r ∈ ps
      · simp only [project, dite_eq_left hIn]
        have hLoopStep : ∀ i st,
            ((roleSem M r fns roles).loopStep ps inputs
              (fun at_ inside => (project r body).denote (roleSem M r fns roles) at_ inside)
              key path env i st).Each (fun _ _ => True)
              (ROp.MatchesShape M r ((shapeOf body).events (Frame.applications path) id))
              (fun _ => True) (fun _ => True) := by
          intro i st
          simp only [Semantics.loopStep]
          rw [Process.Each.bind_iff]
          have hApp : Frame.applications (path ++ [.iteration key i]) = Frame.applications path := by
            rw [Frame.applications_append]; simp [Frame.applications]
          have hb := project_matchesShape r fns roles hProt hCallee body (path ++ [.iteration key i])
            (env.extend inputs (.cons ((roleSem M r fns roles).index ps i) st.1))
          rwa [hApp] at hb
        cases times with
        | fixed n =>
            simp only [projectLoop]
            erw [Term.denote_loop, Process.Each.bind_iff]
            exact Process.Each.mono (fun _ _ h => h)
              (fun _ h => matchesShape_mono M r (fun e he => by
                simp only [shapeOf, Shape.events, List.mem_append]; exact .inl he) h)
              (fun st _ => hRest _) (fun _ _ => trivial)
              (iterate_each_true M hLoopStep _ 0 _)
        | value c ok =>
            simp only [projectLoop]
            erw [Term.denote_loop, Process.Each.bind_iff]
            exact Process.Each.mono (fun _ _ h => h)
              (fun _ h => matchesShape_mono M r (fun e he => by
                simp only [shapeOf, Shape.events, List.mem_append]; exact .inl he) h)
              (fun st _ => hRest _) (fun _ _ => trivial)
              (iterate_each_true M hLoopStep _ 0 _)
      · simp only [project, dite_eq_right hIn, Term.denote_op, Process.Each.bind_iff]
        exact hRest _
  | _, _, .block key number body results rest, path, env => by
      simp only [project, Term.denote_block, Process.Each.bind_iff]
      have hApp : Frame.applications (path ++ [.iteration key number]) = Frame.applications path := by
        rw [Frame.applications_append]; simp [Frame.applications]
      have hb := project_matchesShape r fns roles hProt hCallee body (path ++ [.iteration key number]) env
      rw [hApp] at hb
      exact Process.Each.mono (fun _ _ h => h)
        (fun _ h => matchesShape_mono M r (fun e he => by
          simp only [shapeOf, Shape.events, List.mem_append]; exact .inl he) h)
        (fun ys _ => Process.Each.mono (fun _ _ h => h)
          (fun _ h => matchesShape_mono M r (fun e he => by
            simp only [shapeOf, Shape.events, List.mem_append]; exact .inr he) h)
          (fun _ _ => trivial) (fun _ _ => trivial)
          (project_matchesShape r fns roles hProt hCallee rest path (env.extend results ys)))
        (fun _ _ => trivial) hb
  | _, _, .attempt key w owns inputs body results rest, path, env => by
      simp only [project, Term.denote_attempt, Process.Each.bind_iff]
      have hBeg : ((roleSem M r fns roles).begin w key path).Each (fun _ _ => True)
          (ROp.MatchesShape M r ((shapeOf (.attempt key w owns inputs body results rest)).events
            (Frame.applications path) id)) (fun _ => True) (fun _ => True) := by
        show Process.Each (S := RSig M) _ _ _ _ (if r ∈ w then _ else _)
        split
        · exact ⟨trivial, fun _ _ => trivial⟩
        · trivial
      have hSet : ((roleSem M r fns roles).settle w key path).Each (fun _ _ => True)
          (ROp.MatchesShape M r ((shapeOf (.attempt key w owns inputs body results rest)).events
            (Frame.applications path) id)) (fun _ => True) (fun _ => True) := by
        show Process.Each (S := RSig M) _ _ _ _ (if r ∈ w then _ else _)
        split
        · exact ⟨trivial, fun _ _ => trivial⟩
        · trivial
      exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
        (fun n _ =>
          Process.Each.mono (fun _ _ h => h)
            (fun _ h => matchesShape_mono M r (fun e he => by
              simp only [shapeOf, Shape.events, List.mem_append]; exact .inl he) h)
            (fun ys _ =>
              Process.Each.mono (fun _ _ h => h) (fun _ h => h)
                (fun _ _ => Process.Each.mono (fun _ _ h => h)
                  (fun _ h => matchesShape_mono M r (fun e he => by
                    simp only [shapeOf, Shape.events, List.mem_append]; exact .inr he) h)
                  (fun _ _ => trivial) (fun _ _ => trivial)
                  (project_matchesShape r fns roles hProt hCallee rest path (env.extend results ys)))
                (fun _ _ => trivial) hSet)
            (fun _ _ => trivial)
            (project_matchesShape r fns roles hProt hCallee body path (env.extend inputs (.cons n .nil))))
        (fun _ _ => trivial) hBeg
where
  projectArms_matchesShape {hs : Headers V} (r : Role)
      (fns : FnTable M hs.fns) (roles : RTable M hs.protocols)
      (hProt : ∀ hdr ∈ hs.protocols, ∀ e ∈ hdr.shape.events [] id, e.cls.AllIn (List.range hdr.roles))
      (hCallee : ∀ hdr (callee : Member hs.protocols hdr) (j : Role) (path : List Frame)
        (args : HList (RV M j) hdr.ins),
        Process.Each (S := RSig M) (fun _ _ => True)
          (ROp.MatchesShape M j (hdr.shape.events (Frame.applications path) id))
          (fun _ => True) (fun _ => True) (roles hdr callee j path args)) :
      ∀ {Γ mid payloads} (arms : Arms (protocolDialect V hs) Γ mid payloads)
        (path : List Frame) (env : Env (RV M r) Γ) (p : Pick (RV M r) payloads),
        ((projectArms r arms).denote (roleSem M r fns roles) path env p).Each (fun _ _ => True)
          (ROp.MatchesShape M r ((shapesOf arms).events (Frame.applications path) id))
          (fun _ => True) (fun _ => True)
    | _, _, _, .nil, _, _, p => nomatch p
    | _, _, _, .cons inputs arm _, path, env, .here v => by
        have first :=
          project_matchesShape r fns roles hProt hCallee arm path (env.extend inputs (.cons v .nil))
        exact Process.Each.mono (fun _ _ h => h)
          (fun _ h => matchesShape_mono M r (fun e he => by
            simp only [shapesOf, Shapes.events, List.mem_append]; exact .inl he) h)
          (fun _ _ => trivial) (fun _ _ => trivial) first
    | _, _, _, .cons _ _ rest, path, env, .there p => by
        have others := projectArms_matchesShape r fns roles hProt hCallee rest path env p
        exact Process.Each.mono (fun _ _ h => h)
          (fun _ h => matchesShape_mono M r (fun e he => by
            simp only [shapesOf, Shapes.events, List.mem_append]; exact .inr he) h)
          (fun _ _ => trivial) (fun _ _ => trivial) others

private theorem defs_rTable_matchesShape :
    ∀ {hs : Headers V} (defs : Defs V hs),
      (∀ hdr ∈ hs.protocols, ∀ e ∈ hdr.shape.events [] id, e.cls.AllIn (List.range hdr.roles)) ∧
      (∀ hdr (callee : Member hs.protocols hdr) (r : Role) (path : List Frame)
        (args : HList (RV M r) hdr.ins),
        (Defs.rTable M defs hdr callee r path args).Each (fun _ _ => True)
          (ROp.MatchesShape M r (hdr.shape.events (Frame.applications path) id))
          (fun _ => True) (fun _ => True))
  | _, .nil => ⟨(fun _ h => nomatch h), (fun _ p => nomatch p)⟩
  | _, .fn _ _ _ _ rest _ => defs_rTable_matchesShape rest
  | _, .protocol hdr inputs body ok rest => by
      have ⟨hProt, hCallee⟩ := defs_rTable_matchesShape rest
      have hHeadProt : ∀ e ∈ hdr.shape.events [] id, e.cls.AllIn (List.range hdr.roles) := by
        rw [ok.shaped]
        exact shape_events_within hProt body ok.within
      refine ⟨fun h hm => ?_, fun _ callee r path args => ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hHeadProt
        · exact hProt h hm
      · cases callee with
        | head =>
            rw [ok.shaped]
            exact project_matchesShape M r (Defs.fnTable M rest) (Defs.rTable M rest)
              hProt hCallee body path (Env.empty.extend inputs args)
        | tail callee => exact hCallee _ callee r path args

unseal roleMeaning in
/-- Every non-attempt effect emitted by a role program (even against arbitrary replies!) matches
an event of `hdr.shape.events (Frame.applications path) id`. -/
theorem roleMeaning_matchesShape (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (r : Role) (path : List Frame)
    (args : HList (RV M r) hdr.ins) :
    (roleMeaning M p callee r path args).Each (fun _ _ => True)
      (ROp.MatchesShape M r (hdr.shape.events (Frame.applications path) id))
      (fun _ => True) (fun _ => True) :=
  (defs_rTable_matchesShape M p.defs).2 hdr callee r path args

end ShapeMatch

end

end Zkc.Core
