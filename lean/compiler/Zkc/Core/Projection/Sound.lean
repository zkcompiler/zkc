module

public import Zkc.Core.Program.Project
public import Zkc.Core.Projection.Marked

@[expose] public section

/-!
The projection theorem: the program of a role is a projection of the protocol.

The protocol's process is the one with the marks of its attempts (`markedSem`). For an enclosed
term, under tables whose role programs are projections of their protocols and in which a role
at or above a callee's roles does nothing, the process of the role's program on what the role
holds is related by `MProj` to the process of the term, and where the protocol returns, the
role returns what it holds of the results. At the beginning of an attempt the owner and the
protocol continue at every number; a role that does not own the attempt holds nothing of the
number, so its program is the same at every number.

A role that is none of `parts` does nothing while a region within `parts` runs (`quiet`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-! ## Tables -/

/-- The programs of the roles of the callees are projections of the callees. -/
def TableSound {protocols : List (ProtocolHeader V)} (mTable : MTable M protocols)
    (rTable : RTable M protocols) : Prop :=
  ∀ hdr (callee : Member protocols hdr) (j : Role) (path : List Frame)
    (ins : HList (LVal M) hdr.ins),
    MProj M j (fun out rvs => rvs = hideAll M j out) (mTable hdr callee path ins)
      (rTable hdr callee j path (hideAll M j ins))

/-- A role at or above a callee's roles does nothing while the callee runs. -/
def TableQuiet {protocols : List (ProtocolHeader V)} (mTable : MTable M protocols) : Prop :=
  ∀ hdr (callee : Member protocols hdr) (j : Role) (path : List Frame)
    (ins : HList (LVal M) hdr.ins),
    hdr.roles ≤ j → MProj M j (fun _ (_ : Unit) => True) (mTable hdr callee path ins) (.done ())

/-! ## What a role holds of the values of a run -/

theorem restrict_get (r : Role) {Γ : Ctx (LTy V)} (env : Env (LVal M) Γ) {a : LTy V}
    (x : Var Γ a) : (restrict M r env).get x = hide M r a (env.get x) := rfl

/-- What a role holds of the values that the iterations of a loop collected so far. -/
def hideLists (r : Role) {each : List (LTy V)} (s : HList (fun a => List (LVal M a)) each) :
    HList (fun a => List (RV M r a)) each :=
  s.map fun a vs => vs.map (hide M r a)

theorem hideLists_empties (r : Role) : ∀ (each : List (LTy V)),
    hideLists M r (HList.empties each) = HList.empties each
  | [] => rfl
  | _ :: rest => by
      show HList.cons [] (hideLists M r (HList.empties rest)) = _
      rw [hideLists_empties r rest]
      rfl

theorem hideLists_push (r : Role) : ∀ {each : List (LTy V)}
    (s : HList (fun a => List (LVal M a)) each) (vs : HList (LVal M) each),
    (hideLists M r s).push (hideAll M r vs) = hideLists M r (s.push vs)
  | [], .nil, .nil => rfl
  | a :: _, .cons xs rest, .cons v more => by
      show HList.cons (hide M r a v :: xs.map (hide M r a))
          ((hideLists M r rest).push (hideAll M r more)) =
        HList.cons ((v :: xs).map (hide M r a)) (hideLists M r (rest.push more))
      rw [hideLists_push r rest more, List.map_cons]

theorem split_hideAll (r : Role) : ∀ (as : List (LTy V)) {bs : List (LTy V)}
    (vs : HList (LVal M) (as ++ bs)),
    HList.split as (hideAll M r vs) =
      (hideAll M r (HList.split as vs).1, hideAll M r (HList.split as vs).2)
  | [], _, _ => rfl
  | a :: as, _, .cons v rest => by
      have ih := split_hideAll r as rest
      show (HList.cons (hide M r a v) (HList.split as (hideAll M r rest)).1,
          (HList.split as (hideAll M r rest)).2) = _
      rw [ih]
      rfl

theorem hideAll_append (r : Role) : ∀ {as bs : List (LTy V)} (xs : HList (LVal M) as)
    (ys : HList (LVal M) bs), hideAll M r (xs.append ys) = (hideAll M r xs).append (hideAll M r ys)
  | [], _, .nil, _ => rfl
  | a :: _, _, .cons x rest, ys => by
      show HList.cons (hide M r a x) (hideAll M r (rest.append ys)) = _
      rw [hideAll_append r rest ys]
      rfl

/-! ## The alternative of a variant -/

def Pick.map {α : Type} {F G : α → Type} (f : ∀ a, F a → G a) :
    {items : List α} → Pick F items → Pick G items
  | _ :: _, .here v => .here (f _ v)
  | _ :: _, .there p => .there (Pick.map f p)

theorem Pick.map_cast {α : Type} {F G : α → Type} (f : ∀ a, F a → G a) {l1 l2 : List α}
    (e : l1 = l2) (p : Pick F l1) :
    Pick.map f (cast (congrArg (Pick F) e) p) = cast (congrArg (Pick G) e) (Pick.map f p) := by
  subst e
  rfl

theorem Tys.pickAt_map {W W' : LTy V → Type} (ps : Holders) (f : ∀ τ, M.Val τ → W ⟨τ, ps⟩)
    (g : ∀ a, W a → W' a) :
    ∀ (alternatives : Tys V.TypeKey) (v : alternatives.Choice M.toCarriers),
      Pick.map g (Tys.pickAt M ps f alternatives v) =
        Tys.pickAt M ps (fun τ u => g _ (f τ u)) alternatives v
  | .nil, v => nomatch v
  | .cons _ _, .inl _ => rfl
  | .cons _ rest, .inr v => by
      show Pick.there (Pick.map g (Tys.pickAt M ps f rest v)) = _
      rw [Tys.pickAt_map ps f g rest v]
      rfl

theorem locatedPick_map {W W' : LTy V → Type} (ps : Holders) (f : ∀ τ, M.Val τ → W ⟨τ, ps⟩)
    (g : ∀ a, W a → W' a) {τ : V.Ty} {payloads : List (LTy V)}
    (h : ∃ key alternatives, τ = .variant key alternatives ∧
      payloads = alternatives.toList.map fun τ => ⟨τ, ps⟩)
    (v : M.Val τ) :
    Pick.map g (locatedPick M ps f h v) = locatedPick M ps (fun τ u => g _ (f τ u)) h v := by
  unfold locatedPick
  rw [Pick.map_cast, Tys.pickAt_map]
  obtain ⟨_, _, e, p⟩ := h
  rw [Ty.alternatives_of e, p]

theorem rolePick_hide (r : Role) {ps : Holders} {t : LTy V} {payloads : List (LTy V)}
    (ok : ∃ key alternatives, t.ty = .variant key alternatives ∧
      payloads = alternatives.toList.map (fun τ => ⟨τ, ps⟩) ∧ r ∈ t.holders ∧ r ∈ ps)
    (h : ∃ key alternatives, t.ty = .variant key alternatives ∧
      payloads = alternatives.toList.map fun τ => ⟨τ, ps⟩)
    (v : LVal M t) :
    rolePick M r ok (hide M r t v) =
      Pick.map (fun a u => hide M r a u) (locatedPick M ps (W := LVal M) (fun _ u => u) h v) := by
  unfold rolePick
  rw [reveal_hide, locatedPick_map]

/-! ## Projection of one operation -/

theorem project_own {hs : Headers V} (r : Role) (key : Key) {Γ : Ctx (LTy V)}
    {outs : List (LTy V)} {kind : GivenKind V} {hearers : List Role} {operands : List (LTy V)}
    {τ : V.Ty} {typed : kind.Typed (operands.map (·.ty)) τ}
    {held : ∀ a, a ∈ operands → r ∈ a.holders} {apart : r ∉ hearers}
    (args : HList (Var Γ) operands) (results : Names [⟨τ, Holders.ofList (r :: hearers)⟩])
    (rest : Term (roleDialect V hs r) (Γ.extend results) outs) :
    ProtocolOp.project r key (.given kind r hearers operands τ typed held apart) args results rest =
      .op key (.own kind hearers operands τ typed held) args results rest := by
  simp only [ProtocolOp.project, ↓reduceDIte]

section
variable {hs : Headers V} (fnTable : FnTable M hs.fns) (mTable : MTable M hs.protocols)

theorem hideAll_collected (r : Role) (rTable : RTable M hs.protocols) (size : Option Nat) :
    ∀ {each : List (LTy V)} (s : HList (fun a => List (LVal M a)) each),
      hideAll M r ((markedSem M fnTable mTable).collected size s) =
        (roleSem M r fnTable rTable).collected size (hideLists M r s)
  | [], .nil => rfl
  | a :: _, .cons vs rest => by
      show HList.cons (hide M r (LTy.collected size a) vs.reverse)
          (hideAll M r ((markedSem M fnTable mTable).collected size rest)) =
        HList.cons (collectRV M r size a (vs.map (hide M r a)).reverse)
          ((roleSem M r fnTable rTable).collected size (hideLists M r rest))
      rw [← List.map_reverse, collectRV_hide, hideAll_collected r rTable size rest]

/-! ## A role that takes no part -/

theorem op_quiet {r : Role} {parts : List Role} (hr : r ∉ parts) (silent : TableQuiet M mTable)
    (key : Key) {ins res : List (LTy V)} (o : ProtocolOp V hs ins res) (path : List Frame)
    (vs : HList (LVal M) ins) (within : ProtocolOp.Within parts o) :
    MProj M r (fun _ (_ : Unit) => True) (markedOp M fnTable mTable key o path vs) (.done ()) := by
  cases o with
  | compute R lo operands types held acts =>
      simp only [markedOp]
      exact MProj.liftOut M (fun m => hr (within r m)) () (fun _ => trivial) _
  | flow kind giver getters holds apart =>
      cases vs with
      | cons v more =>
          cases more with
          | nil =>
              simp only [markedOp]
              exact MProj.passed (fun e => hr (e ▸ within.1)) (fun m => hr (within.2 r m))
                (.done trivial)
  | given kind owner hearers operands τ typed held apart =>
      simp only [markedOp]
      exact MProj.unheard (fun e => hr (e ▸ within.1)) (fun m => hr (within.2 r m))
        fun _ => .done trivial
  | narrow R among =>
      cases vs with
      | cons v more =>
          cases more with
          | nil => exact .done trivial
  | @apply hdr callee roles distinct covers operands fits =>
      simp only [markedOp]
      have out : hdr.roles ≤ (RoleMap.ofList roles distinct).back r := by
        rw [← covers]
        exact RoleMap.ofList_back roles distinct fun m => hr (within r m)
      have inner := MProj.mapRoles M (RoleMap.ofList roles distinct).injective
        (silent _ callee ((RoleMap.ofList roles distinct).back r) (path ++ [.application key])
          (unmapAll M (RoleMap.ofList roles distinct).to (fitAll M fits vs)) out)
      rw [RoleMap.right] at inner
      exact MProj.map_left M inner fun _ _ _ => trivial

mutual
  /-- A role that is none of `parts` does nothing while a region within `parts` runs. -/
  theorem quiet {r : Role} {parts : List Role} (hr : r ∉ parts) (silent : TableQuiet M mTable) :
      ∀ {Γ : Ctx (LTy V)} {outs : List (LTy V)} (t : Term (protocolDialect V hs) Γ outs)
        (path : List Frame) (env : Env (LVal M) Γ), Within parts t →
        MProj M r (fun _ (_ : Unit) => True) (t.denote (markedSem M fnTable mTable) path env)
          (.done ())
    | _, _, .ret _, _, _, _ => .done trivial
    | _, _, .op key o operands results rest, path, env, h => by
        simp only [Term.denote_op]
        exact MProj.bind M (q := .done ()) (g := fun _ => .done ())
          (op_quiet M fnTable mTable hr silent key o path (env.all operands) h.1)
          fun values _ _ => quiet hr silent rest path (env.extend results values) h.2
    | _, _, .guard key ps c ok why rest, path, env, h => by
        simp only [Term.denote_guard]
        cases asBool M ok.1 (env.get c)
        · exact .stopsElsewhere fun m => hr (h.1 _ m)
        · exact quiet hr silent rest path env h.2
    | _, _, .choose _ ps c ok _ onTrue onFalse _ rest, path, env, h => by
        simp only [Term.denote_choose]
        have arm : MProj M r (fun _ (_ : Unit) => True)
            (bif asBool M ok.1 (env.get c) then
              onTrue.denote (markedSem M fnTable mTable) path env
              else onFalse.denote (markedSem M fnTable mTable) path env) (.done ()) := by
          cases asBool M ok.1 (env.get c)
          · exact quiet hr silent onFalse path env h.2.2.1
          · exact quiet hr silent onTrue path env h.2.1
        exact MProj.bind M (q := .done ()) (g := fun _ => .done ()) arm fun mids _ _ =>
          quiet hr silent rest path _ h.2.2.2
    | _, _, .cases _ ps x ok _ arms _ rest, path, env, h => by
        simp only [Term.denote_cases]
        exact MProj.bind M (q := .done ()) (g := fun _ => .done ())
          (quietArms hr silent arms path env _ h.2.1) fun mids _ _ => quiet hr silent rest path _ h.2.2
    | _, _, .loop key ps times _ initial inputs body _ rest, path, env, h => by
        simp only [Term.denote_loop]
        exact MProj.bind M (q := .done ()) (g := fun _ => .done ())
          (MProj.iterate_quiet M (fun i state =>
            MProj.bind M (q := .done ()) (g := fun _ => .done ())
              (quiet hr silent body (path ++ [.iteration key i]) _ h.2.1) fun _ _ _ => .done trivial)
            _ 0 _)
          fun _ _ _ => quiet hr silent rest path _ h.2.2
    | _, _, .block key number body _ rest, path, env, h => by
        simp only [Term.denote_block]
        exact MProj.bind M (q := .done ()) (g := fun _ => .done ())
          (quiet hr silent body (path ++ [.iteration key number]) env h.1)
          fun mids _ _ => quiet hr silent rest path _ h.2
    | _, _, .attempt key w owns inputs body _ rest, path, env, h => by
        obtain ⟨owner, single⟩ := owns
        have other : owner ≠ r := fun e =>
          hr (h.1 r (by rw [single, e]; exact List.mem_singleton_self r))
        simp only [Term.denote_attempt, markBegin_of M single, markEnd_of M single, Process.bind]
        refine MProj.begunElsewhere other fun n => ?_
        exact MProj.bind M (q := .done ()) (g := fun _ => .done ())
          (quiet hr silent body path _ h.2.1) fun mids _ _ =>
          MProj.settledElsewhere other (quiet hr silent rest path _ h.2.2)
  theorem quietArms {r : Role} {parts : List Role} (hr : r ∉ parts) (silent : TableQuiet M mTable) :
      ∀ {Γ : Ctx (LTy V)} {mid payloads : List (LTy V)}
        (arms : Arms (protocolDialect V hs) Γ mid payloads) (path : List Frame)
        (env : Env (LVal M) Γ) (p : Pick (LVal M) payloads), WithinArms parts arms →
        MProj M r (fun _ (_ : Unit) => True) (arms.denote (markedSem M fnTable mTable) path env p)
          (.done ())
    | _, _, _, .nil, _, _, p, _ => nomatch p
    | _, _, _, .cons _ arm _, path, _, .here _, h => quiet hr silent arm path _ h.1
    | _, _, _, .cons _ _ rest, path, env, .there p, h => quietArms hr silent rest path env p h.2
end

/-! ## The theorem -/

variable (r : Role) (rTable : RTable M hs.protocols)

/-- The role's part of one operation, then the rest. -/
theorem op_sound (tsound : TableSound M mTable rTable) (key : Key) {Γ : Ctx (LTy V)}
    {outs ins res : List (LTy V)} (o : ProtocolOp V hs ins res) (args : HList (Var Γ) ins)
    (results : Names res) (rest : Term (protocolDialect V hs) (Γ.extend results) outs)
    (path : List Frame) (env : Env (LVal M) Γ)
    (ih : ∀ values : HList (LVal M) res, MProj M r (fun vs rvs => rvs = hideAll M r vs)
      (rest.denote (markedSem M fnTable mTable) path (env.extend results values))
      ((project r rest).denote (roleSem M r fnTable rTable) path
        ((restrict M r env).extend results (hideAll M r values)))) :
    MProj M r (fun vs rvs => rvs = hideAll M r vs)
      ((Term.op key o args results rest).denote (markedSem M fnTable mTable) path env)
      ((ProtocolOp.project r key o args results (project r rest)).denote
        (roleSem M r fnTable rTable) path (restrict M r env)) := by
  cases o with
  | compute R lo operands types held acts =>
      by_cases hR : r ∈ R
      · simp only [ProtocolOp.project, hR, ↓reduceDIte, Term.denote_op]
        refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_
          fun values _ e => by subst e; exact ih values
        simp only [markedOp, roleOp, restrict_all, revealAll_hideAll]
        exact MProj.liftIn M (post := fun vs rvs => rvs = hideAll M r vs) hR (fun _ => rfl) _
      · simp only [ProtocolOp.project, hR, ↓reduceDIte, Term.denote_op]
        refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_
          fun values _ e => by subst e; exact ih values
        simp only [markedOp, roleOp]
        exact MProj.liftOut M (post := fun vs rvs => rvs = hideAll M r vs) hR _
          (fun _ => (hideAll_nothings M _ _).symm) _
  | flow kind giver getters holds apart =>
      cases args with
      | cons x more =>
          cases more with
          | nil =>
              by_cases hg : r = giver
              · subst giver
                simp only [ProtocolOp.project, ↓reduceDIte, Term.denote_op]
                refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_
                  fun values _ e => by subst e; exact ih values
                simp only [Env.all, markedOp, roleOp, restrict_get]
                rw [reveal_hide]
                exact MProj.gave (post := fun vs rvs => rvs = hideAll M r vs) apart (.done rfl)
              · by_cases hm : r ∈ getters
                · simp only [ProtocolOp.project, hg, ↓reduceDIte, hm, ↓reduceDIte, Term.denote_op]
                  refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_
                    fun values _ e => by subst e; exact ih values
                  simp only [Env.all, markedOp, roleOp]
                  exact MProj.got (post := fun vs rvs => rvs = hideAll M r vs) (Ne.symm hg) hm
                    (.done rfl)
                · simp only [ProtocolOp.project, hg, ↓reduceDIte, hm, ↓reduceDIte, Term.denote_op]
                  refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_
                    fun values _ e => by subst e; exact ih values
                  simp only [Env.all, markedOp, roleOp, restrict_get, carry_hide]
                  exact MProj.passed (post := fun vs rvs => rvs = hideAll M r vs) (Ne.symm hg) hm
                    (.done rfl)
  | given kind owner hearers operands τ typed held apart =>
      by_cases ho : r = owner
      · subst owner
        rw [project_own]
        simp only [Term.denote_op]
        refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_
          fun values _ e => by subst e; exact ih values
        simp only [markedOp, roleOp]
        rw [restrict_all, revealAll_hideAll]
        exact MProj.owned (post := fun vs rvs => rvs = hideAll M r vs) fun _ => .done rfl
      · by_cases hh : r ∈ hearers
        · simp only [ProtocolOp.project, ho, ↓reduceDIte, hh, ↓reduceDIte, Term.denote_op]
          refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_
            fun values _ e => by subst e; exact ih values
          simp only [markedOp, roleOp]
          exact MProj.heard (post := fun vs rvs => rvs = hideAll M r vs) (Ne.symm ho) hh
            fun _ => .done rfl
        · simp only [ProtocolOp.project, ho, ↓reduceDIte, hh, ↓reduceDIte, Term.denote_op]
          refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_
            fun values _ e => by subst e; exact ih values
          simp only [markedOp, roleOp]
          exact MProj.unheard (post := fun vs rvs => rvs = hideAll M r vs) (Ne.symm ho) hh
            fun _ => .done (hideAll_nothings M _ _).symm
  | narrow R among =>
      cases args with
      | cons x more =>
          cases more with
          | nil =>
              by_cases hR : r ∈ R
              · simp only [ProtocolOp.project, hR, ↓reduceDIte, Term.denote_op]
                refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_
                  fun values _ e => by subst e; exact ih values
                simp only [Env.all, markedOp, roleOp, restrict_get, carry_hide]
                exact .done rfl
              · simp only [ProtocolOp.project, hR, ↓reduceDIte, Term.denote_op]
                refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_
                  fun values _ e => by subst e; exact ih values
                simp only [Env.all, markedOp, roleOp]
                exact .done (hideAll_nothings M _ _).symm
  | apply callee roles distinct covers operands fits =>
      simp only [ProtocolOp.project, Term.denote_op]
      refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_
        fun values _ e => by subst e; exact ih values
      simp only [markedOp, roleOp, restrict_all, fitAllRV_hide, enterAll_hide]
      have inner := MProj.mapRoles M (RoleMap.ofList roles distinct).injective
        (tsound _ callee ((RoleMap.ofList roles distinct).back r) (path ++ [.application key])
          (unmapAll M (RoleMap.ofList roles distinct).to (fitAll M fits (env.all args))))
      rw [RoleMap.right] at inner
      exact MProj.map M inner fun out _ e => by subst e; exact leaveAll_hide M _ r out

/-- A loop that the role performs: the role repeats the projection of the body as often as
the protocol repeats the body. -/
theorem loop_sound (key : Key) (ps : Holders) (hr : r ∈ ps) {Γ : Ctx (LTy V)}
    {outs carried each : List (LTy V)} (times : Times (protocolDialect V hs) ps Γ)
    (gives : ∀ a, a ∈ carried ++ each → (protocolDialect V hs).Gives ps a)
    (initial : HList (Var Γ) carried) (inputs : Names (LTy.index ps :: carried))
    (body : Term (protocolDialect V hs) (Γ.extend inputs) (carried ++ each))
    (results : Names (carried ++ each.map (LTy.collected times.size)))
    (rest : Term (protocolDialect V hs) (Γ.extend results) outs)
    (path : List Frame) (env : Env (LVal M) Γ)
    (hbody : ∀ (path : List Frame) (env : Env (LVal M) (Γ.extend inputs)),
      MProj M r (fun vs rvs => rvs = hideAll M r vs) (body.denote (markedSem M fnTable mTable) path env)
        ((project r body).denote (roleSem M r fnTable rTable) path (restrict M r env)))
    (hrest : ∀ env : Env (LVal M) (Γ.extend results),
      MProj M r (fun vs rvs => rvs = hideAll M r vs) (rest.denote (markedSem M fnTable mTable) path env)
        ((project r rest).denote (roleSem M r fnTable rTable) path (restrict M r env))) :
    MProj M r (fun vs rvs => rvs = hideAll M r vs)
      ((Term.loop key ps times gives initial inputs body results rest).denote
        (markedSem M fnTable mTable) path env)
      ((projectLoop r key ps hr times initial inputs (project r body) results
          (project r rest)).denote (roleSem M r fnTable rTable) path (restrict M r env)) := by
  cases times
  all_goals
    simp only [projectLoop]
    erw [Term.denote_loop, Term.denote_loop]
    simp only [Semantics.times, restrict_get, reveal_hide, restrict_all]
    refine MProj.bind M
      (post := fun (s : (markedSem M fnTable mTable).LoopState carried each)
        (rs : (roleSem M r fnTable rTable).LoopState carried each) =>
        rs = (hideAll M r s.1, hideLists M r s.2)) ?_ fun state _ e => ?_
    · refine MProj.iterate M ?_ _ 0 _ _ ?_
      · intro i a b e
        subst e
        refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_ fun out _ e => ?_
        · have ih := hbody (path ++ [.iteration key i])
            (env.extend inputs (.cons (V := LVal M) (a := LTy.index ps) i a.1))
          rw [restrict_extend] at ih
          exact ih
        · subst e
          refine .done ?_
          simp only [split_hideAll, hideLists_push]
      · rw [hideLists_empties]
    · subst e
      have ih := hrest (env.extend results (state.1.append
        ((markedSem M fnTable mTable).collected _ state.2)))
      rw [restrict_extend, hideAll_append, hideAll_collected M fnTable mTable r rTable] at ih
      exact ih

mutual
  /-- The program of a role is a projection of the protocol: where the protocol returns, the
  role returns what it holds of the results. -/
  theorem project_sound (tsound : TableSound M mTable rTable) (tquiet : TableQuiet M mTable) :
      ∀ {Γ : Ctx (LTy V)} {outs : List (LTy V)} (t : Term (protocolDialect V hs) Γ outs)
        (path : List Frame) (env : Env (LVal M) Γ), Enclosed t →
        MProj M r (fun vs rvs => rvs = hideAll M r vs) (t.denote (markedSem M fnTable mTable) path env)
          ((project r t).denote (roleSem M r fnTable rTable) path (restrict M r env))
    | _, _, .ret exit, _, env, _ => .done (restrict_all M r env exit)
    | _, _, .op key o operands results rest, path, env, h =>
        op_sound M fnTable mTable r rTable tsound key o operands results rest path env
          fun values => by
            have ih := project_sound tsound tquiet rest path (env.extend results values) h
            rwa [restrict_extend] at ih
    | _, _, .guard key ps c ok why rest, path, env, h => by
        have ih := project_sound tsound tquiet rest path env h
        by_cases hr : r ∈ ps
        · simp only [project, hr, ↓reduceDIte, Term.denote_guard, restrict_get, reveal_hide]
          cases asBool M ok.1 (env.get c)
          · exact .stopsHere hr
          · exact ih
        · simp only [project, hr, ↓reduceDIte, Term.denote_guard]
          cases asBool M ok.1 (env.get c)
          · exact .stopsElsewhere hr
          · exact ih
    | _, _, .choose key ps c ok gives onTrue onFalse results rest, path, env, h => by
        by_cases hr : r ∈ ps
        · simp only [project, hr, ↓reduceDIte, Term.denote_choose, restrict_get, reveal_hide]
          refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) ?_ fun mids _ e => ?_
          · cases asBool M ok.1 (env.get c)
            · exact project_sound tsound tquiet onFalse path env h.2.2.2.1
            · exact project_sound tsound tquiet onTrue path env h.2.2.1
          · subst e
            have ih := project_sound tsound tquiet rest path (env.extend results mids) h.2.2.2.2
            rwa [restrict_extend] at ih
        · simp only [project, hr, ↓reduceDIte, Term.denote_choose, Term.denote_op, roleOp, Process.bind]
          have arm : MProj M r (fun _ (_ : Unit) => True)
              (bif asBool M ok.1 (env.get c) then
                onTrue.denote (markedSem M fnTable mTable) path env
                else onFalse.denote (markedSem M fnTable mTable) path env) (.done ()) := by
            cases asBool M ok.1 (env.get c)
            · exact quiet M fnTable mTable hr tquiet onFalse path env h.2.1
            · exact quiet M fnTable mTable hr tquiet onTrue path env h.1
          refine MProj.bind M (q := .done ()) (g := fun _ => _) arm fun mids _ _ => ?_
          have ih := project_sound tsound tquiet rest path (env.extend results mids) h.2.2.2.2
          rw [restrict_extend, hideAll_nothings M (fun a ha hr' => hr (gives a ha r hr'))] at ih
          exact ih
    | _, _, .cases key ps x ok gives arms results rest, path, env, h => by
        by_cases hr : r ∈ ps
        · simp only [project, hr, ↓reduceDIte, Term.denote_cases, restrict_get]
          rw [rolePick_hide M r _
            (by obtain ⟨key, alternatives, e, p, _⟩ := ok; exact ⟨key, alternatives, e, p⟩)]
          refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs)
            (project_soundArms tsound tquiet arms path env _ h.2.1) fun mids _ e => ?_
          subst e
          have ih := project_sound tsound tquiet rest path (env.extend results mids) h.2.2
          rwa [restrict_extend] at ih
        · simp only [project, hr, ↓reduceDIte, Term.denote_cases, Term.denote_op, roleOp, Process.bind]
          refine MProj.bind M (q := .done ()) (g := fun _ => _)
            (quietArms M fnTable mTable hr tquiet arms path env _ h.1) fun mids _ _ => ?_
          have ih := project_sound tsound tquiet rest path (env.extend results mids) h.2.2
          rw [restrict_extend, hideAll_nothings M (fun a ha hr' => hr (gives a ha r hr'))] at ih
          exact ih
    | _, _, .loop (carried := carried) (each := each) key ps times gives initial inputs body
        results rest, path, env, h => by
        by_cases hr : r ∈ ps
        · simp only [project, hr, ↓reduceDIte]
          exact loop_sound M fnTable mTable r rTable key ps hr times gives initial inputs body
            results rest path env
            (fun path env => project_sound tsound tquiet body path env h.2.1)
            (fun env => project_sound tsound tquiet rest path env h.2.2)
        · simp only [project, hr, ↓reduceDIte, Term.denote_loop, Term.denote_op, roleOp, Process.bind]
          have out : ∀ a, a ∈ carried ++ each.map ((protocolDialect V hs).collected times.size) →
              r ∉ a.holders := fun a ha hr' => by
            rcases List.mem_append.mp ha with ha | ha
            · exact hr (gives a (List.mem_append.mpr (.inl ha)) r hr')
            · obtain ⟨b, hb, e⟩ := List.mem_map.mp ha
              subst e
              exact hr (gives b (List.mem_append.mpr (.inr hb)) r hr')
          refine MProj.bind M (q := .done ()) (g := fun _ => _)
            (MProj.iterate_quiet M (fun i state =>
              MProj.bind M (q := .done ()) (g := fun _ => .done ())
                (quiet M fnTable mTable hr tquiet body (path ++ [.iteration key i]) _ h.1)
                fun _ _ _ => .done trivial) _ 0 _) fun state _ _ => ?_
          have ih := project_sound tsound tquiet rest path
            (env.extend results (state.1.append
              ((markedSem M fnTable mTable).collected times.size state.2))) h.2.2
          rw [restrict_extend, hideAll_nothings M out] at ih
          exact ih
    | _, _, .block key number body results rest, path, env, h => by
        simp only [project, Term.denote_block]
        refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs)
          (project_sound tsound tquiet body (path ++ [.iteration key number]) env h.1)
          fun mids _ e => ?_
        subst e
        have ih := project_sound tsound tquiet rest path (env.extend results mids) h.2
        rwa [restrict_extend] at ih
    | _, _, .attempt key w owns inputs body results rest, path, env, h => by
        obtain ⟨owner, single⟩ := owns
        simp only [project, Term.denote_attempt, markBegin_of M single, markEnd_of M single]
        have hbody : ∀ n : Nat, MProj M r (fun vs rvs => rvs = hideAll M r vs)
            (body.denote (markedSem M fnTable mTable) path
              (env.extend inputs (.cons (V := LVal M) (a := LTy.index w) n .nil)))
            ((project r body).denote (roleSem M r fnTable rTable) path
              ((restrict M r env).extend inputs
                (hideAll M r (.cons (V := LVal M) (a := LTy.index w) n .nil)))) := fun n => by
          have ih := project_sound tsound tquiet body path
            (env.extend inputs (.cons (V := LVal M) (a := LTy.index w) n .nil)) h.1
          rwa [restrict_extend] at ih
        have hrest : ∀ mids, MProj M r (fun vs rvs => rvs = hideAll M r vs)
            (rest.denote (markedSem M fnTable mTable) path (env.extend results mids))
            ((project r rest).denote (roleSem M r fnTable rTable) path
              ((restrict M r env).extend results (hideAll M r mids))) := fun mids => by
          have ih := project_sound tsound tquiet rest path (env.extend results mids) h.2
          rwa [restrict_extend] at ih
        by_cases hr : r ∈ w
        · have mine : owner = r := by
            rw [single] at hr
            exact (List.mem_singleton.mp hr).symm
          subst mine
          simp only [hr, ↓reduceIte, Process.bind]
          refine MProj.begun fun n => ?_
          refine MProj.bind M (post := fun vs rvs => rvs = hideAll M owner vs) (hbody n)
            fun mids _ e => ?_
          subst e
          exact MProj.settled (hrest mids)
        · have other : owner ≠ r := fun e =>
            hr (by rw [single, e]; exact List.mem_singleton_self r)
          simp only [hr, ↓reduceIte, Process.bind]
          refine MProj.begunElsewhere other fun n => ?_
          have none_ : hideAll M r (.cons (V := LVal M) (a := LTy.index w) n .nil) =
              .cons (hide M r (LTy.index w) (0 : Nat)) .nil := by
            show HList.cons (hide M r (LTy.index w) n) .nil = _
            rw [hide_out M (a := LTy.index w) hr, hide_out M (a := LTy.index w) hr]
          have body' := hbody n
          rw [none_] at body'
          refine MProj.bind M (post := fun vs rvs => rvs = hideAll M r vs) body'
            fun mids _ e => ?_
          subst e
          exact MProj.settledElsewhere other (hrest mids)
  theorem project_soundArms (tsound : TableSound M mTable rTable) (tquiet : TableQuiet M mTable) :
      ∀ {Γ : Ctx (LTy V)} {mid payloads : List (LTy V)}
        (arms : Arms (protocolDialect V hs) Γ mid payloads) (path : List Frame)
        (env : Env (LVal M) Γ) (p : Pick (LVal M) payloads), EnclosedArms arms →
        MProj M r (fun vs rvs => rvs = hideAll M r vs)
          (arms.denote (markedSem M fnTable mTable) path env p)
          ((projectArms r arms).denote (roleSem M r fnTable rTable) path (restrict M r env)
            (Pick.map (fun a u => hide M r a u) p))
    | _, _, _, .nil, _, _, p, _ => nomatch p
    | _, _, _, .cons inputs arm _, path, env, .here v, h => by
        have ih := project_sound tsound tquiet arm path (env.extend inputs (.cons v .nil)) h.1
        rw [restrict_extend] at ih
        exact ih
    | _, _, _, .cons _ _ rest, path, env, .there p, h =>
        project_soundArms tsound tquiet rest path env p h.2
end

end

end

end Zkc.Core
