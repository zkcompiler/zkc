module

public import Zkc.Core.Meaning.Conformance
import Zkc.Core.Program.ListsLemmas

@[expose] public section

/-!
The meaning of a typed term conforms to the term's shape, on the role's semantics.

`Term.conforms`: for every role, the process of the role's program of a protocol's term conforms to
the term's shape, whatever follows, where every local operation stops only as `fnStop` allows
and every callee's role programs conform to their headers' shapes. `Defs.rTable_conforms` gives the
second for the table of a program by induction over its definitions, and `roleMeaning_conforms` is
the theorem for a typed program.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V} {hs : Headers V}

/-- Every stop of a local operation is one that `fnStop` allows. -/
def FnTable.StopsIn (fnStop : Stop → Prop) (fns : FnTable M hs.fns) : Prop :=
  ∀ {ins res : List V.Ty} (o : LocalOp V hs.fns ins res) (args : HList M.Val ins),
    (localOp M fns o args).Stops fnStop

/-- Every callee's role programs conform to their header's shape, then return. -/
def RTable.Conforms (fnStop : Stop → Prop) (rT : RTable M hs.protocols) : Prop :=
  ∀ hdr (callee : Member hs.protocols hdr) (j : Role) (path : List Frame)
    (args : HList (RV M j) hdr.ins),
    Shape.Conforms M fnStop hdr.shape j id path (fun q => ∃ v, q = .done v) (rT hdr callee j path args)

theorem Shape.Conforms.compute {fnStop : Stop → Prop} {A B : Type} (s : Shape V) (j : Role) (path : List Frame)
    (K : Program M B → Prop) (L : Local A) (stops : L.Stops fnStop) (g : A → Program M B)
    (rest : ∀ a, Shape.Conforms M fnStop s j id path K (g a)) :
    Shape.Conforms M fnStop s j id path K ((liftLocal (S := RSig M) id L).bind g) := by
  cases L with
  | done a => exact rest a
  | halt why => exact Shape.Conforms.halts s j id path K _ ⟨why, rfl, stops⟩
  | call op _ => exact nomatch op

theorem Shape.Iterations.of_iterate {fnStop : Stop → Prop} {σ B : Type} (body : Shape V) (j : Role) (key : Key)
    (path : List Frame) (step : Nat → σ → Program M σ) (g : σ → Program M B)
    (hstep : ∀ i st (K : Program M B → Prop) (f : σ → Program M B), (∀ st', K (f st')) →
      Shape.Conforms M fnStop body j id (path ++ [.iteration key i]) K ((step i st).bind f)) :
    ∀ (n i : Nat) (st : σ) (K : Program M B → Prop), (∀ st', K (g st')) →
      Shape.Iterations M (fun path' K' q => Shape.Conforms M fnStop body j id path' K' q) key path n i K
        ((Process.iterate n step i st).bind g)
  | 0, _, st, _, hK => hK st
  | n + 1, i, st, K, hK => by
      simp only [Process.iterate, Shape.Iterations]
      rw [Process.bind_assoc]
      exact hstep i st _ _ fun st' => Shape.Iterations.of_iterate body j key path step g hstep n (i + 1) st' K hK

section
variable (fnStop : Stop → Prop) (j : Role) (fns : FnTable M hs.fns) (rT : RTable M hs.protocols)
  (hFn : FnTable.StopsIn fnStop fns) (hT : RTable.Conforms fnStop rT)

theorem roleSem_begin_in {w : Holders} (hw : j ∈ w) (key : Key) (path : List Frame) :
    (roleSem M j fns rT).begin w key path =
      .call (.begin ⟨path, key⟩) fun n => .done (hide M j (LTy.index w) n) :=
  ite_eq_left hw

theorem roleSem_begin_out {w : Holders} (hw : j ∉ w) (key : Key) (path : List Frame) :
    (roleSem M j fns rT).begin w key path = .done (hide M j (LTy.index w) (0 : Nat)) :=
  ite_eq_right hw

theorem roleSem_settle_in {w : Holders} (hw : j ∈ w) (key : Key) (path : List Frame) :
    (roleSem M j fns rT).settle w key path = .call (.settle ⟨path, key⟩) fun _ => .done () :=
  ite_eq_left hw

theorem roleSem_settle_out {w : Holders} (hw : j ∉ w) (key : Key) (path : List Frame) :
    (roleSem M j fns rT).settle w key path = .done () :=
  ite_eq_right hw

include hFn hT

set_option linter.unusedSectionVars false in
mutual
  /-- **The process of a role's program conforms to the shape of the protocol's term**, then
  does what follows. -/
  theorem Term.conforms :
      ∀ {Γ : Ctx (LTy V)} {outs : List (LTy V)} (t : Term (protocolDialect V hs) Γ outs)
        (path : List Frame) (env : Env (RV M j) Γ) {B : Type} (K : Program M B → Prop)
        (f : HList (RV M j) outs → Program M B),
        (∀ vs, K (f vs)) →
          Shape.Conforms M fnStop (shapeOf t) j id path K
            (((project j t).denote (roleSem M j fns rT) path env).bind f)
    | _, _, .ret _, _, _, _, K, f, hK => by
        rw [shapeOf, Shape.Conforms]
        exact .inr (hK _)
    | _, _, .op key o args results rest, path, env, _, K, f, hK => by
        have hRest := fun ys =>
          Term.conforms rest path (env.extend results ys) K f hK
        cases o with
        | compute R op operands types held acts =>
            by_cases hIn : j ∈ R
            · simp only [project, ProtocolOp.project, dite_eq_left hIn, Term.denote_op,
                Process.bind_assoc, shapeOf, ProtocolOp.shape]
              show Shape.Conforms M fnStop _ j id path K
                (((liftLocal id _).map _).bind _)
              rw [Process.map_eq_bind, Process.bind_assoc]
              exact Shape.Conforms.compute _ j path K _ (hFn _ _) _ fun _ => hRest _
            · simp only [project, ProtocolOp.project, dite_eq_right hIn, Term.denote_op,
                Process.bind_assoc, shapeOf, ProtocolOp.shape]
              exact hRest _
        | narrow R among =>
            obtain ⟨x, rfl⟩ := HList.one args
            by_cases hIn : j ∈ R
            · simp only [project, ProtocolOp.project, dite_eq_left hIn, Term.denote_op,
                Process.bind_assoc, shapeOf, ProtocolOp.shape]
              exact hRest _
            · simp only [project, ProtocolOp.project, dite_eq_right hIn, Term.denote_op,
                Process.bind_assoc, shapeOf, ProtocolOp.shape]
              exact hRest _
        | flow kind giver getters holds unique =>
            obtain ⟨x, rfl⟩ := HList.one args
            by_cases hg : j = giver
            · subst hg
              simp only [project, ProtocolOp.project, dite_true, Term.denote_op,
                Process.bind_assoc, shapeOf, ProtocolOp.shape]
              rw [Shape.Conforms, ite_eq_left rfl, List.map_id]
              exact .inr ⟨_, _, rfl, fun _ => hRest _⟩
            · by_cases hm : j ∈ getters
              · simp only [project, ProtocolOp.project, dite_eq_right hg, dite_eq_left hm,
                  Term.denote_op, Process.bind_assoc, shapeOf, ProtocolOp.shape]
                rw [Shape.Conforms, ite_eq_right hg, ite_eq_left hm]
                exact .inr ⟨_, rfl, fun _ => hRest _⟩
              · simp only [project, ProtocolOp.project, dite_eq_right hg, dite_eq_right hm,
                  Term.denote_op, Process.bind_assoc, shapeOf, ProtocolOp.shape]
                rw [Shape.Conforms, ite_eq_right hg, ite_eq_right hm]
                exact hRest _
        | given kind owner hearers operands τ typed held unique =>
            by_cases ho : j = owner
            · subst ho
              simp only [project, ProtocolOp.project, dite_true, Term.denote_op,
                Process.bind_assoc, shapeOf, ProtocolOp.shape]
              rw [Shape.Conforms, ite_eq_left rfl, List.map_id]
              exact .inr ⟨_, _, _, rfl, fun _ => hRest _⟩
            · by_cases hh : j ∈ hearers
              · simp only [project, ProtocolOp.project, dite_eq_right ho, dite_eq_left hh,
                  Term.denote_op, Process.bind_assoc, shapeOf, ProtocolOp.shape]
                rw [Shape.Conforms, ite_eq_right ho, ite_eq_left hh]
                exact .inr ⟨_, rfl, fun _ => hRest _⟩
              · simp only [project, ProtocolOp.project, dite_eq_right ho, dite_eq_right hh,
                  Term.denote_op, Process.bind_assoc, shapeOf, ProtocolOp.shape]
                rw [Shape.Conforms, ite_eq_right ho, ite_eq_right hh]
                exact hRest _
        | @apply hdr callee peers distinct covers operands fits =>
            simp only [project, ProtocolOp.project, Term.denote_op, Process.bind_assoc, shapeOf,
              ProtocolOp.shape]
            rw [Shape.Conforms]
            let ρ := RoleMap.ofList peers distinct
            have hCall := hT hdr callee (ρ.back j) (path ++ [.application key])
              (enterAll M ρ j (fitAllRV M fits (env.all args)))
            show Shape.Conforms M fnStop hdr.shape (ρ.back j) (fun x => ρ.to x) _ _
              (((mapR M ρ.to _).map (leaveAll M ρ j)).bind _)
            rw [Process.map_eq_bind, Process.bind_assoc]
            exact Shape.Conforms.mapR_bind ρ.to hdr.shape (ρ.back j) id _ _ _ _
              (fun q ⟨v, hq⟩ => by subst hq; exact hRest _) hCall
    | _, _, .guard key ps c ok why rest, path, env, _, K, f, hK => by
        by_cases hIn : j ∈ ps
        · simp only [project, dite_eq_left hIn, Term.denote_guard, shapeOf]
          rw [Shape.Conforms, ite_eq_left hIn]
          cases asBool M ok.1 (reveal M (ok.2.1 j hIn) (env.get c))
          · exact .inl rfl
          · exact .inr (Term.conforms rest path env K f hK)
        · simp only [project, dite_eq_right hIn, shapeOf]
          rw [Shape.Conforms, ite_eq_right hIn]
          exact Term.conforms rest path env K f hK
    | _, _, .choose key ps c ok gives onTrue onFalse results rest, path, env, _, K, f, hK => by
        have hRest := fun ys => Term.conforms rest path (env.extend results ys) K f hK
        by_cases hIn : j ∈ ps
        · simp only [project, dite_eq_left hIn, Term.denote_choose, Process.bind_assoc, shapeOf]
          rw [Shape.Conforms, ite_eq_left hIn, Shapes.Conforms, Shapes.Conforms, Shapes.Conforms]
          cases asBool M ok.1 (reveal M (ok.2.1 j hIn) (env.get c))
          · exact .inr (.inl (Term.conforms onFalse path env _ _ hRest))
          · exact .inl (Term.conforms onTrue path env _ _ hRest)
        · simp only [project, dite_eq_right hIn, Term.denote_op, Process.bind_assoc, shapeOf]
          rw [Shape.Conforms, ite_eq_right hIn]
          exact hRest _
    | _, _, .cases key ps x ok gives arms results rest, path, env, _, K, f, hK => by
        have hRest := fun ys => Term.conforms rest path (env.extend results ys) K f hK
        by_cases hIn : j ∈ ps
        · simp only [project, dite_eq_left hIn, Term.denote_cases, Process.bind_assoc, shapeOf]
          rw [Shape.Conforms, ite_eq_left hIn]
          exact Arms.conforms arms path env _ _ _ hRest
        · simp only [project, dite_eq_right hIn, Term.denote_op, Process.bind_assoc, shapeOf]
          rw [Shape.Conforms, ite_eq_right hIn]
          exact hRest _
    | _, _, .loop key ps times gives init inputs body results rest, path, env, B, K, f, hK => by
        have hRest := fun ys => Term.conforms rest path (env.extend results ys) K f hK
        by_cases hIn : j ∈ ps
        · simp only [project, dite_eq_left hIn, shapeOf]
          rw [Shape.Conforms, ite_eq_left hIn]
          have hStep : ∀ i st (K' : Program M B → Prop) (f' : _ → Program M B), (∀ st', K' (f' st')) →
              Shape.Conforms M fnStop (shapeOf body) j id (path ++ [.iteration key i]) K'
                (((roleSem M j fns rT).loopStep ps inputs
                  (fun path' env' => (project j body).denote (roleSem M j fns rT) path' env')
                  key path env i st).bind f') := by
            intro i st K' f' hK'
            simp only [Semantics.loopStep]
            rw [Process.bind_assoc]
            exact Term.conforms body _ _ K' _ fun _ => hK' _
          cases times with
          | fixed n =>
              simp only [projectLoop]
              erw [Term.denote_loop]
              rw [Process.bind_assoc]
              exact ⟨_, Shape.Iterations.of_iterate (shapeOf body) j key path _ _ hStep _ 0 _ _ fun _ => hRest _⟩
          | value c ok =>
              simp only [projectLoop]
              erw [Term.denote_loop]
              rw [Process.bind_assoc]
              exact ⟨_, Shape.Iterations.of_iterate (shapeOf body) j key path _ _ hStep _ 0 _ _ fun _ => hRest _⟩
        · simp only [project, dite_eq_right hIn, Term.denote_op, Process.bind_assoc, shapeOf]
          rw [Shape.Conforms, ite_eq_right hIn]
          exact hRest _
    | _, _, .block key number body results rest, path, env, _, K, f, hK => by
        have hRest := fun ys => Term.conforms rest path (env.extend results ys) K f hK
        simp only [project, Term.denote_block, Process.bind_assoc, shapeOf]
        rw [Shape.Conforms]
        exact Term.conforms body _ env _ _ hRest
    | _, _, .attempt key w owns inputs body results rest, path, env, _, K, f, hK => by
        have hRest := fun ys => Term.conforms rest path (env.extend results ys) K f hK
        simp only [project, Term.denote_attempt, Process.bind_assoc, shapeOf]
        rw [Shape.Conforms]
        by_cases hw : j ∈ w
        · simp only [hw, ↓reduceIte]
          refine .inr ⟨_, rfl, fun n => ?_⟩
          simp only [Process.bind]
          exact Term.conforms body path _ _ _ fun ys => ⟨_, rfl, fun _ => hRest ys⟩
        · simp only [hw, ↓reduceIte, Process.bind]
          exact Term.conforms body path _ _ _ fun ys => hRest ys
  /-- The arms: the process of the arm at the alternative conforms to one of the arms' shapes. -/
  theorem Arms.conforms :
      ∀ {Γ : Ctx (LTy V)} {mid payloads : List (LTy V)}
        (arms : Arms (protocolDialect V hs) Γ mid payloads) (path : List Frame)
        (env : Env (RV M j) Γ) (pick : Pick (RV M j) payloads) {B : Type}
        (K : Program M B → Prop) (f : HList (RV M j) mid → Program M B),
        (∀ vs, K (f vs)) →
          Shapes.Conforms M fnStop (shapesOf arms) j id path K
            (((projectArms j arms).denote (roleSem M j fns rT) path env pick).bind f)
    | _, _, _, .nil, _, _, pick, _, _, _, _ => nomatch pick
    | _, _, _, .cons inputs arm _, path, env, .here v, _, K, f, hK => by
        simp only [projectArms, shapesOf]
        rw [Shapes.Conforms]
        exact .inl (Term.conforms arm path _ K f hK)
    | _, _, _, .cons _ _ rest, path, env, .there p, _, K, f, hK => by
        simp only [projectArms, shapesOf]
        rw [Shapes.Conforms]
        exact .inr (Arms.conforms rest path env p K f hK)
end

end

/-! ## The table of a program, and a typed program -/

/-- What the functions of a program stop with, they stop with in the program without a protocol
after them. -/
theorem FnTable.StopsIn.of_fn {fnStop : Stop → Prop} {hs : Headers V} {hdr : FnHeader V}
    {inputs : Names hdr.ins} {body : Fn V hs.fns hdr inputs} {ok : FnConditions body}
    {rest : Defs V hs} {notes : BodyAnalysis.Annotations (LocalRaw V)}
    (h : FnTable.StopsIn (hs := ⟨hdr :: hs.fns, hs.protocols⟩) fnStop
      (Defs.fnTable M (.fn hdr inputs body ok rest notes))) :
    FnTable.StopsIn (hs := hs) fnStop (Defs.fnTable M rest) := by
  intro ins res o args
  cases o with
  | row key signature known => exact h (.row key signature known) args
  | owned o => exact h (.owned o) args
  | literal τ data reads => exact h (.literal τ data reads) args
  | call callee => exact h (.call (.tail callee)) args

/-- **Every role program of a program's table conforms to its header's shape.** -/
theorem Defs.rTable_conforms (fnStop : Stop → Prop) :
    ∀ {hs : Headers V} (defs : Defs V hs), FnTable.StopsIn fnStop (Defs.fnTable M defs) →
      RTable.Conforms fnStop (Defs.rTable M defs)
  | _, .nil, _ => fun _ p => nomatch p
  | _, .fn _ _ _ _ rest _, h => Defs.rTable_conforms fnStop rest (FnTable.StopsIn.of_fn h)
  | _, .protocol hdr inputs body ok rest, h => fun _ callee j path args => by
      cases callee with
      | head =>
          have hBody := Term.conforms fnStop j (Defs.fnTable M rest) (Defs.rTable M rest) h
            (Defs.rTable_conforms fnStop rest h) body path (Env.empty.extend inputs args)
            (fun q => ∃ v, q = .done v) .done fun vs => ⟨vs, rfl⟩
          rw [Process.bind_pure, ← ok.shaped] at hBody
          exact hBody
      | tail callee => exact Defs.rTable_conforms fnStop rest h _ callee j path args

unseal roleMeaning in
/-- **The meaning of a role of a typed protocol conforms to the protocol's shape**, then
returns, where the functions stop only as `fnStop` allows. -/
theorem roleMeaning_conforms (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (r : Role) (path : List Frame)
    (args : HList (RV M r) hdr.ins) (fnStop : Stop → Prop)
    (h : FnTable.StopsIn fnStop (Defs.fnTable M p.defs)) :
    Shape.Conforms M fnStop hdr.shape r id path (fun q => ∃ v, q = .done v)
      (roleMeaning M p callee r path args) :=
  Defs.rTable_conforms fnStop p.defs h hdr callee r path args

end

end Zkc.Core
