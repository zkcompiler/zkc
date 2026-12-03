module

public import Zkc.Core.Scheme.Checks
public import Zkc.Core.Scheme.Refs
public import Zkc.Core.Admission.Functions

public section

/-!
How a function of a program stops.

Where no function of a program has a guard of the reason `abort` (`Defs.fnsNoAbort`, which the
resolution of a scheme checks), no function stops with that reason, at any arguments
(`Defs.fnTable_noAbort`): by induction over the function's body, an operation of the core or
of the model stopping `undefined` alone, and a call being a function defined before. So what a
line of a scheme computes by a definition of the program, through a reference
(`TypedFnRef.eval_stops`, `SafeFnRef.eval_stops`), does not abort, and a retry around the
line does not take a stop of the line for an abort of the attempt.

A reference to a function that cannot stop and has no requirement (`TypedFnRef`), of an
admitted program, gives valid results on valid operands (`TypedFnRef.eval_valid`): what a
line computes by such a reference is defined wherever its operands are valid.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)


/-- No operation that the core owns stops with the reason `abort`. -/
theorem ownedOp_noAbort {ins res : List V.Ty} (o : OwnedOp V ins res)
    (args : HList M.Val ins) :
    (ownedOp M o args).Stops fun why => why.isAbort = false := by
  cases o with
  | natAdd | natMul | natPow | natEqual | natLess | boolAnd | boolOr | boolEqual | seqConcat =>
      obtain ⟨_, _, rfl⟩ := HList.two args; trivial
  | boolNot | seqLength | seqFill | seqUnsized | finToNat | finWiden
  | getTuple | getRecord | takeTuple | takeRecord | variant =>
      obtain ⟨_, rfl⟩ := HList.one args; trivial
  | makeSeq | makeTuple | makeRecord => trivial
  | natSub | natDiv | natRem =>
      obtain ⟨_, _, rfl⟩ := HList.two args; simp only [ownedOp]; split <;> trivial
  | seqAt =>
      obtain ⟨_, _, rfl⟩ := HList.two args; simp only [ownedOp]; split <;> trivial
  | seqSlice =>
      obtain ⟨_, _, _, rfl⟩ := HList.three args; simp only [ownedOp]; split <;> trivial
  | seqSized | natBelow | takeSeq =>
      obtain ⟨_, rfl⟩ := HList.one args; simp only [ownedOp]; split <;> trivial

private theorem local_every_bind {A B : Type} {p : Local A} {f : A → Local B}
    {R : Stop → Prop}
    (hp : p.Every (fun _ _ => True) (fun _ => True) R)
    (hf : ∀ a, (f a).Every (fun _ _ => True) (fun _ => True) R) :
    (p.bind f).Every (fun _ _ => True) (fun _ => True) R := by
  cases p with
  | done a => exact hf a
  | halt why => exact hp
  | call op _ => nomatch op

private theorem local_every_iterate {σ : Type} {step : Nat → σ → Local σ} {R : Stop → Prop}
    (hstep : ∀ i s, (step i s).Every (fun _ _ => True) (fun _ => True) R) :
    ∀ (n i : Nat) (s : σ),
      (Process.iterate n step i s).Every (fun _ _ => True) (fun _ => True) R
  | 0, _, _ => trivial
  | n + 1, i, s =>
      local_every_bind (hstep i s) (fun s' => local_every_iterate hstep n (i + 1) s')

mutual
  private theorem term_local_noAbort {fns : List (FnHeader V)} (table : FnTable M fns)
      (hTable : ∀ hdr (c : Member fns hdr) args,
        (table hdr c args).Stops fun why => why.isAbort = false) :
      ∀ {Γ outs} (t : Term (localDialect V fns) Γ outs) (path : List Frame) (env : Env M.Val Γ),
        Term.localNoAbort t = true →
        (t.denote (localSem M fns table) path env).Stops
          fun why => why.isAbort = false
    | _, _, .ret _, _, _, _ => trivial
    | _, _, .op key o operands results rest, path, env, hNo => by
        rw [Term.denote_op]
        refine local_every_bind ?_ (fun ys => term_local_noAbort table hTable rest path _ hNo)
        cases o with
        | row key sig known =>
            dsimp only [localSem, localOp]
            cases M.apply key sig known (env.all operands) <;> trivial
        | owned o' => exact ownedOp_noAbort M o' (env.all operands)
        | literal _ _ _ => trivial
        | call callee => exact hTable _ callee (env.all operands)
    | _, _, .guard key w c ok why rest, path, env, hNo => by
        simp only [Term.localNoAbort, Bool.and_eq_true, decide_eq_true_eq] at hNo
        rw [Term.denote_guard]
        cases (localSem M fns table).holds ok (env.get c)
        · show (Stop.declared why ⟨path, key⟩).isAbort = false
          cases why <;> first | rfl | exact absurd rfl hNo.1
        · exact term_local_noAbort table hTable rest path env hNo.2
    | _, _, .choose _ _ c ok _ onTrue onFalse _ rest, path, env, hNo => by
        simp only [Term.localNoAbort, Bool.and_eq_true] at hNo
        rw [Term.denote_choose]
        refine local_every_bind ?_ (fun ys => term_local_noAbort table hTable rest path _ hNo.2)
        cases (localSem M fns table).holds ok (env.get c)
        · exact term_local_noAbort table hTable onFalse path env hNo.1.2
        · exact term_local_noAbort table hTable onTrue path env hNo.1.1
    | _, _, .cases _ _ x ok _ arms _ rest, path, env, hNo => by
        simp only [Term.localNoAbort, Bool.and_eq_true] at hNo
        rw [Term.denote_cases]
        exact local_every_bind
          (arms_local_noAbort table hTable arms path env ((localSem M fns table).pick ok (env.get x)) hNo.1)
          (fun ys => term_local_noAbort table hTable rest path _ hNo.2)
    | _, _, .loop key w times _ initial inputs body _ rest, path, env, hNo => by
        simp only [Term.localNoAbort, Bool.and_eq_true] at hNo
        rw [Term.denote_loop]
        refine local_every_bind ?_ (fun _ => term_local_noAbort table hTable rest path _ hNo.2)
        exact local_every_iterate (fun i st => by
          dsimp only [Semantics.loopStep]
          exact local_every_bind (term_local_noAbort table hTable body (path ++ [.iteration key i]) _ hNo.1)
            (fun _ => trivial)) _ 0 _
    | _, _, .block key number body _ rest, path, env, hNo => by
        simp only [Term.localNoAbort, Bool.and_eq_true] at hNo
        rw [Term.denote_block]
        exact local_every_bind
          (term_local_noAbort table hTable body (path ++ [.iteration key number]) env hNo.1)
          (fun ys => term_local_noAbort table hTable rest path _ hNo.2)
    | _, _, .attempt _ _ _ _ body _ rest, path, env, hNo => by
        simp only [Term.localNoAbort, Bool.and_eq_true] at hNo
        rw [Term.denote_attempt]
        dsimp only [localSem, Process.bind]
        exact local_every_bind
          (term_local_noAbort table hTable body path _ hNo.1)
          (fun ys => term_local_noAbort table hTable rest path _ hNo.2)

  private theorem arms_local_noAbort {fns : List (FnHeader V)} (table : FnTable M fns)
      (hTable : ∀ hdr (c : Member fns hdr) args,
        (table hdr c args).Stops fun why => why.isAbort = false) :
      ∀ {Γ mid payloads} (arms : Arms (localDialect V fns) Γ mid payloads)
        (path : List Frame) (env : Env M.Val Γ) (p : Pick M.Val payloads),
        Arms.localNoAbort arms = true →
        (arms.denote (localSem M fns table) path env p).Stops
          fun why => why.isAbort = false
    | _, _, _, .nil, _, _, p, _ => nomatch p
    | _, _, _, .cons _ arm _, path, env, .here _, hNo => by
        simp only [Arms.localNoAbort, Bool.and_eq_true] at hNo
        exact term_local_noAbort table hTable arm path _ hNo.1
    | _, _, _, .cons _ _ rest, path, env, .there p, hNo => by
        simp only [Arms.localNoAbort, Bool.and_eq_true] at hNo
        exact arms_local_noAbort table hTable rest path env p hNo.2
end

/-- **No function of a program stops with the reason `abort`**, where no function has a guard
of that reason (`Defs.fnsNoAbort`): a function stops by a guard of its own, by an operation,
which stops `undefined`, or by a function that it calls. -/
theorem Defs.fnTable_noAbort :
    ∀ {hs : Headers V} (defs : Defs V hs),
      Defs.fnsNoAbort defs = true →
      ∀ hdr (c : Member hs.fns hdr) args,
        (Defs.fnTable M defs hdr c args).Stops
          fun why => why.isAbort = false
  | _, .nil, _, _, c, _ => nomatch c
  | _, .fn _ inputs body _ rest _, hNo, _, c, args => by
      simp only [Defs.fnsNoAbort, Bool.and_eq_true] at hNo
      cases c with
      | head =>
          exact term_local_noAbort M (Defs.fnTable M rest) (Defs.fnTable_noAbort rest hNo.2)
            body [] (Env.empty.extend inputs args) hNo.1
      | tail c' => exact Defs.fnTable_noAbort rest hNo.2 _ c' args
  | _, .protocol _ _ _ _ rest, hNo, hdr, c, args =>
      Defs.fnTable_noAbort rest hNo hdr c args


variable {M}

/-- A stop of a computation with no effect, as a result, is a stop of the computation. -/
theorem Local.result_stop {A : Type} {P : Stop → Prop} :
    ∀ {p : Local A} {why : Stop}, p.Stops P → Local.result p = .error why → P why
  | .done _, _, _, failed => nomatch failed
  | .halt _, _, stops, failed => by cases failed; exact stops
  | .call op _, _, _, _ => nomatch op

/-- What a reference to a function computes stops as the functions do. -/
theorem TypedFnRef.eval_stops {fns : List (FnHeader V)} {ins outs : List V.Ty}
    {P : Stop → Prop} {table : FnTable M fns}
    (stops : ∀ hdr (c : Member fns hdr) args, (table hdr c args).Stops P)
    (ref : TypedFnRef V fns ins outs) (args : HList M.Val ins) :
    (ref.eval M table args).Stops P := by
  obtain ⟨hdr, member, insEq, outsEq, _, _⟩ := ref
  subst insEq
  subst outsEq
  exact stops hdr member args

/-- **A reference to a function that cannot stop and has no requirement, of an admitted
program, gives valid results on valid operands.** -/
theorem TypedFnRef.eval_valid (a : Admitted V) {ins outs : List V.Ty}
    (ref : TypedFnRef V a.program.headers.fns ins outs) (args : HList M.Val ins)
    (valid : args.All M.Valid) :
    ∃ results, Local.result (ref.eval M (Defs.fnTable M a.program.defs) args) = .ok results ∧
      results.All M.Valid := by
  obtain ⟨hdr, member, insEq, outsEq, uncond, quiet⟩ := ref
  subst insEq
  subst outsEq
  have required : FnHeader.Required M (Defs.fnTable M a.program.defs) hdr args := by
    intro requirement inside
    rw [uncond] at inside
    cases inside
  have never := a.fn_returns M member args valid required quiet
  show ∃ results, Local.result (Defs.fnTable M a.program.defs hdr member args) = .ok results ∧ _
  cases ran : Defs.fnTable M a.program.defs hdr member args with
  | done results => exact ⟨results, rfl, a.fn_valid M member args results valid ran⟩
  | halt why => rw [ran] at never; exact never.elim
  | call op _ => exact nomatch op

/-- And a reference to a function that may stop. -/
theorem SafeFnRef.eval_stops {fns : List (FnHeader V)} {ins outs : List V.Ty}
    {P : Stop → Prop} {table : FnTable M fns}
    (stops : ∀ hdr (c : Member fns hdr) args, (table hdr c args).Stops P)
    (ref : SafeFnRef V fns ins outs) (args : HList M.Val ins) :
    (ref.eval M table args).Stops P := by
  obtain ⟨hdr, member, insEq, outsEq, _⟩ := ref
  subst insEq
  subst outsEq
  exact stops hdr member args

end

end Zkc.Core
