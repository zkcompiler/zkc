module

public import Zkc.Core.Meaning.Fold
public import Zkc.Core.Process.Each
import Zkc.Core.Meaning.ValidValues
import Zkc.Core.Program.ListsLemmas

@[expose] public section

/-!
What a term keeps of the values in scope, once for every dialect.

A property of values by type (`Good`) and a condition on effects (`here`) are kept by a
semantics on the operations that satisfy `good` (`Semantics.Keeps`): such an operation on
values that have the property asks only effects that satisfy the condition and, on every path
of permitted replies, returns values that have it; the alternative of a variant, the number of
an iteration, the marks of an attempt and what a loop collects have it too. Then a term whose
every operation satisfies `good` (`Term.EveryOp`), from an environment whose every value has
the property, asks only such effects and returns such values (`Term.each`). It is the fold of
`Meaning/Fold.lean` with one invariant: nothing here names a dialect, a model or what the
property is. The validity of a role's values and what a role holds of the sealed values are
this at two properties.
-/

namespace Zkc.Core

section
variable {D : Dialect}

/-! ## Every operation of a term -/

mutual
  /-- Every operation of a term satisfies a condition. -/
  def Term.EveryOp (good : ∀ {ins res : List D.Ty}, D.Op ins res → Prop) :
      {Γ : Ctx D.Ty} → {outs : List D.Ty} → Term D Γ outs → Prop
    | _, _, .ret _ => True
    | _, _, .step _ i _ rest => Instr.EveryOp good i ∧ Term.EveryOp good rest
  /-- The same, for what one instruction runs. -/
  def Instr.EveryOp (good : ∀ {ins res : List D.Ty}, D.Op ins res → Prop) :
      {Γ : Ctx D.Ty} → {mid : List D.Ty} → Instr D Γ mid → Prop
    | _, _, .op o _ => good o
    | _, _, .guard .. => True
    | _, _, .choose _ _ _ _ onTrue onFalse => Term.EveryOp good onTrue ∧ Term.EveryOp good onFalse
    | _, _, .cases _ _ _ _ arms => Arms.EveryOp good arms
    | _, _, .loop _ _ _ _ _ body => Term.EveryOp good body
    | _, _, .block _ body => Term.EveryOp good body
    | _, _, .attempt _ _ _ body => Term.EveryOp good body
  /-- The same, for the arms of a case analysis. -/
  def Arms.EveryOp (good : ∀ {ins res : List D.Ty}, D.Op ins res → Prop) :
      {Γ : Ctx D.Ty} → {mid payloads : List D.Ty} → Arms D Γ mid payloads → Prop
    | _, _, _, .nil => True
    | _, _, _, .cons _ arm rest => Term.EveryOp good arm ∧ Arms.EveryOp good rest
end

mutual
  /-- A condition that every operation satisfies is satisfied by every operation of a term. -/
  theorem Term.everyOp_of_all {good : ∀ {ins res : List D.Ty}, D.Op ins res → Prop}
      (all : ∀ {ins res : List D.Ty} (o : D.Op ins res), good o) :
      ∀ {Γ : Ctx D.Ty} {outs : List D.Ty} (t : Term D Γ outs), t.EveryOp good
    | _, _, .ret _ => trivial
    | _, _, .step _ i _ rest => ⟨Instr.everyOp_of_all all i, Term.everyOp_of_all all rest⟩
  theorem Instr.everyOp_of_all {good : ∀ {ins res : List D.Ty}, D.Op ins res → Prop}
      (all : ∀ {ins res : List D.Ty} (o : D.Op ins res), good o) :
      ∀ {Γ : Ctx D.Ty} {mid : List D.Ty} (i : Instr D Γ mid), i.EveryOp good
    | _, _, .op o _ => all o
    | _, _, .guard .. => trivial
    | _, _, .choose _ _ _ _ onTrue onFalse =>
        ⟨Term.everyOp_of_all all onTrue, Term.everyOp_of_all all onFalse⟩
    | _, _, .cases _ _ _ _ arms => Arms.everyOp_of_all all arms
    | _, _, .loop _ _ _ _ _ body => Term.everyOp_of_all all body
    | _, _, .block _ body => Term.everyOp_of_all all body
    | _, _, .attempt _ _ _ body => Term.everyOp_of_all all body
  theorem Arms.everyOp_of_all {good : ∀ {ins res : List D.Ty}, D.Op ins res → Prop}
      (all : ∀ {ins res : List D.Ty} (o : D.Op ins res), good o) :
      ∀ {Γ : Ctx D.Ty} {mid payloads : List D.Ty} (arms : Arms D Γ mid payloads),
        arms.EveryOp good
    | _, _, _, .nil => trivial
    | _, _, _, .cons _ arm rest => ⟨Term.everyOp_of_all all arm, Arms.everyOp_of_all all rest⟩
end

/-! ## What a semantics keeps -/

/-- **A semantics keeps a property of its values and a condition on its effects**, on the
operations that satisfy `good`, against the permitted replies. -/
structure Semantics.Keeps (sem : Semantics D) (permitted : ∀ op, sem.S.Reply op → Prop)
    (here : sem.S.Op → Prop) (Good : ∀ a, sem.Val a → Prop)
    (good : ∀ {ins res : List D.Ty}, D.Op ins res → Prop) : Prop where
  /-- An operation that satisfies `good`, on values that have the property. -/
  op : ∀ {ins res : List D.Ty} (key : Key) (o : D.Op ins res) (path : List Frame)
    (args : HList sem.Val ins), good o → args.All Good →
    (sem.op key o path args).Each permitted here (fun ys => ys.All Good) (fun _ => True)
  /-- The payload of the alternative of a variant that has the property. -/
  pick : ∀ {w : D.Who} {t : D.Ty} {payloads : List D.Ty} (ok : D.Alternatives w t payloads)
    (v : sem.Val t), Good t v → (sem.pick ok v).All Good
  /-- The number of an iteration. -/
  index : ∀ (w : D.Who) (i : Nat), Good (D.index w) (sem.index w i)
  /-- The beginning of an attempt, and its number. -/
  begin : ∀ (w : D.Who) (key : Key) (path : List Frame),
    (sem.begin w key path).Each permitted here (Good (D.index w)) (fun _ => True)
  /-- The end of an attempt. -/
  settle : ∀ (w : D.Who) (key : Key) (path : List Frame),
    (sem.settle w key path).Each permitted here (fun _ => True) (fun _ => True)
  /-- What a loop collects of values that have the property, as many as its size says. -/
  collect : ∀ (size : Option Nat) (a : D.Ty) (vs : List (sem.Val a)),
    (∀ n, size = some n → vs.length = n) → (∀ v, v ∈ vs → Good a v) →
    Good (D.collected size a) (sem.collect size a vs)

variable {sem : Semantics D} {Good : ∀ a, sem.Val a → Prop}

/-- The values of variables have a property that every value in scope has. -/
theorem Env.all_good {Γ : Ctx D.Ty} {env : Env sem.Val Γ}
    (scope : ∀ a (x : Var Γ a), Good a (env.get x)) :
    ∀ {items : List D.Ty} (xs : HList (Var Γ) items), (env.all xs).All Good
  | [], .nil => trivial
  | _ :: _, .cons x rest => ⟨scope _ x, Env.all_good scope rest⟩

/-- What holds of every value under one condition holds under a weaker one. -/
theorem HList.All.imp {α : Type} {F : α → Type} {P P' : ∀ a, F a → Prop}
    (weaker : ∀ a v, P a v → P' a v) : ∀ {types : List α} {xs : HList F types},
      xs.All P → xs.All P'
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, every => ⟨weaker _ _ every.1, HList.All.imp weaker every.2⟩

/-- Two lists of values that have a property, one after the other. -/
theorem HList.all_append {α : Type} {F : α → Type} {P : ∀ a, F a → Prop} :
    ∀ {as bs : List α} {xs : HList F as} {ys : HList F bs},
      xs.All P → ys.All P → (xs.append ys).All P
  | [], _, .nil, _, _, second => second
  | _ :: _, _, .cons _ _, _, first, second => ⟨first.1, HList.all_append first.2 second⟩

/-- The two parts of a list of values that have a property. -/
theorem HList.all_split {α : Type} {F : α → Type} {P : ∀ a, F a → Prop} :
    ∀ (as : List α) {bs : List α} (xs : HList F (as ++ bs)),
      xs.All P → (HList.split as xs).1.All P ∧ (HList.split as xs).2.All P
  | [], _, _, all => ⟨trivial, all⟩
  | _ :: as, _, .cons _ rest, all =>
      ⟨⟨all.1, (HList.all_split as rest all.2).1⟩, (HList.all_split as rest all.2).2⟩

/-- What a loop has collected after a number of iterations: as many values of each type, each
with the property. -/
def Semantics.Collected (sem : Semantics D) (Good : ∀ a, sem.Val a → Prop) (count : Nat) :
    {each : List D.Ty} → HList (fun a => List (sem.Val a)) each → Prop :=
  HList.All fun a xs => (∀ v, v ∈ xs → Good a v) ∧ xs.length = count

/-- Nothing is collected before the first iteration. -/
theorem Semantics.collected_empties (sem : Semantics D) (Good : ∀ a, sem.Val a → Prop) :
    ∀ (each : List D.Ty), sem.Collected Good 0 (HList.empties (V := sem.Val) each)
  | [] => trivial
  | _ :: rest => ⟨⟨fun _ found => (nomatch found), rfl⟩, sem.collected_empties Good rest⟩

/-- One more iteration's values. -/
theorem Semantics.collected_push :
    ∀ {each : List D.Ty} {acc : HList (fun a => List (sem.Val a)) each}
      {step : HList sem.Val each} {count : Nat},
      sem.Collected Good count acc → step.All Good →
      sem.Collected Good (count + 1) (HList.push acc step)
  | [], .nil, .nil, _, _, _ => trivial
  | _ :: _, .cons xs _, .cons v _, _, before, now => by
      refine ⟨⟨fun w found => ?_, by simp [before.1.2]⟩, Semantics.collected_push before.2 now.2⟩
      rcases List.mem_cons.mp found with rfl | found
      · exact now.1
      · exact before.1.1 w found

/-- What a loop gives of what it collected. -/
theorem Semantics.collected_good {permitted : ∀ op, sem.S.Reply op → Prop}
    {here : sem.S.Op → Prop} {good : ∀ {ins res : List D.Ty}, D.Op ins res → Prop}
    (keeps : sem.Keeps permitted here Good good) (size : Option Nat) (count : Nat)
    (sized : ∀ n, size = some n → count = n) :
    ∀ {each : List D.Ty} (acc : HList (fun a => List (sem.Val a)) each),
      sem.Collected Good count acc → (sem.collected size acc).All Good
  | [], .nil, _ => trivial
  | a :: _, .cons xs rest, all =>
      ⟨keeps.collect size a xs.reverse
          (fun n e => by rw [List.length_reverse]; exact all.1.2.trans (sized n e))
          (fun v found => all.1.1 v (List.mem_reverse.mp found)),
        Semantics.collected_good keeps size count sized rest all.2⟩

/-! ## The term -/

variable {permitted : ∀ op, sem.S.Reply op → Prop} {here : sem.S.Op → Prop}
  {good : ∀ {ins res : List D.Ty}, D.Op ins res → Prop}

mutual
  /-- **A term whose operations a semantics keeps the property on**, from an environment whose
  every value has it: each effect satisfies the condition and what the term returns has the
  property, on every path of permitted replies. -/
  theorem Term.each (keeps : sem.Keeps permitted here Good good) :
      ∀ {Γ : Ctx D.Ty} {outs : List D.Ty} (t : Term D Γ outs) (path : List Frame)
        (env : Env sem.Val Γ), t.EveryOp good → (∀ a (x : Var Γ a), Good a (env.get x)) →
        (t.denote sem path env).Each permitted here (fun ys => ys.All Good) (fun _ => True)
    | _, _, .ret exit, _, _, _, scope => Env.all_good scope exit
    | _, _, .op key o operands results rest, path, env, every, scope => by
        rw [Term.denote_op, Process.Each.bind_iff]
        exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun ys all => Term.each keeps rest path _ every.2
            (Env.extend_preserves scope results ys all))
          (fun _ _ => trivial)
          (keeps.op key o path (env.all operands) every.1 (Env.all_good scope operands))
    | _, _, .guard key w c ok why rest, path, env, every, scope => by
        rw [Term.denote_guard]
        cases sem.holds ok (env.get c)
        · trivial
        · exact Term.each keeps rest path env every.2 scope
    | _, _, .choose key w c ok gives onTrue onFalse results rest, path, env, every, scope => by
        rw [Term.denote_choose, Process.Each.bind_iff]
        have arm : (bif sem.holds ok (env.get c) then onTrue.denote sem path env
            else onFalse.denote sem path env).Each permitted here (fun ys => ys.All Good)
              (fun _ => True) := by
          cases sem.holds ok (env.get c)
          · exact Term.each keeps onFalse path env every.1.2 scope
          · exact Term.each keeps onTrue path env every.1.1 scope
        exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun ys all => Term.each keeps rest path _ every.2
            (Env.extend_preserves scope results ys all))
          (fun _ _ => trivial) arm
    | _, _, .cases key w x ok gives arms results rest, path, env, every, scope => by
        rw [Term.denote_cases, Process.Each.bind_iff]
        exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun ys all => Term.each keeps rest path _ every.2
            (Env.extend_preserves scope results ys all))
          (fun _ _ => trivial)
          (Arms.each keeps arms path env every.1 scope _ (keeps.pick ok (env.get x) (scope _ x)))
    | _, _, .loop (carried := carried) (each := each) key w times gives initial inputs body
        results rest, path, env, every, scope => by
        rw [Term.denote_loop, Process.Each.bind_iff]
        have iterated : ∀ (n i : Nat) (s : sem.LoopState carried each),
            s.1.All Good ∧ sem.Collected Good i s.2 →
            (Process.iterate n (sem.loopStep w inputs
              (fun at_ inside => body.denote sem at_ inside) key path env) i s).Each
              permitted here
              (fun st => st.1.All Good ∧ sem.Collected Good (i + n) st.2) (fun _ => True) := by
          intro n
          induction n with
          | zero => intro i s held; exact held
          | succ m ih =>
              intro i s held
              simp only [Process.iterate, Semantics.loopStep]
              rw [Process.Each.bind_iff, Process.Each.bind_iff]
              exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
                (fun ys all => by
                  have parts := HList.all_split carried ys all
                  have next := ih (i + 1)
                    ((HList.split carried ys).1, s.2.push (HList.split carried ys).2)
                    ⟨parts.1, Semantics.collected_push held.2 parts.2⟩
                  simpa [Process.Each.done_iff, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                    using next)
                (fun _ _ => trivial)
                (Term.each keeps body (path ++ [.iteration key i]) _ every.1
                  (Env.extend_preserves scope inputs (.cons (sem.index w i) s.1)
                    ⟨keeps.index w i, held.1⟩))
        have run := iterated (sem.times times env) 0 (env.all initial, HList.empties each)
          ⟨Env.all_good scope initial, sem.collected_empties Good each⟩
        refine Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun st held => Term.each keeps rest path _ every.2
            (Env.extend_preserves scope results _
              (HList.all_append held.1
                (Semantics.collected_good keeps times.size (sem.times times env)
                  (by
                    intro n e
                    cases times with
                    | fixed m => cases e; rfl
                    | value _ _ => cases e)
                  st.2 (by simpa using held.2)))))
          (fun _ _ => trivial) run
    | _, _, .block key number body results rest, path, env, every, scope => by
        rw [Term.denote_block, Process.Each.bind_iff]
        exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun ys all => Term.each keeps rest path _ every.2
            (Env.extend_preserves scope results ys all))
          (fun _ _ => trivial)
          (Term.each keeps body (path ++ [.iteration key number]) env every.1 scope)
    | _, _, .attempt key w owns inputs body results rest, path, env, every, scope => by
        rw [Term.denote_attempt, Process.Each.bind_iff]
        exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
          (fun n numbered => by
            rw [Process.Each.bind_iff]
            exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
              (fun ys all => by
                rw [Process.Each.bind_iff]
                exact Process.Each.mono (fun _ _ h => h) (fun _ h => h)
                  (fun _ _ => Term.each keeps rest path _ every.2
                    (Env.extend_preserves scope results ys all))
                  (fun _ _ => trivial) (keeps.settle w key path))
              (fun _ _ => trivial)
              (Term.each keeps body path _ every.1
                (Env.extend_preserves scope inputs (.cons n .nil) ⟨numbered, trivial⟩)))
          (fun _ _ => trivial) (keeps.begin w key path)
  /-- The same, for the arms of a case analysis at an alternative whose payload has the
  property. -/
  theorem Arms.each (keeps : sem.Keeps permitted here Good good) :
      ∀ {Γ : Ctx D.Ty} {mid payloads : List D.Ty} (arms : Arms D Γ mid payloads)
        (path : List Frame) (env : Env sem.Val Γ), arms.EveryOp good →
        (∀ a (x : Var Γ a), Good a (env.get x)) →
        (p : Pick sem.Val payloads) → p.All Good →
        (arms.denote sem path env p).Each permitted here (fun ys => ys.All Good) (fun _ => True)
    | _, _, _, .nil, _, _, _, _, p, _ => nomatch p
    | _, _, _, .cons inputs arm _, path, env, every, scope, .here v, held =>
        Term.each keeps arm path (env.extend inputs (.cons v .nil)) every.1
          (Env.extend_preserves scope inputs (.cons v .nil) ⟨held, trivial⟩)
    | _, _, _, .cons _ _ rest, path, env, every, scope, .there p, held =>
        Arms.each keeps rest path env every.2 scope p held
end

end

end Zkc.Core
