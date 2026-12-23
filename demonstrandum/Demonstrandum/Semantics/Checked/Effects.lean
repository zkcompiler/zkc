module

public import Demonstrandum.Semantics.Checked.SafeLaws
public import Demonstrandum.Semantics.Checked.Body

/-!
# Operation bounds independent of successful return

Track all outward operations, even on branches ending in a fault. Unlike
a typing judgment this bound needs no assumptions on argument shapes.
A local handler replaces the operations it handles with those of its body.
-/

namespace Demonstrandum.Effects

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/- Bound the operations of a free process. -/
section

variable {v : Vocabulary} {I : Interpretation v} {α β : Type} {p : Process I α}
variable {keys more : List OperationKey} {f : α → Process I β}

/-- Every operation on every branch is in the given list, irrespective of replies. -/
def Only (ks : List OperationKey) (p : Process I α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun node _ after => match node with
      | .inl a => a.declaration.key ∈ ks ∧ ∀ ans, after ans
      | .inr _ => True) p

theorem Only.done {x : α} : Only keys (pure x : Process I α) := trivial
theorem Only.exit {e : Ending} : Only keys (Demonstrandum.exit e : Process I α) := trivial
theorem Only.orEnd {a : Except Ending α} : Only keys (Demonstrandum.orEnd (I := I) a) := by
  cases a
  · exact .exit
  · exact .done

theorem Only.bind (hp : Only keys p) (next : ∀ t, Only keys (f t)) :
    Only keys (p >>= f) := by
  induction p using OracleComp.inductionOn with
  | pure a => rw [pure_bind]; exact next a
  | query_bind q k ih =>
    rw [bind_assoc]
    cases q with
    | inl a => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    | inr => exact trivial

theorem Only.map (hp : Only keys p) (g : α → β) : Only keys (g <$> p) := by
  rw [map_eq_bind_pure_comp]; exact hp.bind (fun _ => .done)

/-- The first part of a process that asks only listed operations asks only them. -/
theorem Only.first (hp : Only keys (p >>= f)) : Only keys p := by
  induction p using OracleComp.inductionOn with
  | pure => exact .done
  | query_bind q k ih =>
    rw [bind_assoc] at hp
    cases q with
    | inl a => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
    | inr => exact trivial

/-- A process whose value goes through a function asks only listed operations where the whole
does. -/
theorem Only.of_map {g : α → β} (hp : Only keys (g <$> p)) : Only keys p := by
  rw [map_eq_bind_pure_comp] at hp
  exact hp.first

/-- What follows a value that the first part of a process can give asks only listed operations
where the whole does. -/
theorem Only.after (hp : Only keys (p >>= f)) {a : α} (reached : a ∈ support p) :
    Only keys (f a) := by
  induction p using OracleComp.inductionOn with
  | pure b =>
    rw [pure_bind] at hp
    simp only [support_pure, Set.mem_singleton_iff] at reached
    exact reached ▸ hp
  | query_bind q k ih =>
    rw [bind_assoc] at hp
    rw [mem_support_bind_iff] at reached
    obtain ⟨r, -, reached⟩ := reached
    cases q with
    | inl => exact ih r (hp.2 r) reached
    | inr => exact nomatch r

theorem Only.mono (hp : Only keys p) (sub : keys ⊆ more) : Only more p := by
  induction p using OracleComp.inductionOn with
  | pure => exact .done
  | query_bind q k ih =>
    cases q with
    | inl a => exact ⟨sub hp.1, fun r => ih r (hp.2 r)⟩
    | inr => exact trivial

/-- A process that performs no operation is how it ends: a value, or an exit. -/
theorem orEnd_of_only (only : Only [] p) : ∃ outcome, p = Demonstrandum.orEnd outcome := by
  induction p using OracleComp.inductionOn with
  | pure value => exact ⟨.ok value, rfl⟩
  | query_bind node rest _ =>
    cases node with
    | inl operation => exact absurd only.1 List.not_mem_nil
    | inr which =>
      exact ⟨.error which, congrArg _ (funext fun impossible => nomatch (impossible : Empty))⟩

end

/- Preserve a bound on operations across arbitrary loop bodies and searches. -/
section

variable {v : Vocabulary} {I : Interpretation v} {keys : List OperationKey} {ns is : List Nat}
variable {vs : List (Val I.carrier)}

theorem Only.collecting {σ : Type} {length : Nat} {β : Fin length → Type}
    (each : (i : Fin length) → StateT σ (Process I) (β i))
    (step : ∀ i s, Only keys ((each i).run s)) :
    (n : Nat) → (a : Array ((i : Fin length) × β i)) →
    (within : n ≤ length) → (size : a.size = length - n) →
    (order : ∀ (j : Nat) (lt : j < a.size), (a[j]'lt).1.val = j) →
    (s : σ) → Only keys ((collectFrom each a n within size order).run s)
  | 0, _, _, _, _, _ => by simp only [collectFrom, StateT.run_pure]; exact .done
  | n + 1, _, _, _, _, s => by
    simp only [collectFrom, StateT.run_bind]
    exact (step _ s).bind (fun _ => Only.collecting each step n _ _ _ _ _)

theorem Only.iterate {σ : Type} (n : Nat) {ι : Fin n → Type}
    (body : (i : Fin n) → σ → Process I (σ × ι i))
    (step : ∀ i s, Only keys (body i s)) (s : σ) :
    Only keys (rounds n body s) := by
  unfold rounds collect
  refine (Only.collecting _ ?_ n _ _ _ _ s).map _
  intro i s
  exact (step i s).map _

theorem Only.searching {σ ρ : Type}
    (body : Nat → σ → Process I (σ ⊕ ρ)) (step : ∀ i s, Only keys (body i s))
    (n i : Nat) (s : σ) : Only keys (searchFrom body n i s) := by
  induction n generalizing i s with
  | zero => rw [searchFrom]; exact .done
  | succ n ih =>
    rw [searchFrom]
    refine (step i s).bind ?_
    rintro (t | r)
    · exact ih _ _
    · exact .done

variable {bound : Size} {initial : Nat} {over : List Nat}
    {run : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)}

theorem Only.loop (each : ∀ i a c l, Only keys (run i a c l)) :
    Only keys (loopMeaning ns is vs bound initial over run) := by
  unfold loopMeaning
  split
  · refine Only.map (.iterate _ _ ?_ _) _
    intro i s
    split
    · apply (each _ _ _ _).bind
      intro result
      split
      · exact .done
      · exact .exit
    · exact .exit
  · exact .exit

theorem Only.atSearch (each : ∀ i a c l, Only keys (run i a c l)) :
    Only keys (searchMeaning ns is vs bound initial over run) := by
  unfold searchMeaning
  split
  · unfold search
    refine Only.map (.searching _ ?_ _ _ _) _
    intro i s
    split
    · apply (each _ _ _ _).bind
      intro result
      split
      · exact .done
      · exact .done
      · exact .exit
    · exact .exit
  · exact .exit

theorem Only.branch {form : BranchForm} {c : Option (Val I.carrier)} {n : Nat}
    {arms : Nat → List (Val I.carrier) → Process I (Val I.carrier)}
    (each : ∀ i a, Only keys (arms i a)) :
    Only keys (branchMeaning form c n vs arms) := by
  unfold branchMeaning
  split <;> first | exact each _ _ | exact .exit

end

/- Bound operations at a slot and under a handler without any premises on input shapes. -/
section

variable {v : Vocabulary} {I : Interpretation v} {α : Type} {keys more : List OperationKey}
variable {env : Environment I} {ns is : List Nat} {vs : List (Val I.carrier)}
variable {k : OperationKey} {pos : Nat} {given : List Size} {args : List Nat}
variable {bs : List (List OperationKey)} {pkg : PackageSignature}

/-- A local handler can forward an operation only if it does not provide it. -/
def HandlerBound (uses provides : List OperationKey) (h : PackageHandler I) :=
  ∀ a : Operation I, (∀ s, Only uses ((h a).run s)) ∨
    (a.declaration.key ∉ provides ∧ ∀ s, (h a).run s = (·, s) <$> perform a)

def Restricts (bs : List (List OperationKey)) (s : Signature) (f : Meaning I) :=
  ∀ ns vs, Only (s.interface.at bs).keys (f ns vs)

def Regulates (bs : List (List OperationKey)) (pkg : PackageSignature) (f : PackageMeaning I) :=
  ∀ ns vs h, f ns vs = .ok h → HandlerBound (pkg.uses.at bs).keys pkg.provides h

theorem Only.run {p : Process I α} {h : PackageHandler I}
    (covers : HandlerBound keys more h) (used : Only (keys ++ more) p)
    (s : PackageState I) :
    Only keys ((simulateQ (underPackage I h) p).run s) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure => exact .done
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases q with
    | inl a =>
      have allowed : Only keys ((h a).run s) := by
        rcases covers a with yes | ⟨no, same⟩
        · exact yes s
        rw [same]
        refine Only.map ?_ _
        exact ⟨(List.mem_append.mp used.1).resolve_right no, fun _ => trivial⟩
      exact allowed.bind (fun result => ih _ (used.2 result.1) result.2)
    | inr e =>
      change Only keys ((liftM (liftM ((signature I).query (.inr e)) :
        Process I (control.Range e)) : StateT (PackageState I) (Process I) _).run s >>= _)
      rw [StateT.run_monadLift, bind_assoc]
      exact trivial

theorem Only.call {f : Meaning I}
    (hit : env.slots[pos]? = some f)
    (limit : ∀ ns vs, Only keys (f ns vs)) :
    Only keys (callMeaning env ns is vs pos given args) := by
  unfold callMeaning
  split
  next a b c eq =>
    obtain ⟨_, found, rest⟩ := ok_of_bind eq
    obtain ⟨_, _, rest⟩ := ok_of_bind rest
    obtain ⟨_, _, final⟩ := ok_of_bind rest
    cases final
    cases Option.some.inj ((some_of_inScope found).symm.trans hit)
    exact limit _ _
  next => exact .exit

theorem actualKey {a : Operation I} {ts : List GroundTy}
    (hit : Operation.ofValues I k ns ts vs = .ok a) : a.declaration.key = k := by
  unfold Operation.ofValues at hit
  split at hit
  · cases hit
  next d hd =>
    split at hit
    · split at hit
      · cases hit; exact Vocabulary.operationInScope?_key hd
      · cases hit
    · cases hit

theorem Only.operation {st : StaticArgs} (ok : k ∈ keys) :
    Only keys (evalOperation I env ns is vs k st args) := by
  unfold evalOperation
  split
  next a eq =>
    obtain ⟨_, _, rest⟩ := ok_of_bind eq
    obtain ⟨_, _, hit⟩ := ok_of_bind rest
    refine Only.map ?_ _
    exact ⟨(actualKey hit).symm ▸ ok, fun _ => trivial⟩
  next => exact .exit

theorem Only.running {f : PackageMeaning I} {p : Process I (Val I.carrier)} {st : Nat}
    (hit : env.packages[pos]? = some f) (bound : Regulates bs pkg f)
    (use : (pkg.uses.at bs).keys ⊆ keys)
    (body : Only (keys ++ pkg.provides) p) :
    Only keys (runMeaning env ns is vs pos given args st p) := by
  unfold runMeaning
  split
  next h s eq =>
    obtain ⟨_, found, rest⟩ := ok_of_bind eq
    obtain ⟨_, _, rest⟩ := ok_of_bind rest
    obtain ⟨_, _, rest⟩ := ok_of_bind rest
    obtain ⟨_, _, rest⟩ := ok_of_bind rest
    obtain ⟨_, installed, final⟩ := ok_of_bind rest
    cases final
    cases Option.some.inj ((some_of_inScope found).symm.trans hit)
    refine (body.run ?_ _).map _
    intro a
    rcases bound _ _ _ installed a with handled | same
    · exact .inl (fun s => (handled s).mono use)
    · exact .inr same
  next => exact .exit

end

end

end Demonstrandum.Effects
