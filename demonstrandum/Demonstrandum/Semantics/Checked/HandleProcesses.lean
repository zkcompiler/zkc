module

public import Demonstrandum.Semantics.Checked.Body
public import Demonstrandum.Semantics.Checked.HandleFunctions
public import Demonstrandum.Semantics.Checked.SafeLaws
public import Demonstrandum.Semantics.Checked.Iteration
public import Demonstrandum.Semantics.PackageStep

/-!
# Handle provenance through processes

Track a predicate on labels and positions in all outward requests and
successful returns. Only replies satisfying the same predicate can be
relied on. A package body must establish it when interpreting a request.
-/

namespace Demonstrandum.Provenance

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/- Name propagation for every branch of a free computation. -/
section

variable {P : OracleLabel → Nat → Prop} {v : Vocabulary} {I : Interpretation v} {α β : Type}
variable {env : Environment I} {ns is : List Nat} {vs : List (Val I.carrier)} {args : List Nat}
variable {p : Process I α} {f : α → Process I β} {post : α → Prop} {goal : β → Prop}
variable {op : Operation I}

/-- What the invariant asks at a node, of what it asks after each reply: the arguments of an
operation satisfy it, and what follows does at every reply that does. An exit is free. -/
def Complies.contract (P : OracleLabel → Nat → Prop) :
    PFunctor.OpSpec (signature I).toPFunctor Prop :=
  fun node after => match node with
    | .inl a => Knows P (encodeAll I.carrier _ a.arguments) ∧
        ∀ ans, Known P (encode I.carrier a.reply ans) → after ans
    | .inr _ => True

/-- An invariant on every value leaving the process, stable under every reply
satisfying the same invariant. Exits need no postcondition. -/
def Complies (P : OracleLabel → Nat → Prop) (post : α → Prop) (p : Process I α) : Prop :=
  PFunctor.FreeM.wpFold (Complies.contract P) p post

/-- What the invariant asks at a node holds where it asks less after each reply. -/
theorem Complies.contract_monotone : (Complies.contract (I := I) P).Monotone :=
  fun node _ _ less => match node with
    | .inl _ => fun held => ⟨held.1, fun reply known => less reply (held.2 reply known)⟩
    | .inr _ => id

theorem Complies.done {res : α} (h : post res) : Complies P post (pure res : Process I α) := h

theorem Complies.exit {e : Ending} :
    Complies P post (Demonstrandum.exit e : Process I α) := trivial

theorem Complies.bind (hp : Complies P post p)
    (next : ∀ t, post t → Complies P goal (f t)) :
    Complies P goal (p >>= f) :=
  (PFunctor.FreeM.wpFold_bind _ p f goal).mpr
    (PFunctor.FreeM.wpFold_mono Complies.contract_monotone p next hp)

theorem Complies.map {g : α → β} (hp : Complies P post p)
    (next : ∀ a, post a → goal (g a)) : Complies P goal (g <$> p) :=
  (PFunctor.FreeM.wpFold_map _ g p goal).mpr
    (PFunctor.FreeM.wpFold_mono Complies.contract_monotone p next hp)

theorem Complies.mono {other : α → Prop} (hp : Complies P post p)
    (next : ∀ a, post a → other a) : Complies P other p :=
  PFunctor.FreeM.wpFold_mono Complies.contract_monotone p next hp

theorem Complies.orEnd {a : Except Ending α} (ok : ∀ r, a = .ok r → post r) :
    Complies P post (Demonstrandum.orEnd (I := I) a) := by
  cases a
  · exact .exit
  · exact .done (ok _ rfl)

theorem Complies.request
    (ok : Knows P (encodeAll I.carrier _ op.arguments)) :
    Complies P (fun y => Known P (encode I.carrier op.reply y)) (perform op) :=
  ⟨ok, fun _ h => h⟩

theorem fromArguments {k : OperationKey} {ts : List GroundTy}
    (ok : Knows P vs) (made : Operation.ofValues I k ns ts vs = .ok op) :
    Knows P (encodeAll I.carrier _ op.arguments) := by
  unfold Operation.ofValues at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  rename_i a found
  cases made
  rwa [reencodeAll _ _ _ found]

theorem operation {k : OperationKey} {st : StaticArgs}
    (ok : Knows P vs) : Complies P (Known P) (evalOperation I env ns is vs k st args) := by
  unfold evalOperation
  split
  next a got =>
    obtain ⟨_, _, rest⟩ := Check.of_bind got
    obtain ⟨_, found, made⟩ := Check.of_bind rest
    have good := fromArguments (ok.atPositions (some_of_inScope found)) made
    exact (Complies.request good).map (fun _ h => h)
  next => exact .exit

end

/- Checked syntax is needed only for the family arguments in a function application. -/
section

variable {c : Carriers} {x : Val c} {xs : List (Val c)} {n : Nat}
variable {P : OracleLabel → Nat → Prop} {v : Vocabulary} {I : Interpretation v}
variable {whereAt : Place} {env : Environment I} {ns is : List Nat} {vs : List (Val I.carrier)}
variable {args : List Nat} {ctx : List Ty} {t : Ty}

theorem fromList {f : List (Val c) → Val c}
    (ok : Knows P xs) (keeps : ∀ vs, Knows P vs → Known P (f vs))
    (run : (f <$> inScope (valuesAt xs args)) = .ok x) : Known P x := by
  cases found : valuesAt xs args with
  | none => rw [found] at run; contradiction
  | some ys =>
    rw [found] at run
    cases run
    exact keeps ys (ok.atPositions found)

theorem expression {expr : Expression} {val : Val I.carrier}
    (fits : WellBound whereAt env)
    (checked : whereAt.checkExpression n ctx t expr = .ok ())
    (plain : expr.makesHandle = false)
    (ok : Knows P vs) (run : evalExpression I env ns is vs expr = .ok val) :
    Known P val := by
  cases expr <;> rw [evalExpression] at run
  case function key st ps =>
    obtain ⟨sizes, _, rest⟩ := Check.of_bind run
    obtain ⟨found, inside, called⟩ := Check.of_bind rest
    simp only [Place.checkExpression] at checked
    split at checked <;> try contradiction
    rename_i decl declared
    have here := Vocabulary.functionInScope?_of_holds fits.holds declared
    refine applied here ?_ (ok.atPositions (some_of_inScope inside)) called
    have rules := holds_of_firstRefused _ checked
    have len : st.families.length = decl.statics.families.length := by
      simpa using rules (st.families.length == decl.statics.families.length,
        .scope "static families") (by simp [Place.staticRules])
    refine fits.supplies n ns is decl.statics.families st.families len ?_
    exact holds_of_rule checked (holds := (decl.statics.families.zip st.families).all fun e =>
      whereAt.scopes (n + e.1.arity) e.2 &&
      e.1.bound.admitsWritten whereAt.vocabulary.coinType whereAt.classes e.2)
      (by simp [Place.staticRules])
  case natural expr =>
    cases h : strict ns is expr <;> rw [h] at run <;> cases run
    trivial
  case boolean => cases run; trivial
  case bytes => cases run; trivial
  case tuple => exact fromList (f := Val.tuple) ok (fun _ h => h) run
  case project =>
    split at run <;> try contradiction
    rename_i items got
    have all : Knows P items := ok.part got
    exact all.part (some_of_inScope run)
  case inject pos i =>
    cases h : vs[i]? <;> rw [h] at run <;> cases run
    have keep := ok.part h
    exact keep
  case sequence =>
    exact fromList (f := fun xs => .sequence xs.toArray) ok (fun _ h => h) run
  case handleName =>
    split at run <;> cases run
    trivial
  case namedHandle => cases plain

end

/- Carry names through selected items, state, search results and branch payloads. -/
section

variable {c : Carriers} {x : Val c} {xs : List (Val c)} {i n : Nat}
variable {P : OracleLabel → Nat → Prop} {ys : List (Val c)} {v : Vocabulary}
variable {I : Interpretation v} {ns is : List Nat} {vs : List (Val I.carrier)} {bound : Size}
variable {initial : Nat} {over : List Nat}
variable {run : Nat → Nat → Val I.carrier → List (Val I.carrier) → Process I (Val I.carrier)}

def names (I : Interpretation v) (P : OracleLabel → Nat → Prop) : ProcessRule I where
  holds := Complies P
  pure := Complies.done
  bind := Complies.bind

theorem branch {form : BranchForm} {n : Nat}
    {arms : Nat → List (Val I.carrier) → Process I (Val I.carrier)}
    (ok : Knows P vs)
    (each : ∀ i a, Knows P a → Complies P (Known P) (arms i a)) :
    Complies P (Known P) (branchMeaning form vs[i]? n vs arms) := by
  unfold branchMeaning
  split
  · exact each _ _ ok
  · exact each _ _ ok
  · exact each _ _ ok
  · rename_i _ x _ found
    have h := ok.part found
    exact each _ _ ⟨h, ok⟩
  · exact .exit

theorem start {s : Val c}
    (ok : Knows P xs)
    (made : (do
      let x ← inScope xs[initial]?
      let num ← sized ns is bound
      let read ← inScope (valuesAt xs over)
      pure (x, num, read) : Except Ending _) = .ok (s, n, ys)) :
    Known P s ∧ Knows P ys := by
  obtain ⟨_, found, rest⟩ := Check.of_bind made
  obtain ⟨_, _, rest⟩ := Check.of_bind rest
  obtain ⟨_, whereRead, rest⟩ := Check.of_bind rest
  cases rest
  exact ⟨ok.part (some_of_inScope found), ok.atPositions (some_of_inScope whereRead)⟩

theorem loop (ok : Knows P vs)
    (each : ∀ i a c l, Known P c → Knows P l → Complies P (Known P) (run i a c l)) :
    Complies P (Known P) (loopMeaning ns is vs bound initial over run) := by
  dsimp only [loopMeaning, loopRounds]
  split
  next first count read made =>
    obtain ⟨initial, others⟩ := start ok made
    refine (names I P).map ((names I P).rounds_hold count _ (fun _ => Known P)
      (fun _ => Known P) ?_ first initial) ?_
    · intro j s hs
      split
      next items found =>
        refine (each _ _ _ _ hs (others.items found)).bind ?_
        intro value h
        split
        · exact .done ⟨h.1, h.2.1⟩
        · exact .exit
      next => exact trivial
    · exact fun x h => ⟨h.1, (knownOfFn.mpr h.2), trivial⟩
  next => exact .exit

theorem seek (ok : Knows P vs)
    (each : ∀ i a c l, Known P c → Knows P l → Complies P (Known P) (run i a c l)) :
    Complies P (Known P) (searchMeaning ns is vs bound initial over run) := by
  dsimp only [searchMeaning, searchRounds]
  split
  next first count read made =>
    obtain ⟨initial, others⟩ := start ok made
    refine (names I P).map ((names I P).search_hold count _ (fun _ => Known P)
      (Known P) ?_ first initial) ?_
    · intro j s _ hs
      split
      next items found =>
        refine (each _ _ _ _ hs (others.items found)).bind ?_
        intro value h
        split
        · exact .done h
        · exact .done h
        · exact .exit
      next => exact trivial
    · intro x h
      cases x <;> exact h
  next => exact .exit

end

/- Ordinary calls, packages, state and outward operations all share one policy. -/
section

variable {c : Carriers} {xs : List (Val c)} {P : OracleLabel → Nat → Prop} {v : Vocabulary}
variable {I : Interpretation v} {α β : Type} {whereAt : Place} {env : Environment I}
variable {ns is : List Nat} {vs : List (Val I.carrier)} {args : List Nat} {p : Process I α}
variable {f : α → Process I β} {post : α → Prop} {pos st : Nat} {given : List Size}

def Answers (P : OracleLabel → Nat → Prop) (h : PackageHandler I) :=
  ∀ a : Operation I, Knows P (encodeAll I.carrier _ a.arguments) →
    ∀ s : PackageState I, Known P s.1 → Complies P (fun result =>
      Known P (encode I.carrier a.reply result.1) ∧ Known P result.2.1) ((h a).run s)

def Keeps (P : OracleLabel → Nat → Prop) (f : Meaning I) :=
  ∀ ns vs, Knows P vs → Complies P (Known P) (f ns vs)

def Serves (P : OracleLabel → Nat → Prop) (f : PackageMeaning I) :=
  ∀ ns vs h, Knows P vs → f ns vs = .ok h → Answers P h

structure Prepared (P : OracleLabel → Nat → Prop) (place : Place) (env : Environment I)
    : Prop extends WellBound place env where
  slots : ∀ f ∈ env.slots, Keeps P f
  packages : ∀ f ∈ env.packages, Serves P f

theorem invoke (prep : Prepared P whereAt env) (ok : Knows P vs) :
    Complies P (Known P) (callMeaning env ns is vs pos given args) := by
  unfold callMeaning
  split
  next a b c eq =>
    obtain ⟨_, found, rest⟩ := Check.of_bind eq
    obtain ⟨_, _, rest⟩ := Check.of_bind rest
    obtain ⟨_, inputs, final⟩ := Check.of_bind rest
    cases final
    exact prep.slots a (List.mem_of_getElem? (some_of_inScope found)) _ _
      (ok.atPositions (some_of_inScope inputs))
  next => exact .exit

/-- What a package's handler owes the code under it, for a predicate of permitted names,
under an invariant of its state and its table: asked an operation with arguments that hold
permitted names only, from a state that holds permitted names only and where the invariant holds,
its answer performs requests that hold permitted names only, and gives a reply and a state that hold
permitted names only, the state again one where the invariant holds. A package whose bodies
make handles owes that every name that they make is permitted wherever the invariant holds;
a unit proves it of its package. A handler that answers within the predicate (`Answers`)
owes it under no invariant (`Answers.owes`). -/
def Owes (P : OracleLabel → Nat → Prop) (invariant : PackageState I → Prop)
    (h : PackageHandler I) : Prop :=
  ∀ a : Operation I, Knows P (encodeAll I.carrier _ a.arguments) →
    ∀ s, Known P s.1 → invariant s → Complies P (fun result =>
      Known P (encode I.carrier a.reply result.1) ∧ Known P result.2.1 ∧ invariant result.2)
      ((h a).run s)

theorem Answers.owes {h : PackageHandler I} (ready : Answers P h) :
    Owes P (fun _ => True) h :=
  fun a arguments s state _ => (ready a arguments s state).mono fun _ kept =>
    ⟨kept.1, kept.2, trivial⟩

/-- **An installed package that holds nothing owes the predicate where its step does**, under an
invariant of its state: its table takes no part. -/
theorem owes_of_step {environment : Environment I} {package : Package} {naturals : List Nat}
    {values : List (Val I.carrier)} {h : PackageHandler I} {invariant : Val I.carrier → Prop}
    (installed : evalPackage I environment package naturals values = .ok h)
    (none : package.holds = [])
    (step : ∀ a : Operation I, Knows P (encodeAll I.carrier _ a.arguments) →
      ∀ s, Known P s → invariant s → Complies P (fun result =>
        Known P (encode I.carrier a.reply result.1) ∧ Known P result.2 ∧ invariant result.2)
        (packageStep I environment package naturals values a s)) :
    Owes P (fun state => invariant state.1) h := by
  intro a arguments s state holds
  rw [evalPackage_none installed none]
  exact (step a arguments s.1 state holds).map fun _ kept => kept

/-- **Code under a package that owes the predicate complies**: run under the package from a
state that holds permitted names only and where the invariant holds, a process that complies
gives its value, and a last state that holds permitted names only and where the invariant
holds; every request that reaches past the package holds permitted names only. -/
theorem Complies.runOwed {h : PackageHandler I} {invariant : PackageState I → Prop}
    (owes : Owes P invariant h) (used : Complies P post p) (s : PackageState I)
    (state : Known P s.1) (holds : invariant s) :
    Complies P (fun result => post result.1 ∧ Known P result.2.1 ∧ invariant result.2)
      ((simulateQ (underPackage I h) p).run s) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure => exact Complies.done ⟨used, state, holds⟩
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases q with
    | inl a =>
      exact (owes a used.1 s state holds).bind
        (fun r hr => ih _ (used.2 r.1 hr.1) r.2 hr.2.1 hr.2.2)
    | inr e =>
      change Complies P _ ((liftM (liftM ((signature I).query (.inr e)) :
        Process I (control.Range e)) : StateT (PackageState I) (Process I) _).run s >>= _)
      rw [StateT.run_monadLift, bind_assoc]
      exact trivial

/-- **A body under a package that owes complies**: where the package at the position, installed
at values that hold permitted names only, owes the predicate under an invariant, and the
invariant holds of the value that the run starts the package's state from with an empty table, a
body that
complies gives, under the package, the pair of its value and the last state, which hold
permitted names only. The invariant at the start is the caller's: it is no part of the check
of code. -/
theorem runningOwed {p : Process I (Val I.carrier)} {invariant : PackageState I → Prop}
    (owes : ∀ install sizes found h, env.packages[pos]? = some install → Knows P found →
      install sizes found = .ok h → Owes P invariant h)
    (initial : ∀ s, vs[st]? = some s → invariant (s, []))
    (ok : Knows P vs) (body : Complies P (Known P) p) :
    Complies P (Known P) (runMeaning env ns is vs pos given args st p) := by
  unfold runMeaning
  split
  next h s eq =>
    obtain ⟨_, found, rest⟩ := Check.of_bind eq
    obtain ⟨_, _, rest⟩ := Check.of_bind rest
    obtain ⟨_, params, rest⟩ := Check.of_bind rest
    obtain ⟨_, start, rest⟩ := Check.of_bind rest
    obtain ⟨_, installed, final⟩ := Check.of_bind rest
    cases final
    have ready := owes _ _ _ _ (some_of_inScope found) (ok.atPositions (some_of_inScope params))
      installed
    exact (body.runOwed ready _ (ok.part (some_of_inScope start))
      (initial _ (some_of_inScope start))).map fun r hr => ⟨hr.1, hr.2.1, trivial⟩
  next => exact .exit

theorem running {p : Process I (Val I.carrier)}
    (prep : Prepared P whereAt env) (ok : Knows P vs) (body : Complies P (Known P) p) :
    Complies P (Known P) (runMeaning env ns is vs pos given args st p) :=
  runningOwed (invariant := fun _ => True)
    (fun _ _ _ _ here params installed =>
      (prep.packages _ (List.mem_of_getElem? here) _ _ _ params installed).owes)
    (fun _ _ => trivial) ok body

end

end

end Demonstrandum.Provenance
