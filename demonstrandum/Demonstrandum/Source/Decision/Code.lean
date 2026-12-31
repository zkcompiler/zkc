module

public import Demonstrandum.Source.Decision.Reads
public import Demonstrandum.Source.Program.Sites

/-!
# The decision's code, piece by piece

What the scope of the decision's code keeps through the statements that take the parts off a
tuple, and that the decision's code only adds call sites, as the live code of a group does.
-/

namespace Demonstrandum.Source

open Quod.Datum

public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## The parts of a tuple -/

/-- Taking the parts off a tuple keeps the transcript that the decision reads and its entry. -/
theorem unpack_reads (level : Nat) : (types : List Ty) → (part : Nat) → (scope : CodeScope) →
    (CodeScope.unpack level part types scope).2.source = scope.source ∧
      (CodeScope.unpack level part types scope).2.entry = scope.entry
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: rest, part, scope => unpack_reads level rest (part + 1) scope.bind

/-- The values of the code and of the fold after as many parts as types are bound. -/
theorem Tied.unpacked {wired : List (Val I.carrier)} (level : Nat) : (types : List Ty) →
    (part : Nat) → (parts : List (Val I.carrier)) → parts.length = types.length →
    ∀ {scope : CodeScope} {values held : List (Val I.carrier)}, Tied scope values held wired →
      Tied (CodeScope.unpack level part types scope).2 (parts.reverse ++ values)
        (parts.reverse ++ held) wired
  | [], _, [], _, _, _, _, tied => by simpa [CodeScope.unpack] using tied
  | [], _, _ :: _, counted, _, _, _, _ => by simp at counted
  | _ :: _, _, [], counted, _, _, _, _ => by simp at counted
  | type :: rest, part, first :: more, counted, scope, values, held, tied => by
    have later := Tied.unpacked level rest (part + 1) more (by simpa using counted)
      (tied.bind first)
    simpa [unpack_cons_scope, List.reverse_cons, List.append_assoc] using later

/-- **The code that takes the parts off a tuple gives its parts**, and then the rest at the
values with the parts. -/
theorem unpack_eval (environment : Environment I) (naturals indices : List Nat) {level : Nat}
    {source : Val I.carrier} (types : List Ty) (part : Nat) {scope : CodeScope}
    {values held wired : List (Val I.carrier)} (tied : Tied scope values held wired)
    (found : atLevel values level = some source) (rest : List Statement) (result : Nat) :
    evalStatements I environment naturals ((CodeScope.unpack level part types scope).1 ++ rest)
        result indices values =
      orEnd (partsFrom part types.length source) >>= fun parts =>
        evalStatements I environment naturals rest result indices (parts.reverse ++ values) :=
  unpack_means environment naturals indices level source types part scope values held wired
    tied found rest result _ fun _ _ => rfl

/-- All the parts of a tuple are its items. -/
theorem partsFrom_all (items : List (Val I.carrier)) :
    partsFrom 0 items.length (.tuple items) = .ok items := by
  rw [partsFrom_zero]
  cases items with
  | nil => rfl
  | cons first rest => simp [partsOf]

/-! ## The call sites -/

mutual

/-- **A step of the decision's code only adds call sites.** -/
theorem decision_sites (base : Nat) :
    (step : Local) → (scope : CodeScope) → (code : List Statement) → (after : CodeScope) →
    step.decision base scope = .ok (code, after) → scope.sites.toList <+: after.sites.toList
  | .hear _, scope, code, after, built | .draw _, scope, code, after, built
  | .given _, scope, code, after, built | .hearHandle _ _, scope, code, after, built
  | .say _ _, scope, code, after, built | .sayHandle _ _ _, scope, code, after, built
  | .sendTo _ _ _ _, scope, code, after, built | .receiveFrom _ _ _, scope, code, after, built
  | .pass _, scope, code, after, built | .own _, scope, code, after, built
  | .perform _ _ _ _, scope, code, after, built => by
    simp only [Local.decision, pure, Except.pure] at built
    obtain ⟨_, rfl⟩ := Except.ok.inj built
    exact List.prefix_refl _
  | .shared action, scope, code, after, built => by
    simp only [Local.decision] at built
    obtain ⟨_, _, final⟩ := Check.of_bind built
    obtain ⟨_, rfl⟩ := Except.ok.inj final
    exact List.prefix_refl _
  | .check _ _ arguments, scope, code, after, built => by
    simp only [Local.decision] at built
    obtain ⟨_, _, final⟩ := Check.of_bind built
    obtain ⟨_, rfl⟩ := Except.ok.inj final
    exact List.prefix_refl _
  | .invoke _ _ _ _ _ _ _ _ _, scope, code, after, built => by
    rw [(Local.decision_invoke built).2.1, Array.toList_push]
    exact List.prefix_append _ _
  | .branch form subject _ results arms, scope, code, after, built => by
    simp only [Local.decision] at built
    obtain ⟨_, _, built⟩ := Check.of_bind built
    obtain ⟨⟨bodies, sites⟩, armed, final⟩ := Check.of_bind built
    obtain ⟨_, rfl⟩ := Except.ok.inj final
    rw [unpack_sites]
    exact decisionArms_sites base form.binds _ _ arms 0 scope.extra.taken bodies sites armed
  | .loop bound carried over (.mk steps positions), scope, code, after, built => by
    simp only [Local.decision] at built
    obtain ⟨_, _, built⟩ := Check.of_bind built
    obtain ⟨⟨statements, last⟩, stepsBuilt, built⟩ := Check.of_bind built
    obtain ⟨_, _, built⟩ := Check.of_bind built
    obtain ⟨_, _, final⟩ := Check.of_bind built
    obtain ⟨_, rfl⟩ := Except.ok.inj final
    have grown := decisions_sites base steps _ statements last stepsBuilt
    change (CodeScope.unpack _ _ _ _).2.sites.toList <+: _ at grown
    rw [unpack_sites] at grown
    have start : (over.foldl (fun (inner : CodeScope) _ => inner.bind)
        scope.extra.taken.extra).extra.extra.sites = scope.sites :=
      foldl_bind_sites over _
    rw [start] at grown
    change scope.sites.toList <+: (CodeScope.unpack _ _ _ _).2.sites.toList
    rw [unpack_sites]
    exact grown
termination_by structural step => step

/-- Steps of the decision's code only add call sites. -/
theorem decisions_sites (base : Nat) :
    (steps : List Local) → (scope : CodeScope) → (code : List Statement) →
    (after : CodeScope) → Local.decisions base steps scope = .ok (code, after) →
    scope.sites.toList <+: after.sites.toList
  | [], scope, code, after, built => by
    simp only [Local.decisions, pure, Except.pure] at built
    obtain ⟨_, rfl⟩ := Except.ok.inj built
    exact List.prefix_refl _
  | step :: rest, scope, code, after, built => by
    simp only [Local.decisions] at built
    obtain ⟨⟨front, middle⟩, first, built⟩ := Check.of_bind built
    obtain ⟨⟨back, last⟩, others, final⟩ := Check.of_bind built
    obtain ⟨_, rfl⟩ := Except.ok.inj final
    exact (decision_sites base step scope front middle first).trans
      (decisions_sites base rest middle back last others)
termination_by structural steps => steps

/-- The arms of a branch in the decision's code only add call sites. -/
theorem decisionArms_sites (base payload count : Nat) (type : Ty) :
    (arms : List LocalBlock) → (index : Nat) → (scope : CodeScope) → (bodies : List Body) →
    (sites : Array CallSite) →
    LocalBlock.decisionArms base payload count type index arms scope = .ok (bodies, sites) →
    scope.sites.toList <+: sites.toList
  | [], index, scope, bodies, sites, built => by
    simp only [LocalBlock.decisionArms, pure, Except.pure] at built
    obtain ⟨_, rfl⟩ := Except.ok.inj built
    exact List.prefix_refl _
  | .mk steps positions :: rest, index, scope, bodies, sites, built => by
    simp only [LocalBlock.decisionArms] at built
    obtain ⟨⟨statements, last⟩, stepsBuilt, built⟩ := Check.of_bind built
    obtain ⟨_, _, built⟩ := Check.of_bind built
    obtain ⟨⟨others, later⟩, restBuilt, final⟩ := Check.of_bind built
    obtain ⟨_, rfl⟩ := Except.ok.inj final
    have grown := decisions_sites base steps _ statements last stepsBuilt
    have start : ({ (if payload == 0 then scope else scope.bind).extra with
        source := (if payload == 0 then scope else scope.bind).depth, entry := 0 } :
          CodeScope).sites = scope.sites := by
      split <;> rfl
    rw [start] at grown
    exact grown.trans (decisionArms_sites base payload count type rest (index + 1)
      { scope with sites := last.sites } others later restBuilt)
termination_by structural arms => arms

end

end

end Demonstrandum.Source
