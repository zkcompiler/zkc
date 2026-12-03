module

public import Zkc.Core.Meaning.ConformanceRole
public import Zkc.Core.World.Retry
public import Zkc.Core.Scheme.FunctionStops
public import Zkc.Core.Scheme.Scopes
import Zkc.Core.Program.OccurrenceLemmas

@[expose] public section

/-!
The attempt begins once and every abort is inside its body, from decisions on the shape: a
corollary of conformance (`Meaning/ConformanceRole.lean`).

Three decisions on the entry's shape (`Scheme/Scopes.lean`): the attempt at the target is
reached at most once on a path (`Shape.atMostOnce`); every guard with the reason `abort` is
inside it (`Shape.abortsOutsideTarget … = []`); the role alone owns it, read through
applications as the role's process reads them (`Shape.ownsAt`). With the check that no
function has a guard of that reason (`Defs.fnsNoAbort`), the meaning of the role meets
`Program.AbortsInside` (`roleMeaning_abortsInside`). The resolution of a scheme makes the last
two decisions and the functions' check; the first is not made there, since a scheme whose
retried attempt is in a loop has lines.

The proof is two inductions over the shape. A part of the shape without the target and
without an abort is transparent: a condition that a stop of the functions meets and that an
effect other than a mark at the target keeps holds of a process conforming to it, when it
holds of what follows (`Shape.Conforms.transparent`). The three conditions of the retry
(`Program.BeginsOnce`, `Program.EndsOnce`, `Program.NoBegin`) are such conditions; the
second induction (`Shape.Conforms.beginsOnce`) splits at the node that holds the target.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V}

/-! ## Conditions kept by every effect but a mark at the site -/

/-- An effect that is neither the beginning nor the end of an attempt at `site`. -/
def ROp.OtherThanMarkAt (site : Site) : ROp M → Prop
  | .begin at_ => at_.site ≠ site
  | .settle at_ => at_.site ≠ site
  | _ => True

/-- A condition on processes that a stop meeting `out` meets, and that an effect other than a
mark at `site` keeps. -/
structure ClosedAt (site : Site) (out : Stop → Prop) {A : Type} (P : Program M A → Prop) :
    Prop where
  halt : ∀ why, out why → P (.halt why)
  call : ∀ (op : ROp M) k, ROp.OtherThanMarkAt site op → (∀ x, P (k x)) → P (.call op k)

/-- An effect that is no mark at the site keeps the phase of the site's attempt. -/
theorem Program.Phase.step_notMark (site : Site) (phase : Program.Phase) {op : ROp M}
    (notMark : ROp.OtherThanMarkAt site op) : Program.Phase.step M site phase op = some phase := by
  cases op with
  | «begin» at_ =>
      have apart : at_.site ≠ site := notMark
      cases phase <;> first | rfl | simp [Program.Phase.step, apart]
  | settle at_ =>
      have apart : at_.site ≠ site := notMark
      cases phase <;> first | rfl | simp [Program.Phase.step, apart]
  | _ => cases phase <;> rfl

/-- **The automaton of an attempt, from any phase, is such a condition**: the three conditions
of the retry (`Program.BeginsOnce`, `Program.EndsOnce`, `Program.NoBegin`) are its phases. -/
theorem phased_closed (site : Site) (out : Stop → Prop) (phase : Program.Phase) {A : Type} :
    ClosedAt (M := M) (A := A) site (Program.Phase.stops out phase)
      (Program.Phased M site out phase) where
  halt _ h := h
  call _ _ notMark rest :=
    (Program.Phased.call_iff (Program.Phase.step_notMark site phase notMark)).mpr rest

/-- What begins no attempt at the site begins it at most once. -/
theorem Program.NoBegin.beginsOnce (site : Site) (out : Stop → Prop) {A : Type}
    (p : Program M A) (h : Program.NoBegin M site out p) : Program.BeginsOnce M site out p := by
  induction p with
  | done => trivial
  | halt => exact h
  | call op k ih =>
      obtain ⟨here, later⟩ := Program.noBegin_call.mp h
      cases op with
      | «begin» at_ =>
          refine Program.beginsOnce_begin.mpr ?_
          rw [ite_eq_right (here at_ rfl)]
          exact fun n => ih n (later n)
      | _ =>
          exact (Program.beginsOnce_call (by intro _ eq; cases eq)).mpr fun x => ih x (later x)

theorem applications_application (path : List Frame) (key : Key) :
    Frame.applications (path ++ [.application key]) = Frame.applications path ++ [key] := by
  rw [Frame.applications_append]; rfl

theorem applications_iteration (path : List Frame) (key : Key) (i : Nat) :
    Frame.applications (path ++ [.iteration key i]) = Frame.applications path := by
  rw [Frame.applications_append]; simp [Frame.applications]

/-! ## A part of the shape without the target and without an abort -/

theorem Shape.Iterations.closed {A : Type} {P : Program M A → Prop}
    {body : List Frame → (Program M A → Prop) → Program M A → Prop} (key : Key) (path : List Frame)
    (hbody : ∀ i (K : Program M A → Prop) p, (∀ q, K q → P q) →
      body (path ++ [.iteration key i]) K p → P p) :
    ∀ (n i : Nat) (K : Program M A → Prop) p, (∀ q, K q → P q) →
      Shape.Iterations M body key path n i K p → P p
  | 0, _, _, _, hK, h => hK _ h
  | n + 1, i, K, p, hK, h =>
      hbody i _ p (fun q hq => Shape.Iterations.closed key path hbody n (i + 1) K q hK hq) h

section
variable {fnStop : Stop → Prop} {A : Type} (site : Site) (out : Stop → Prop) (inside : Bool)
  {P : Program M A → Prop} (closed : ClosedAt site out P) (hfn : ∀ why, fnStop why → out why)
  (hdecl : ∀ why at_, why ≠ .abort → out (.declared why at_))
  (habort : inside = true → ∀ at_, out (.declared .abort at_))

include closed hfn hdecl habort

set_option linter.unusedSectionVars false in
theorem Program.Stopped.meets {p : Program M A} (h : Program.Stopped M fnStop p) : P p := by
  obtain ⟨why, rfl, ok⟩ := h
  exact closed.halt why (hfn why ok)

set_option linter.unusedSectionVars false in
mutual
  /-- **A part of the shape without the target and without an abort is transparent** to a
  condition closed at the target. -/
  theorem Shape.Conforms.transparent :
      ∀ (s : Shape V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A),
        site ∉ s.attemptSites (Frame.applications path) →
        s.abortsOutsideTarget site (Frame.applications path) inside = [] →
        (∀ q, K q → P q) → Shape.Conforms M fnStop s j ren path K p → P p
    | .nil, _, _, _, K, p, _, _, hK, h => by
        rw [Shape.Conforms] at h
        exact h.elim (Program.Stopped.meets site out inside closed hfn hdecl habort) (hK p)
    | .event key (.flow kind giver getters) τ rest, j, ren, path, K, p, hs, ha, hK, h => by
        have ih := Shape.Conforms.transparent rest j ren path K
        rw [Shape.Conforms] at h
        split at h
        · rcases h with h | ⟨x, k, rfl, hk⟩
          · exact Program.Stopped.meets site out inside closed hfn hdecl habort h
          · exact closed.call _ _ trivial fun u => ih _ hs ha hK (hk u)
        · split at h
          · rcases h with h | ⟨k, rfl, hk⟩
            · exact Program.Stopped.meets site out inside closed hfn hdecl habort h
            · exact closed.call _ _ trivial fun u => ih _ hs ha hK (hk u)
          · exact ih p hs ha hK h
    | .event key (.given kind owner hearers) τ rest, j, ren, path, K, p, hs, ha, hK, h => by
        have ih := Shape.Conforms.transparent rest j ren path K
        rw [Shape.Conforms] at h
        split at h
        · rcases h with h | ⟨ins, payload, k, rfl, hk⟩
          · exact Program.Stopped.meets site out inside closed hfn hdecl habort h
          · exact closed.call _ _ trivial fun u => ih _ hs ha hK (hk u)
        · split at h
          · rcases h with h | ⟨k, rfl, hk⟩
            · exact Program.Stopped.meets site out inside closed hfn hdecl habort h
            · exact closed.call _ _ trivial fun u => ih _ hs ha hK (hk u)
          · exact ih p hs ha hK h
    | .choice key ps arms rest, j, ren, path, K, p, hs, ha, hK, h => by
        simp only [Shape.attemptSites, List.mem_append, not_or] at hs
        simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        have hRest := fun q hq => Shape.Conforms.transparent rest j ren path K q hs.2 ha.2 hK hq
        rw [Shape.Conforms] at h
        split at h
        · exact Shapes.Conforms.transparent arms j ren path _ p hs.1 ha.1 hRest h
        · exact hRest p h
    | .loop key ps body rest, j, ren, path, K, p, hs, ha, hK, h => by
        simp only [Shape.attemptSites, List.mem_append, not_or] at hs
        simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        have hRest := fun q hq => Shape.Conforms.transparent rest j ren path K q hs.2 ha.2 hK hq
        rw [Shape.Conforms] at h
        split at h
        · obtain ⟨n, hn⟩ := h
          refine Shape.Iterations.closed key path (fun i K' q hK' hq => ?_) n 0 _ p hRest hn
          refine Shape.Conforms.transparent body j ren _ K' q ?_ ?_ hK' hq
          · rw [applications_iteration]; exact hs.1
          · rw [applications_iteration]; exact ha.1
        · exact hRest p h
    | .apply key callee roles inner rest, j, ren, path, K, p, hs, ha, hK, h => by
        simp only [Shape.attemptSites, List.mem_append, not_or] at hs
        simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        have hRest := fun q hq => Shape.Conforms.transparent rest j ren path K q hs.2 ha.2 hK hq
        rw [Shape.Conforms] at h
        refine Shape.Conforms.transparent inner _ _ _ _ p ?_ ?_ hRest h
        · rw [applications_application]; exact hs.1
        · rw [applications_application]; exact ha.1
    | .block key number body rest, j, ren, path, K, p, hs, ha, hK, h => by
        simp only [Shape.attemptSites, List.mem_append, not_or] at hs
        simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        have hRest := fun q hq => Shape.Conforms.transparent rest j ren path K q hs.2 ha.2 hK hq
        rw [Shape.Conforms] at h
        refine Shape.Conforms.transparent body _ _ _ _ p ?_ ?_ hRest h
        · rw [applications_iteration]; exact hs.1
        · rw [applications_iteration]; exact ha.1
    | .guard key who why rest, j, ren, path, K, p, hs, ha, hK, h => by
        simp only [Shape.attemptSites] at hs
        simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        have hRest := fun q hq => Shape.Conforms.transparent rest j ren path K q hs ha.2 hK hq
        rw [Shape.Conforms] at h
        split at h
        · rcases h with rfl | h
          · refine closed.halt _ ?_
            by_cases hw : why = .abort
            · subst hw
              cases hin : inside
              · simp [hin] at ha
              · exact habort hin _
            · exact hdecl why _ hw
          · exact hRest p h
        · exact hRest p h
    | .attempt key w body rest, j, ren, path, K, p, hs, ha, hK, h => by
        simp only [Shape.attemptSites, List.mem_cons, List.mem_append, not_or] at hs
        obtain ⟨hne, hsb, hsr⟩ := hs
        have hOther : decide ((⟨Frame.applications path, key⟩ : Site) = site) = false :=
          decide_eq_false fun e => hne e.symm
        simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff, hOther, Bool.or_false] at ha
        have hRest := fun q hq => Shape.Conforms.transparent rest j ren path K q hsr ha.2 hK hq
        rw [Shape.Conforms] at h
        split at h
        · rcases h with h | ⟨k, rfl, hk⟩
          · exact Program.Stopped.meets site out inside closed hfn hdecl habort h
          · refine closed.call _ _ (fun e => hne e.symm) fun n => ?_
            refine Shape.Conforms.transparent body j ren path _ (k n) hsb ha.1 (fun q hq => ?_) (hk n)
            obtain ⟨k', rfl, hk'⟩ := hq
            exact closed.call _ _ (fun e => hne e.symm) fun u => hRest _ (hk' u)
        · exact Shape.Conforms.transparent body j ren path _ p hsb ha.1 hRest h
  theorem Shapes.Conforms.transparent :
      ∀ (ss : Shapes V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A),
        site ∉ ss.attemptSites (Frame.applications path) →
        ss.abortsOutsideTarget site (Frame.applications path) inside = [] →
        (∀ q, K q → P q) → Shapes.Conforms M fnStop ss j ren path K p → P p
    | .nil, _, _, _, _, p, _, _, _, h => by
        rw [Shapes.Conforms] at h
        exact Program.Stopped.meets site out inside closed hfn hdecl habort h
    | .cons arm rest, j, ren, path, K, p, hs, ha, hK, h => by
        simp only [Shapes.attemptSites, List.mem_append, not_or] at hs
        simp only [Shapes.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        rw [Shapes.Conforms] at h
        exact h.elim (Shape.Conforms.transparent arm j ren path K p hs.1 ha.1 hK)
          (Shapes.Conforms.transparent rest j ren path K p hs.2 ha.2 hK)
end

end

/-! ## The attempt begins once and every abort is inside its body -/

/-- The condition on a stop outside the body: it is not an abort. -/
abbrev NotAbort (why : Stop) : Prop := why.isAbort = false

theorem notAbort_declared (why : Reason) (at_ : Occurrence) (h : why ≠ .abort) :
    NotAbort (.declared why at_) := by
  cases why <;> first | rfl | exact absurd rfl h

section
variable {A : Type} (site : Site)

theorem Shape.Conforms.toNoBegin {s : Shape V} {j : Role} {ren : Role → Role} {path : List Frame}
    {K : Program M A → Prop} {p : Program M A}
    (hs : site ∉ s.attemptSites (Frame.applications path))
    (ha : s.abortsOutsideTarget site (Frame.applications path) false = [])
    (hK : ∀ q, K q → Program.NoBegin M site NotAbort q)
    (h : Shape.Conforms M NotAbort s j ren path K p) : Program.NoBegin M site NotAbort p :=
  Shape.Conforms.transparent site NotAbort false (phased_closed site NotAbort .after) (fun _ h => h)
    notAbort_declared (fun e => nomatch e) s j ren path K p hs ha hK h

theorem Shape.Conforms.toBegins {s : Shape V} {j : Role} {ren : Role → Role} {path : List Frame}
    {K : Program M A → Prop} {p : Program M A}
    (hs : site ∉ s.attemptSites (Frame.applications path))
    (ha : s.abortsOutsideTarget site (Frame.applications path) false = [])
    (hK : ∀ q, K q → Program.BeginsOnce M site NotAbort q)
    (h : Shape.Conforms M NotAbort s j ren path K p) : Program.BeginsOnce M site NotAbort p :=
  Shape.Conforms.transparent site NotAbort false (phased_closed site NotAbort .before) (fun _ h => h)
    notAbort_declared (fun e => nomatch e) s j ren path K p hs ha hK h

theorem Shapes.Conforms.toBegins {ss : Shapes V} {j : Role} {ren : Role → Role} {path : List Frame}
    {K : Program M A → Prop} {p : Program M A}
    (hs : site ∉ ss.attemptSites (Frame.applications path))
    (ha : ss.abortsOutsideTarget site (Frame.applications path) false = [])
    (hK : ∀ q, K q → Program.BeginsOnce M site NotAbort q)
    (h : Shapes.Conforms M NotAbort ss j ren path K p) : Program.BeginsOnce M site NotAbort p :=
  Shapes.Conforms.transparent site NotAbort false (phased_closed site NotAbort .before) (fun _ h => h)
    notAbort_declared (fun e => nomatch e) ss j ren path K p hs ha hK h

theorem Program.Stopped.beginsOnce {p : Program M A} (h : Program.Stopped M NotAbort p) :
    Program.BeginsOnce M site NotAbort p := by
  obtain ⟨why, rfl, ok⟩ := h
  exact ok

mutual
  /-- **The attempt at the site begins once and every stop outside its body is no abort**, for a
  process that conforms to a shape that passes the three decisions. -/
  theorem Shape.Conforms.beginsOnce :
      ∀ (s : Shape V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A),
        s.atMostOnce site (Frame.applications path) = true →
        s.abortsOutsideTarget site (Frame.applications path) false = [] →
        s.ownsAt j site (Frame.applications path) = true →
        (∀ q, K q → Program.NoBegin M site NotAbort q) →
        Shape.Conforms M NotAbort s j ren path K p → Program.BeginsOnce M site NotAbort p
    | .nil, _, _, _, K, p, _, _, _, hK, h => by
        rw [Shape.Conforms] at h
        exact h.elim (Program.Stopped.beginsOnce site) fun hk => Program.NoBegin.beginsOnce site _ p (hK p hk)
    | .event key (.flow kind giver getters) τ rest, j, ren, path, K, p, ho, ha, hw, hK, h => by
        have ih := Shape.Conforms.beginsOnce rest j ren path K
        rw [Shape.Conforms] at h
        split at h
        · rcases h with h | ⟨x, k, rfl, hk⟩
          · exact Program.Stopped.beginsOnce site h
          · exact (phased_closed site NotAbort .before).call _ _ trivial fun u => ih _ ho ha hw hK (hk u)
        · split at h
          · rcases h with h | ⟨k, rfl, hk⟩
            · exact Program.Stopped.beginsOnce site h
            · exact (phased_closed site NotAbort .before).call _ _ trivial fun u =>
                ih _ ho ha hw hK (hk u)
          · exact ih p ho ha hw hK h
    | .event key (.given kind owner hearers) τ rest, j, ren, path, K, p, ho, ha, hw, hK, h => by
        have ih := Shape.Conforms.beginsOnce rest j ren path K
        rw [Shape.Conforms] at h
        split at h
        · rcases h with h | ⟨ins, payload, k, rfl, hk⟩
          · exact Program.Stopped.beginsOnce site h
          · exact (phased_closed site NotAbort .before).call _ _ trivial fun u => ih _ ho ha hw hK (hk u)
        · split at h
          · rcases h with h | ⟨k, rfl, hk⟩
            · exact Program.Stopped.beginsOnce site h
            · exact (phased_closed site NotAbort .before).call _ _ trivial fun u =>
                ih _ ho ha hw hK (hk u)
          · exact ih p ho ha hw hK h
    | .choice key ps arms rest, j, ren, path, K, p, ho, ha, hw, hK, h => by
        simp only [Shape.atMostOnce, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, decide_eq_false_iff_not] at ho
        simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        simp only [Shape.ownsAt, Bool.and_eq_true] at hw
        have hRest := fun q hq => Shape.Conforms.beginsOnce rest j ren path K q ho.1.2 ha.2 hw.2 hK hq
        rw [Shape.Conforms] at h
        split at h
        · by_cases hin : site ∈ Shapes.attemptSites (Frame.applications path) arms
          · have hnr := ho.2.resolve_left (fun e => e hin)
            exact Shapes.Conforms.beginsOnce arms j ren path _ p ho.1.1 ha.1 hw.1
              (fun q hq => Shape.Conforms.toNoBegin site hnr ha.2 hK hq) h
          · exact Shapes.Conforms.toBegins site hin ha.1 hRest h
        · exact hRest p h
    | .loop key ps body rest, j, ren, path, K, p, ho, ha, hw, hK, h => by
        simp only [Shape.atMostOnce, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not] at ho
        simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        simp only [Shape.ownsAt, Bool.and_eq_true] at hw
        have hRest := fun q hq => Shape.Conforms.beginsOnce rest j ren path K q ho.2 ha.2 hw.2 hK hq
        rw [Shape.Conforms] at h
        split at h
        · obtain ⟨n, hn⟩ := h
          refine Shape.Iterations.closed key path (fun i K' q hK' hq => ?_) n 0 _ p hRest hn
          refine Shape.Conforms.toBegins site ?_ ?_ hK' hq
          · rw [applications_iteration]; exact ho.1
          · rw [applications_iteration]; exact ha.1
        · exact hRest p h
    | .apply key callee roles inner rest, j, ren, path, K, p, ho, ha, hw, hK, h => by
        simp only [Shape.atMostOnce, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, decide_eq_false_iff_not] at ho
        simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        simp only [Shape.ownsAt, Bool.and_eq_true] at hw
        have hRest := fun q hq => Shape.Conforms.beginsOnce rest j ren path K q ho.1.2 ha.2 hw.2 hK hq
        rw [Shape.Conforms] at h
        have e := applications_application path key
        by_cases hin : site ∈ Shape.attemptSites (Frame.applications path ++ [key]) inner
        · have hnr := ho.2.resolve_left (fun e => e hin)
          refine Shape.Conforms.beginsOnce inner _ _ _ _ p (by rw [e]; exact ho.1.1)
            (by rw [e]; exact ha.1) (by rw [e]; exact hw.1)
            (fun q hq => Shape.Conforms.toNoBegin site hnr ha.2 hK hq) h
        · exact Shape.Conforms.toBegins site (by rw [e]; exact hin) (by rw [e]; exact ha.1) hRest h
    | .block key number body rest, j, ren, path, K, p, ho, ha, hw, hK, h => by
        simp only [Shape.atMostOnce, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, decide_eq_false_iff_not] at ho
        simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        simp only [Shape.ownsAt, Bool.and_eq_true] at hw
        have hRest := fun q hq => Shape.Conforms.beginsOnce rest j ren path K q ho.1.2 ha.2 hw.2 hK hq
        rw [Shape.Conforms] at h
        have e := applications_iteration path key number
        by_cases hin : site ∈ Shape.attemptSites (Frame.applications path) body
        · have hnr := ho.2.resolve_left (fun e => e hin)
          refine Shape.Conforms.beginsOnce body _ _ _ _ p (by rw [e]; exact ho.1.1)
            (by rw [e]; exact ha.1) (by rw [e]; exact hw.1)
            (fun q hq => Shape.Conforms.toNoBegin site hnr ha.2 hK hq) h
        · exact Shape.Conforms.toBegins site (by rw [e]; exact hin) (by rw [e]; exact ha.1) hRest h
    | .guard key who why rest, j, ren, path, K, p, ho, ha, hw, hK, h => by
        simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        have hRest := fun q hq => Shape.Conforms.beginsOnce rest j ren path K q ho ha.2 hw hK hq
        rw [Shape.Conforms] at h
        split at h
        · rcases h with rfl | h
          · refine notAbort_declared why _ fun e => ?_
            subst e
            simp at ha
          · exact hRest p h
        · exact hRest p h
    | .attempt key w body rest, j, ren, path, K, p, ho, ha, hw, hK, h => by
        rw [Shape.Conforms] at h
        by_cases heq : (⟨Frame.applications path, key⟩ : Site) = site
        · simp only [Shape.atMostOnce, heq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
            Bool.not_true, decide_eq_false_iff_not] at ho
          simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff, heq, decide_true,
            Bool.or_true] at ha
          simp only [Shape.ownsAt, heq, decide_true, Bool.not_true, Bool.false_or,
            Bool.and_eq_true, decide_eq_true_eq] at hw
          have owns : j ∈ w := hw.1.1 ▸ List.mem_singleton_self j
          rw [ite_eq_left owns] at h
          rcases h with h | ⟨k, rfl, hk⟩
          · exact Program.Stopped.beginsOnce site h
          · have heq' : (⟨path, key⟩ : Occurrence).site = site := heq
            refine Program.beginsOnce_begin.mpr ?_
            rw [ite_eq_left heq']
            intro n
            refine Shape.Conforms.transparent site (fun _ => True) true (phased_closed site NotAbort .inside)
              (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) body j ren path _ (k n)
              ho.1 ha.1 (fun q hq => ?_) (hk n)
            obtain ⟨k', rfl, hk'⟩ := hq
            refine Program.endsOnce_settle.mpr ?_
            rw [ite_eq_left heq']
            exact Shape.Conforms.toNoBegin site ho.2 ha.2 hK (hk' ())
        · have heq' : (⟨path, key⟩ : Occurrence).site ≠ site := heq
          simp only [Shape.atMostOnce, heq, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
            Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at ho
          simp only [Shape.abortsOutsideTarget, List.append_eq_nil_iff, heq, decide_false,
            Bool.or_false] at ha
          simp only [Shape.ownsAt, heq, decide_false, Bool.not_false, Bool.true_or,
            Bool.true_and, Bool.and_eq_true] at hw
          have hRest := fun q hq => Shape.Conforms.beginsOnce rest j ren path K q ho.1.2 ha.2 hw.2 hK hq
          by_cases hin : site ∈ Shape.attemptSites (Frame.applications path) body
          · have hnr := ho.2.resolve_left (fun e => e hin)
            split at h
            · rcases h with h | ⟨k, rfl, hk⟩
              · exact Program.Stopped.beginsOnce site h
              · refine Program.beginsOnce_begin.mpr ?_
                rw [ite_eq_right heq']
                intro n
                refine Shape.Conforms.beginsOnce body j ren path _ (k n) ho.1.1 ha.1 hw.1
                  (fun q hq => ?_) (hk n)
                obtain ⟨k', rfl, hk'⟩ := hq
                exact (phased_closed site NotAbort .after).call _ _ heq' fun u =>
                  Shape.Conforms.toNoBegin site hnr ha.2 hK (hk' u)
            · exact Shape.Conforms.beginsOnce body j ren path _ p ho.1.1 ha.1 hw.1
                (fun q hq => Shape.Conforms.toNoBegin site hnr ha.2 hK hq) h
          · split at h
            · rcases h with h | ⟨k, rfl, hk⟩
              · exact Program.Stopped.beginsOnce site h
              · refine Program.beginsOnce_begin.mpr ?_
                rw [ite_eq_right heq']
                intro n
                refine Shape.Conforms.toBegins site hin ha.1 (fun q hq => ?_) (hk n)
                obtain ⟨k', rfl, hk'⟩ := hq
                exact (phased_closed site NotAbort .before).call _ _ heq' fun u => hRest _ (hk' u)
            · exact Shape.Conforms.toBegins site hin ha.1 hRest h
  theorem Shapes.Conforms.beginsOnce :
      ∀ (ss : Shapes V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A),
        ss.atMostOnce site (Frame.applications path) = true →
        ss.abortsOutsideTarget site (Frame.applications path) false = [] →
        ss.ownsAt j site (Frame.applications path) = true →
        (∀ q, K q → Program.NoBegin M site NotAbort q) →
        Shapes.Conforms M NotAbort ss j ren path K p → Program.BeginsOnce M site NotAbort p
    | .nil, _, _, _, _, p, _, _, _, _, h => by
        rw [Shapes.Conforms] at h
        exact Program.Stopped.beginsOnce site h
    | .cons arm rest, j, ren, path, K, p, ho, ha, hw, hK, h => by
        simp only [Shapes.atMostOnce, Bool.and_eq_true] at ho
        simp only [Shapes.abortsOutsideTarget, List.append_eq_nil_iff] at ha
        simp only [Shapes.ownsAt, Bool.and_eq_true] at hw
        rw [Shapes.Conforms] at h
        exact h.elim (Shape.Conforms.beginsOnce arm j ren path K p ho.1 ha.1 hw.1 hK)
          (Shapes.Conforms.beginsOnce rest j ren path K p ho.2 ha.2 hw.2 hK)
end

end

/-! ## For a typed program -/

/-- Where no function has a guard with `abort`, no local operation stops with it. -/
theorem Defs.fnTable_stopsIn_noAbort {hs : Headers V} (defs : Defs V hs) (h : Defs.fnsNoAbort defs = true) :
    FnTable.StopsIn (M := M) NotAbort (Defs.fnTable M defs) := by
  intro ins res o args
  cases o with
  | row key signature known =>
      simp only [localOp]
      split <;> first | trivial | rfl
  | owned o => exact ownedOp_noAbort M o args
  | literal => trivial
  | call callee => exact Defs.fnTable_noAbort M defs h _ callee args

/-- **The prover's meaning begins the retried attempt once, with every abort inside its body**,
from the functions' check and three decisions on the entry's shape. -/
theorem roleMeaning_abortsInside (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (prover : Role) (args : HList (RV M prover) hdr.ins)
    (target : Site) (hFns : Defs.fnsNoAbort p.defs = true)
    (hOnce : hdr.shape.atMostOnce target [] = true)
    (hOwned : hdr.shape.ownsAt prover target [] = true)
    (hAb : hdr.shape.abortsOutsideTarget target [] false = []) :
    Program.AbortsInside M target (roleMeaning M p callee prover [] args) :=
  Shape.Conforms.beginsOnce target hdr.shape prover id [] _ _ hOnce hAb hOwned
    (fun q ⟨v, hq⟩ => by subst hq; trivial)
    (roleMeaning_conforms p callee prover [] args NotAbort (Defs.fnTable_stopsIn_noAbort p.defs hFns))

end

end Zkc.Core
