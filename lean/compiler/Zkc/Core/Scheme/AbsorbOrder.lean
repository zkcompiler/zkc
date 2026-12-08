module

public import Zkc.Core.Scheme.Lookup
public import Zkc.Core.Meaning.ConformanceOccurrences

@[expose] public section

/-!
A role asks no coin that the prover hears after a message that the transcript leaves out.

The analysis of what a derived scheme's transcript absorbs (`Shape.eventsWithAbsorbRaw`,
`Scheme/Lookup.lean`) pairs each event of a shape with whether a coin of the verifier that the
prover hears may follow it. This module states what that analysis is for, of the process of
the role that draws those coins, and proves it from the role's conformance to the shape
(`Shape.Conforms`, which is the shape's order as a condition on what follows).

The automaton has one flag: a message of the prover was got that `absorbs` refuses
(`ROp.leftOut`). A coin of the role's own that the prover hears (`ROp.heardCoin`) is allowed
only while the flag is clear (`Program.AbsorbsFirst`). A process that conforms to a shape as
the role that the renaming sends to the verifier follows it, where `absorbs` holds at every
flow from the prover to the verifier that the analysis pairs with `true`
(`Shape.Conforms.absorbsFirst`; `AbsorbsFlagged` is that hypothesis, and the closure of the
flags over sites keeps it, `Shape.eventsWithAbsorb_flagged`). So does the meaning of the
verifier of a typed protocol (`roleMeaning_absorbsFirst`).

The induction splits what follows a part of the shape by the analysis's own flag: where a heard
coin may follow, what follows is to follow the automaton from the clear flag, and every
message of the part is absorbed, so the flag stays clear; where none may, what follows asks no
heard coin at all (`Program.Quiet`, by `Shape.Conforms.quiet` from `Shape.hasHeardDraw`), and
such a process follows the automaton from either flag.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- Whether an effect of a role is a coin of its own that `prover` hears. -/
def ROp.heardCoin (prover : Role) : ROp M → Bool
  | .own (.coin _) hearers _ _ _ _ => decide (prover ∈ hearers)
  | _ => false

/-- Whether an effect of a role is a message that it gets from `prover` and that `absorbs`
refuses at the occurrence's slot. -/
def ROp.leftOut (absorbs : Slot → FlowKind → V.Ty → Bool) (prover : Role) : ROp M → Bool
  | .get kind giver at_ τ => decide (giver = prover) && !absorbs at_.slot kind τ
  | _ => false

/-- What the automaton allows: a coin that `prover` hears only while no message was left
out. -/
def absorbsFirstAllows (prover : Role) (late : Bool) (op : ROp M) : Prop :=
  late = true → ROp.heardCoin M prover op = false

/-- The automaton's step: a message that is left out sets the flag. -/
def absorbsFirstNext (absorbs : Slot → FlowKind → V.Ty → Bool) (prover : Role) (late : Bool)
    (op : ROp M) (_ : (RSig M).Reply op) : Bool :=
  late || ROp.leftOut M absorbs prover op

/-- **A role's process asks no coin that the prover hears after a message of the prover that
is left out**, on every path, from the flag `late`. -/
abbrev Program.AbsorbsFirst (absorbs : Slot → FlowKind → V.Ty → Bool) (prover : Role) {A : Type}
    (late : Bool) (p : Program M A) : Prop :=
  Process.Follows (fun _ _ => True) (absorbsFirstAllows M prover)
    (absorbsFirstNext M absorbs prover) (fun _ _ => True) (fun _ _ => True) late p

/-- A role's process asks no coin that the prover hears, on any path. -/
abbrev Program.Quiet (prover : Role) {A : Type} (p : Program M A) : Prop :=
  p.Each (fun _ _ => True) (fun op => ROp.heardCoin M prover op = false) (fun _ => True)
    (fun _ => True)

variable {M}

/-- The flag was clear where it is clear after a step. -/
theorem absorbsFirstNext_clear {absorbs : Slot → FlowKind → V.Ty → Bool} {prover : Role}
    {late : Bool} {op : ROp M} {reply : (RSig M).Reply op}
    (clear : absorbsFirstNext M absorbs prover late op reply = false) : late = false :=
  (Bool.or_eq_false_iff.mp clear).1

/-- A message that is left out sets the flag. -/
theorem absorbsFirstNext_left {absorbs : Slot → FlowKind → V.Ty → Bool} {prover : Role}
    {late : Bool} {op : ROp M} {reply : (RSig M).Reply op}
    (left : ROp.leftOut M absorbs prover op = true) :
    absorbsFirstNext M absorbs prover late op reply = true := by
  unfold absorbsFirstNext
  rw [left, Bool.or_true]

/-- A process that asks no heard coin follows the automaton from either flag. -/
theorem Program.Quiet.absorbsFirst {absorbs : Slot → FlowKind → V.Ty → Bool} {prover : Role}
    {A : Type} {p : Program M A} (quiet : p.Quiet M prover) (late : Bool) :
    p.AbsorbsFirst M absorbs prover late :=
  Process.Follows.mono (allowed' := absorbsFirstAllows M prover) (fun _ _ ok => ok)
    (fun _ _ ok _ => ok) (fun _ _ _ => trivial) (fun _ _ _ => trivial) _ _
    (Process.Each.follows (absorbsFirstNext M absorbs prover) p late quiet)

/-- **`absorbs` holds wherever the analysis asks**: at the slot of the site, the kind and the
type of each flow from the prover to the verifier that a list of the analysis pairs with
`true`. -/
def AbsorbsFlagged (absorbs : Slot → FlowKind → V.Ty → Bool) (prover verifier : Role)
    (es : List (ShapeEvent V × Bool)) : Prop :=
  ∀ e, e ∈ es → e.2 = true → ∀ kind giver getters, e.1.cls = .flow kind giver getters →
    giver = prover → verifier ∈ getters → absorbs (Slot.ofSite e.1.site) kind e.1.τ = true

section
variable {absorbs : Slot → FlowKind → V.Ty → Bool} {prover verifier : Role}

theorem AbsorbsFlagged.left {first second : List (ShapeEvent V × Bool)}
    (flagged : AbsorbsFlagged absorbs prover verifier (first ++ second)) :
    AbsorbsFlagged absorbs prover verifier first :=
  fun e inside => flagged e (List.mem_append_left _ inside)

theorem AbsorbsFlagged.right {first second : List (ShapeEvent V × Bool)}
    (flagged : AbsorbsFlagged absorbs prover verifier (first ++ second)) :
    AbsorbsFlagged absorbs prover verifier second :=
  fun e inside => flagged e (List.mem_append_right _ inside)

theorem AbsorbsFlagged.tail {head : ShapeEvent V × Bool} {rest : List (ShapeEvent V × Bool)}
    (flagged : AbsorbsFlagged absorbs prover verifier (head :: rest)) :
    AbsorbsFlagged absorbs prover verifier rest :=
  fun e inside => flagged e (List.mem_cons_of_mem _ inside)

/-! ## A shape with no heard coin -/

mutual
  /-- **A process that conforms to a shape with no coin of the verifier that the prover hears
  asks no heard coin**, where what follows it asks none. -/
  theorem Shape.Conforms.quiet {fnStop : Stop → Prop} {A : Type} :
      ∀ (s : Shape V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A), ren j = verifier →
        Shape.hasHeardDraw prover verifier ren s = false →
        (∀ q, K q → q.Quiet M prover) → Shape.Conforms M fnStop s j ren path K p →
        p.Quiet M prover
    | .nil, _, _, _, _, _, _, _, after, h => by
        rw [Shape.Conforms] at h
        rcases h with ⟨why, rfl, _⟩ | kept
        · trivial
        · exact after _ kept
    | .event key (.flow kind giver getters) _ τ rest, j, ren, path, K, p, role, none_, after, h => by
        rw [Shape.Conforms] at h
        rw [Shape.hasHeardDraw, Bool.or_eq_false_iff] at none_
        split at h
        · rcases h with ⟨why, rfl, _⟩ | ⟨x, k, rfl, later⟩
          · trivial
          · exact ⟨rfl, fun u _ =>
              Shape.Conforms.quiet rest j ren path K (k u) role none_.2 after (later u)⟩
        · split at h
          · rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, later⟩
            · trivial
            · exact ⟨rfl, fun x _ =>
                Shape.Conforms.quiet rest j ren path K (k x) role none_.2 after (later x)⟩
          · exact Shape.Conforms.quiet rest j ren path K p role none_.2 after h
    | .event key (.given kind owner hearers) _ τ rest, j, ren, path, K, p, role, none_, after, h => by
        rw [Shape.Conforms] at h
        rw [Shape.hasHeardDraw, Bool.or_eq_false_iff] at none_
        split at h
        · next mine =>
          rcases h with ⟨why, rfl, _⟩ | ⟨ins, payload, k, rfl, later⟩
          · trivial
          · refine ⟨?_, fun x _ =>
              Shape.Conforms.quiet rest j ren path K (k x) role none_.2 after (later x)⟩
            cases kind with
            | request service => rfl
            | coin law =>
                have first : decide (ren owner = verifier ∧ prover ∈ hearers.map ren) = false :=
                  none_.1
                exact decide_eq_false fun inside =>
                  (of_decide_eq_false first) ⟨mine ▸ role, inside⟩
        · split at h
          · rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, later⟩
            · trivial
            · exact ⟨rfl, fun x _ =>
                Shape.Conforms.quiet rest j ren path K (k x) role none_.2 after (later x)⟩
          · exact Shape.Conforms.quiet rest j ren path K p role none_.2 after h
    | .choice _ ps arms rest, j, ren, path, K, p, role, none_, after, h => by
        rw [Shape.Conforms] at h
        rw [Shape.hasHeardDraw, Bool.or_eq_false_iff] at none_
        split at h
        · exact Shapes.Conforms.quiet arms j ren path _ p role none_.1
            (fun q kept => Shape.Conforms.quiet rest j ren path K q role none_.2 after kept) h
        · exact Shape.Conforms.quiet rest j ren path K p role none_.2 after h
    | .loop key ps body rest, j, ren, path, K, p, role, none_, after, h => by
        rw [Shape.Conforms] at h
        rw [Shape.hasHeardDraw, Bool.or_eq_false_iff] at none_
        split at h
        · obtain ⟨n, iterated⟩ := h
          exact Shape.Iterations.elim
            (fun i K' q afterK stepped =>
              Shape.Conforms.quiet body j ren (path ++ [.iteration key i]) K' q role none_.1
                afterK stepped)
            n 0 _ p
            (fun q kept => Shape.Conforms.quiet rest j ren path K q role none_.2 after kept)
            iterated
        · exact Shape.Conforms.quiet rest j ren path K p role none_.2 after h
    | .apply key _ roles inner rest, j, ren, path, K, p, role, none_, after, h => by
        rw [Shape.Conforms] at h
        rw [Shape.hasHeardDraw, Bool.or_eq_false_iff] at none_
        exact Shape.Conforms.quiet inner _ _ (path ++ [.application key]) _ p
          (by
            show ren ((RoleMap.ofRoles roles).to ((RoleMap.ofRoles roles).back j)) = verifier
            rw [RoleMap.right]
            exact role)
          none_.1
          (fun q kept => Shape.Conforms.quiet rest j ren path K q role none_.2 after kept) h
    | .block key number body rest, j, ren, path, K, p, role, none_, after, h => by
        rw [Shape.Conforms] at h
        rw [Shape.hasHeardDraw, Bool.or_eq_false_iff] at none_
        exact Shape.Conforms.quiet body j ren (path ++ [.iteration key number]) _ p role none_.1
          (fun q kept => Shape.Conforms.quiet rest j ren path K q role none_.2 after kept) h
    | .guard key who why rest, j, ren, path, K, p, role, none_, after, h => by
        rw [Shape.Conforms] at h
        rw [Shape.hasHeardDraw] at none_
        split at h
        · rcases h with rfl | kept
          · trivial
          · exact Shape.Conforms.quiet rest j ren path K p role none_ after kept
        · exact Shape.Conforms.quiet rest j ren path K p role none_ after h
    | .attempt key w body rest, j, ren, path, K, p, role, none_, after, h => by
        rw [Shape.Conforms] at h
        rw [Shape.hasHeardDraw, Bool.or_eq_false_iff] at none_
        split at h
        · rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, later⟩
          · trivial
          · exact ⟨rfl, fun n _ =>
              Shape.Conforms.quiet body j ren path _ (k n) role none_.1
                (fun q settled => by
                  obtain ⟨k', rfl, more⟩ := settled
                  exact ⟨rfl, fun u _ =>
                    Shape.Conforms.quiet rest j ren path K (k' u) role none_.2 after (more u)⟩)
                (later n)⟩
        · exact Shape.Conforms.quiet body j ren path _ p role none_.1
            (fun q kept => Shape.Conforms.quiet rest j ren path K q role none_.2 after kept) h
  theorem Shapes.Conforms.quiet {fnStop : Stop → Prop} {A : Type} :
      ∀ (arms : Shapes V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A), ren j = verifier →
        Shapes.hasHeardDraw prover verifier ren arms = false →
        (∀ q, K q → q.Quiet M prover) → Shapes.Conforms M fnStop arms j ren path K p →
        p.Quiet M prover
    | .nil, _, _, _, _, _, _, _, _, h => by
        rw [Shapes.Conforms] at h
        obtain ⟨why, rfl, _⟩ := h
        trivial
    | .cons arm rest, j, ren, path, K, p, role, none_, after, h => by
        rw [Shapes.Conforms] at h
        rw [Shapes.hasHeardDraw, Bool.or_eq_false_iff] at none_
        rcases h with here | later
        · exact Shape.Conforms.quiet arm j ren path K p role none_.1 after here
        · exact Shapes.Conforms.quiet rest j ren path K p role none_.2 after later
end

/-- What follows a part of a shape asks no heard coin, where no heard coin may follow the
part: the rest of the shape has none, and what follows the rest asks none. -/
theorem Shape.Conforms.calm {fnStop : Stop → Prop} {A : Type} (rest : Shape V) (j : Role)
    (ren : Role → Role) (path : List Frame) (K : Program M A → Prop) (role : ren j = verifier)
    {drawAfter : Bool} (calm : drawAfter = false → ∀ q, K q → q.Quiet M prover)
    (none_ : (drawAfter || Shape.hasHeardDraw prover verifier ren rest) = false) :
    ∀ q, Shape.Conforms M fnStop rest j ren path K q → q.Quiet M prover :=
  fun q kept =>
    Shape.Conforms.quiet rest j ren path K q role (Bool.or_eq_false_iff.mp none_).2
      (calm (Bool.or_eq_false_iff.mp none_).1) kept

/-! ## The order -/

mutual
  /-- **A process that conforms to a shape, as the role that draws the heard coins, asks none
  of them after a message that is left out**, where `absorbs` holds wherever the analysis of
  the shape asks, what follows the process follows the automaton from the clear flag, and what
  follows asks no heard coin where the analysis was told that none follows. -/
  theorem Shape.Conforms.absorbsFirst {fnStop : Stop → Prop} {A : Type} :
      ∀ (s : Shape V) (j : Role) (ren : Role → Role) (path : List Frame) (drawAfter : Bool)
        (K : Program M A → Prop) (p : Program M A), ren j = verifier →
        Frame.AllOfProgram path →
        AbsorbsFlagged absorbs prover verifier
          (Shape.eventsWithAbsorbRaw prover verifier (Frame.applications path) ren drawAfter s) →
        (∀ q, K q → q.AbsorbsFirst M absorbs prover false) →
        (drawAfter = false → ∀ q, K q → q.Quiet M prover) →
        Shape.Conforms M fnStop s j ren path K p → p.AbsorbsFirst M absorbs prover false
    | .nil, _, _, _, _, _, _, _, _, _, after, _, h => by
        rw [Shape.Conforms] at h
        rcases h with ⟨why, rfl, _⟩ | kept
        · trivial
        · exact after _ kept
    | .event key (.flow kind giver getters) _ τ rest, j, ren, path, drawAfter, K, p, role, root,
        flagged, after, calm, h => by
        rw [Shape.Conforms] at h
        simp only [Shape.eventsWithAbsorbRaw] at flagged
        split at h
        · rcases h with ⟨why, rfl, _⟩ | ⟨x, k, rfl, later⟩
          · trivial
          · exact ⟨fun late => Bool.noConfusion late, fun u _ =>
              Shape.Conforms.absorbsFirst rest j ren path drawAfter K (k u) role root
                flagged.tail after calm (later u)⟩
        · split at h
          · next among =>
            rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, later⟩
            · trivial
            · refine ⟨fun late => Bool.noConfusion late, fun x _ => ?_⟩
              show Process.Follows _ _ _ _ _
                (false || ROp.leftOut M absorbs prover (.get kind (ren giver) ⟨path, key⟩ τ)) (k x)
              cases left : ROp.leftOut M absorbs prover (.get kind (ren giver) ⟨path, key⟩ τ) with
              | false =>
                  exact Shape.Conforms.absorbsFirst rest j ren path drawAfter K (k x) role root
                    flagged.tail after calm (later x)
              | true =>
                  obtain ⟨from_, refused⟩ :
                      ren giver = prover ∧
                        absorbs (Slot.ofSite ⟨Frame.applications path, key⟩) kind τ = false := by
                    have both : (decide (ren giver = prover) &&
                        !absorbs (Occurrence.slot ⟨path, key⟩) kind τ) = true := left
                    rw [Occurrence.slot_ofProgram (at_ := ⟨path, key⟩) root] at both
                    obtain ⟨giver_, not_⟩ := (Bool.and_eq_true _ _).mp both
                    have refused' : absorbs (Slot.ofSite (Occurrence.site ⟨path, key⟩)) kind τ = false := by
                      simpa using not_
                    exact ⟨of_decide_eq_true giver_, refused'⟩
                  have none_ : (drawAfter || Shape.hasHeardDraw prover verifier ren rest) =
                      false := by
                    cases needed : (drawAfter || Shape.hasHeardDraw prover verifier ren rest) with
                    | false => rfl
                    | true =>
                        have absorbed := flagged _ List.mem_cons_self needed kind (ren giver)
                          (getters.map ren) rfl from_
                          (by rw [← role]; exact List.mem_map_of_mem among)
                        exact absurd (absorbed.symm.trans refused) (by decide)
                  exact (Shape.Conforms.calm rest j ren path K role calm none_ (k x)
                    (later x)).absorbsFirst true
          · exact Shape.Conforms.absorbsFirst rest j ren path drawAfter K p role root
              flagged.tail after calm h
    | .event key (.given kind owner hearers) _ τ rest, j, ren, path, drawAfter, K, p, role, root,
        flagged, after, calm, h => by
        rw [Shape.Conforms] at h
        simp only [Shape.eventsWithAbsorbRaw] at flagged
        split at h
        · rcases h with ⟨why, rfl, _⟩ | ⟨ins, payload, k, rfl, later⟩
          · trivial
          · exact ⟨fun late => Bool.noConfusion late, fun x _ =>
              Shape.Conforms.absorbsFirst rest j ren path drawAfter K (k x) role root
                flagged.tail after calm (later x)⟩
        · split at h
          · rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, later⟩
            · trivial
            · exact ⟨fun late => Bool.noConfusion late, fun x _ =>
                Shape.Conforms.absorbsFirst rest j ren path drawAfter K (k x) role root
                  flagged.tail after calm (later x)⟩
          · exact Shape.Conforms.absorbsFirst rest j ren path drawAfter K p role root
              flagged.tail after calm h
    | .choice _ ps arms rest, j, ren, path, drawAfter, K, p, role, root, flagged, after, calm,
        h => by
        rw [Shape.Conforms] at h
        simp only [Shape.eventsWithAbsorbRaw] at flagged
        have rest' : ∀ q, Shape.Conforms M fnStop rest j ren path K q →
            q.AbsorbsFirst M absorbs prover false := fun q kept =>
          Shape.Conforms.absorbsFirst rest j ren path drawAfter K q role root flagged.right
            after calm kept
        split at h
        · exact Shapes.Conforms.absorbsFirst arms j ren path _ _ p role root flagged.left rest'
            (Shape.Conforms.calm rest j ren path K role calm) h
        · exact rest' p h
    | .loop key ps body rest, j, ren, path, drawAfter, K, p, role, root, flagged, after, calm,
        h => by
        rw [Shape.Conforms] at h
        simp only [Shape.eventsWithAbsorbRaw] at flagged
        have rest' : ∀ q, Shape.Conforms M fnStop rest j ren path K q →
            q.AbsorbsFirst M absorbs prover false := fun q kept =>
          Shape.Conforms.absorbsFirst rest j ren path drawAfter K q role root flagged.right
            after calm kept
        split at h
        · obtain ⟨n, iterated⟩ := h
          have inBody := flagged.left
          cases flag : (drawAfter || Shape.hasHeardDraw prover verifier ren rest ||
              Shape.hasHeardDraw prover verifier ren body) with
          | true =>
              rw [flag] at inBody
              exact Shape.Iterations.elim
                (fun i K' q afterK stepped =>
                  Shape.Conforms.absorbsFirst body j ren (path ++ [.iteration key i]) true K' q
                    role (Frame.allOfProgram_snoc root rfl)
                    (by rw [Frame.applications_iteration]; exact inBody)
                    afterK (fun none_ => nomatch none_) stepped)
                n 0 _ p rest' iterated
          | false =>
              obtain ⟨before, quietBody⟩ := Bool.or_eq_false_iff.mp flag
              exact Program.Quiet.absorbsFirst
                (Shape.Iterations.elim
                  (fun i K' q afterK stepped =>
                    Shape.Conforms.quiet body j ren (path ++ [.iteration key i]) K' q role
                      quietBody afterK stepped)
                  n 0 _ p (Shape.Conforms.calm rest j ren path K role calm before) iterated)
                false
        · exact rest' p h
    | .apply key _ roles inner rest, j, ren, path, drawAfter, K, p, role, root, flagged, after,
        calm, h => by
        rw [Shape.Conforms] at h
        simp only [Shape.eventsWithAbsorbRaw] at flagged
        exact Shape.Conforms.absorbsFirst inner _ _ (path ++ [.application key]) _ _ p
          (by
            show ren ((RoleMap.ofRoles roles).to ((RoleMap.ofRoles roles).back j)) = verifier
            rw [RoleMap.right]
            exact role)
          (Frame.allOfProgram_snoc root rfl)
          (by rw [Frame.applications_application]; exact flagged.left)
          (fun q kept =>
            Shape.Conforms.absorbsFirst rest j ren path drawAfter K q role root flagged.right
              after calm kept)
          (Shape.Conforms.calm rest j ren path K role calm) h
    | .block key number body rest, j, ren, path, drawAfter, K, p, role, root, flagged, after,
        calm, h => by
        rw [Shape.Conforms] at h
        simp only [Shape.eventsWithAbsorbRaw] at flagged
        exact Shape.Conforms.absorbsFirst body j ren (path ++ [.iteration key number]) _ _ p role
          (Frame.allOfProgram_snoc root rfl)
          (by rw [Frame.applications_iteration]; exact flagged.left)
          (fun q kept =>
            Shape.Conforms.absorbsFirst rest j ren path drawAfter K q role root flagged.right
              after calm kept)
          (Shape.Conforms.calm rest j ren path K role calm) h
    | .guard key who why rest, j, ren, path, drawAfter, K, p, role, root, flagged, after, calm,
        h => by
        rw [Shape.Conforms] at h
        simp only [Shape.eventsWithAbsorbRaw] at flagged
        split at h
        · rcases h with rfl | kept
          · trivial
          · exact Shape.Conforms.absorbsFirst rest j ren path drawAfter K p role root flagged
              after calm kept
        · exact Shape.Conforms.absorbsFirst rest j ren path drawAfter K p role root flagged
            after calm h
    | .attempt key w body rest, j, ren, path, drawAfter, K, p, role, root, flagged, after, calm,
        h => by
        rw [Shape.Conforms] at h
        simp only [Shape.eventsWithAbsorbRaw] at flagged
        have rest' : ∀ q, Shape.Conforms M fnStop rest j ren path K q →
            q.AbsorbsFirst M absorbs prover false := fun q kept =>
          Shape.Conforms.absorbsFirst rest j ren path drawAfter K q role root flagged.right
            after calm kept
        split at h
        · rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, later⟩
          · trivial
          · exact ⟨fun late => Bool.noConfusion late, fun n _ =>
              Shape.Conforms.absorbsFirst body j ren path _ _ (k n) role root flagged.left
                (fun q settled => by
                  obtain ⟨k', rfl, more⟩ := settled
                  exact ⟨fun late => Bool.noConfusion late, fun u _ => rest' (k' u) (more u)⟩)
                (fun none_ q settled => by
                  obtain ⟨k', rfl, more⟩ := settled
                  exact ⟨rfl, fun u _ =>
                    Shape.Conforms.calm rest j ren path K role calm none_ (k' u) (more u)⟩)
                (later n)⟩
        · exact Shape.Conforms.absorbsFirst body j ren path _ _ p role root flagged.left rest'
            (Shape.Conforms.calm rest j ren path K role calm) h
  theorem Shapes.Conforms.absorbsFirst {fnStop : Stop → Prop} {A : Type} :
      ∀ (arms : Shapes V) (j : Role) (ren : Role → Role) (path : List Frame) (drawAfter : Bool)
        (K : Program M A → Prop) (p : Program M A), ren j = verifier →
        Frame.AllOfProgram path →
        AbsorbsFlagged absorbs prover verifier
          (Shapes.eventsWithAbsorbRaw prover verifier (Frame.applications path) ren drawAfter
            arms) →
        (∀ q, K q → q.AbsorbsFirst M absorbs prover false) →
        (drawAfter = false → ∀ q, K q → q.Quiet M prover) →
        Shapes.Conforms M fnStop arms j ren path K p → p.AbsorbsFirst M absorbs prover false
    | .nil, _, _, _, _, _, _, _, _, _, _, _, h => by
        rw [Shapes.Conforms] at h
        obtain ⟨why, rfl, _⟩ := h
        trivial
    | .cons arm rest, j, ren, path, drawAfter, K, p, role, root, flagged, after, calm, h => by
        rw [Shapes.Conforms] at h
        simp only [Shapes.eventsWithAbsorbRaw] at flagged
        rcases h with here | later
        · exact Shape.Conforms.absorbsFirst arm j ren path drawAfter K p role root flagged.left
            after calm here
        · exact Shapes.Conforms.absorbsFirst rest j ren path drawAfter K p role root
            flagged.right after calm later
end

/-! ## The closure of the flags, and a typed protocol -/

/-- **The closure of the flags over sites clears none**: a flow from the prover to the
verifier that the raw pass pairs with `true` is paired with `true` after it. -/
theorem closeAbsorbSites_raises (es : List (ShapeEvent V × Bool)) {e : ShapeEvent V × Bool}
    (inside : e ∈ es) (need : e.2 = true) {kind : FlowKind} {giver : Role} {getters : List Role}
    (ofClass : e.1.cls = .flow kind giver getters) (from_ : giver = prover)
    (to : verifier ∈ getters) : (e.1, true) ∈ closeAbsorbSites prover verifier es := by
  unfold closeAbsorbSites
  refine List.mem_map.mpr ⟨e, inside, ?_⟩
  rw [ofClass]
  dsimp only
  rw [ite_eq_left ⟨from_, to⟩]
  refine congrArg (Prod.mk e.1) (decide_eq_true (List.mem_filterMap.mpr ⟨e, inside, ?_⟩))
  rw [ite_eq_left need, ofClass]
  dsimp only
  rw [ite_eq_left ⟨from_, to⟩]

/-- Where `absorbs` holds at what the analysis flags after its closure, it holds at what the
raw pass flags. -/
theorem Shape.eventsWithAbsorb_flagged (through : List Key) (rename : Role → Role)
    (drawAfter : Bool) (s : Shape V)
    (closed : AbsorbsFlagged absorbs prover verifier
      (s.eventsWithAbsorb prover verifier through rename drawAfter)) :
    AbsorbsFlagged absorbs prover verifier
      (Shape.eventsWithAbsorbRaw prover verifier through rename drawAfter s) :=
  fun e inside need kind giver getters ofClass from_ to =>
    closed (e.1, true) (closeAbsorbSites_raises _ inside need ofClass from_ to) rfl kind giver
      getters ofClass from_ to

/-- **The verifier of a typed protocol asks no coin that the prover hears after a message of
the prover that is left out**, on every path of replies, from a path of frames of a program,
where `absorbs` holds wherever the analysis of the protocol's shape asks. -/
theorem roleMeaning_absorbsFirst (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (root : Frame.AllOfProgram path)
    (flagged : AbsorbsFlagged absorbs prover verifier
      (hdr.shape.eventsWithAbsorb prover verifier (Frame.applications path) id false))
    (args : HList (RV M verifier) hdr.ins) :
    (roleMeaning M p callee verifier path args).AbsorbsFirst M absorbs prover false :=
  Shape.Conforms.absorbsFirst hdr.shape verifier id path false _ _ rfl root
    (Shape.eventsWithAbsorb_flagged _ id false hdr.shape flagged)
    (fun q returned => by
      obtain ⟨v, rfl⟩ := returned
      trivial)
    (fun _ q returned => by
      obtain ⟨v, rfl⟩ := returned
      trivial)
    (roleMeaning_conforms p callee verifier path args (fun _ => True)
      (fun _ _ => Process.every_true _ _))

end

end

end Zkc.Core
