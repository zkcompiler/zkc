module

public import Zkc.Core.Program.Shape
public import Zkc.Core.Program.Located

@[expose] public section

/-!
The scopes of a shape that a scheme's declaration is checked against: the sites of its
attempts, whether the attempt at a site is reached at most once on a path and whether a role
alone owns it, the guards with the reason `abort` that are outside an attempt or outside a
given one, whether an attempt is inside itself, and whether a shape is a straight line.

An application is read by the role map of its roles (`RoleMap.ofRoles`), as the role's process
reads it.
-/

namespace Zkc.Core

mutual
  /-- The sites of the attempts of a shape, through its applications. -/
  def Shape.attemptSites {V : Vocabulary} (through : List Key) : Shape V → List Site
    | .nil => []
    | .event _ _ _ rest => Shape.attemptSites through rest
    | .choice _ _ arms rest => Shapes.attemptSites through arms ++ Shape.attemptSites through rest
    | .loop _ _ body rest => Shape.attemptSites through body ++ Shape.attemptSites through rest
    | .apply key _ _ inner rest =>
        Shape.attemptSites (through ++ [key]) inner ++ Shape.attemptSites through rest
    | .block _ _ body rest => Shape.attemptSites through body ++ Shape.attemptSites through rest
    | .guard _ _ _ rest => Shape.attemptSites through rest
    | .attempt key _ body rest =>
        ⟨through, key⟩ :: (Shape.attemptSites through body ++ Shape.attemptSites through rest)
  def Shapes.attemptSites {V : Vocabulary} (through : List Key) : Shapes V → List Site
    | .nil => []
    | .cons arm rest => Shape.attemptSites through arm ++ Shapes.attemptSites through rest
end

mutual
  /-- Whether the attempt at `target` is reached at most once on every path: it is not inside a
  loop, not inside itself, and not reached again after it. -/
  def Shape.atMostOnce {V : Vocabulary} (target : Site) (through : List Key) : Shape V → Bool
    | .nil => true
    | .event _ _ _ rest => Shape.atMostOnce target through rest
    | .choice _ _ arms rest =>
        Shapes.atMostOnce target through arms && Shape.atMostOnce target through rest &&
          (!decide (target ∈ Shapes.attemptSites through arms) ||
            !decide (target ∈ Shape.attemptSites through rest))
    | .loop _ _ body rest =>
        !decide (target ∈ Shape.attemptSites through body) && Shape.atMostOnce target through rest
    | .apply key _ _ inner rest =>
        Shape.atMostOnce target (through ++ [key]) inner && Shape.atMostOnce target through rest &&
          (!decide (target ∈ Shape.attemptSites (through ++ [key]) inner) ||
            !decide (target ∈ Shape.attemptSites through rest))
    | .block _ _ body rest =>
        Shape.atMostOnce target through body && Shape.atMostOnce target through rest &&
          (!decide (target ∈ Shape.attemptSites through body) ||
            !decide (target ∈ Shape.attemptSites through rest))
    | .guard _ _ _ rest => Shape.atMostOnce target through rest
    | .attempt key _ body rest =>
        if ⟨through, key⟩ = target then
          !decide (target ∈ Shape.attemptSites through body) &&
            !decide (target ∈ Shape.attemptSites through rest)
        else
          Shape.atMostOnce target through body && Shape.atMostOnce target through rest &&
            (!decide (target ∈ Shape.attemptSites through body) ||
              !decide (target ∈ Shape.attemptSites through rest))
  def Shapes.atMostOnce {V : Vocabulary} (target : Site) (through : List Key) : Shapes V → Bool
    | .nil => true
    | .cons arm rest => Shape.atMostOnce target through arm && Shapes.atMostOnce target through rest
end

mutual
  /-- Whether the role `j` alone owns every attempt at `target`; in a callee, the role that `j`
  plays there, by the role map of the application's roles (`RoleMap.ofRoles`). -/
  def Shape.ownsAt {V : Vocabulary} (j : Role) (target : Site) (through : List Key) :
      Shape V → Bool
    | .nil => true
    | .event _ _ _ rest => Shape.ownsAt j target through rest
    | .choice _ _ arms rest => Shapes.ownsAt j target through arms && Shape.ownsAt j target through rest
    | .loop _ _ body rest => Shape.ownsAt j target through body && Shape.ownsAt j target through rest
    | .apply key _ roles inner rest =>
        Shape.ownsAt ((RoleMap.ofRoles roles).back j) target (through ++ [key]) inner &&
          Shape.ownsAt j target through rest
    | .block _ _ body rest => Shape.ownsAt j target through body && Shape.ownsAt j target through rest
    | .guard _ _ _ rest => Shape.ownsAt j target through rest
    | .attempt key w body rest =>
        (!decide (⟨through, key⟩ = target) || decide (w = [j])) &&
          Shape.ownsAt j target through body && Shape.ownsAt j target through rest
  def Shapes.ownsAt {V : Vocabulary} (j : Role) (target : Site) (through : List Key) :
      Shapes V → Bool
    | .nil => true
    | .cons arm rest => Shape.ownsAt j target through arm && Shapes.ownsAt j target through rest
end

mutual
  /-- The sites of the guards with `abort` of a shape that are not inside an attempt, through
  its applications; `inside` says whether the shape is inside one. -/
  def Shape.abortsOutside {V : Vocabulary} (through : List Key) (inside : Bool) :
      Shape V → List Site
    | .nil => []
    | .event _ _ _ rest => Shape.abortsOutside through inside rest
    | .choice _ _ arms rest =>
        Shapes.abortsOutside through inside arms ++ Shape.abortsOutside through inside rest
    | .loop _ _ body rest =>
        Shape.abortsOutside through inside body ++ Shape.abortsOutside through inside rest
    | .apply key _ _ inner rest =>
        Shape.abortsOutside (through ++ [key]) inside inner ++ Shape.abortsOutside through inside rest
    | .block _ _ body rest =>
        Shape.abortsOutside through inside body ++ Shape.abortsOutside through inside rest
    | .guard key _ why rest =>
        (if why = .abort ∧ inside = false then [⟨through, key⟩] else []) ++
          Shape.abortsOutside through inside rest
    | .attempt _ _ body rest =>
        Shape.abortsOutside through true body ++ Shape.abortsOutside through inside rest
  def Shapes.abortsOutside {V : Vocabulary} (through : List Key) (inside : Bool) :
      Shapes V → List Site
    | .nil => []
    | .cons arm rest => Shape.abortsOutside through inside arm ++ Shapes.abortsOutside through inside rest
end

mutual
  /-- The sites of the guards with `abort` of a shape that are not inside the specific declared
  retry attempt `target`; `inside` says whether the shape is already inside `target`. -/
  def Shape.abortsOutsideTarget {V : Vocabulary} (target : Site) (through : List Key)
      (inside : Bool) : Shape V → List Site
    | .nil => []
    | .event _ _ _ rest => Shape.abortsOutsideTarget target through inside rest
    | .choice _ _ arms rest =>
        Shapes.abortsOutsideTarget target through inside arms ++
          Shape.abortsOutsideTarget target through inside rest
    | .loop _ _ body rest =>
        Shape.abortsOutsideTarget target through inside body ++
          Shape.abortsOutsideTarget target through inside rest
    | .apply key _ _ inner rest =>
        Shape.abortsOutsideTarget target (through ++ [key]) inside inner ++
          Shape.abortsOutsideTarget target through inside rest
    | .block _ _ body rest =>
        Shape.abortsOutsideTarget target through inside body ++
          Shape.abortsOutsideTarget target through inside rest
    | .guard key _ why rest =>
        (if why = .abort ∧ inside = false then [⟨through, key⟩] else []) ++
          Shape.abortsOutsideTarget target through inside rest
    | .attempt key _ body rest =>
        let insideBody := inside || decide (⟨through, key⟩ = target)
        Shape.abortsOutsideTarget target through insideBody body ++
          Shape.abortsOutsideTarget target through inside rest
  def Shapes.abortsOutsideTarget {V : Vocabulary} (target : Site) (through : List Key)
      (inside : Bool) : Shapes V → List Site
    | .nil => []
    | .cons arm rest =>
        Shape.abortsOutsideTarget target through inside arm ++
          Shapes.abortsOutsideTarget target through inside rest
end

mutual
  theorem Shape.abortsOutside_true_eq_nil {V : Vocabulary} (through : List Key) :
      ∀ (s : Shape V), Shape.abortsOutside through true s = []
    | .nil => rfl
    | .event _ _ _ rest => Shape.abortsOutside_true_eq_nil through rest
    | .choice _ _ arms rest => by
        simp [Shape.abortsOutside, Shapes.abortsOutside_true_eq_nil, Shape.abortsOutside_true_eq_nil]
    | .loop _ _ body rest => by
        simp [Shape.abortsOutside, Shape.abortsOutside_true_eq_nil]
    | .apply key _ _ inner rest => by
        simp [Shape.abortsOutside, Shape.abortsOutside_true_eq_nil]
    | .block _ _ body rest => by
        simp [Shape.abortsOutside, Shape.abortsOutside_true_eq_nil]
    | .guard _ _ _ rest => by
        simp [Shape.abortsOutside, Shape.abortsOutside_true_eq_nil]
    | .attempt _ _ body rest => by
        simp [Shape.abortsOutside, Shape.abortsOutside_true_eq_nil]
  theorem Shapes.abortsOutside_true_eq_nil {V : Vocabulary} (through : List Key) :
      ∀ (ss : Shapes V), Shapes.abortsOutside through true ss = []
    | .nil => rfl
    | .cons arm rest => by
        simp [Shapes.abortsOutside, Shape.abortsOutside_true_eq_nil, Shapes.abortsOutside_true_eq_nil]
end

mutual
  theorem Shape.abortsOutside_eq_nil_of_target {V : Vocabulary} (target : Site)
      (through : List Key) (inside : Bool) :
      ∀ (s : Shape V),
        Shape.abortsOutsideTarget target through inside s = [] →
        Shape.abortsOutside through inside s = []
    | .nil, _ => rfl
    | .event _ _ _ rest, h => Shape.abortsOutside_eq_nil_of_target target through inside rest h
    | .choice _ _ arms rest, h => by
        simp only [Shape.abortsOutsideTarget, Shape.abortsOutside, List.append_eq_nil_iff] at h ⊢
        exact ⟨Shapes.abortsOutside_eq_nil_of_target target through inside arms h.1,
          Shape.abortsOutside_eq_nil_of_target target through inside rest h.2⟩
    | .loop _ _ body rest, h => by
        simp only [Shape.abortsOutsideTarget, Shape.abortsOutside, List.append_eq_nil_iff] at h ⊢
        exact ⟨Shape.abortsOutside_eq_nil_of_target target through inside body h.1,
          Shape.abortsOutside_eq_nil_of_target target through inside rest h.2⟩
    | .apply key _ _ inner rest, h => by
        simp only [Shape.abortsOutsideTarget, Shape.abortsOutside, List.append_eq_nil_iff] at h ⊢
        exact ⟨Shape.abortsOutside_eq_nil_of_target target (through ++ [key]) inside inner h.1,
          Shape.abortsOutside_eq_nil_of_target target through inside rest h.2⟩
    | .block _ _ body rest, h => by
        simp only [Shape.abortsOutsideTarget, Shape.abortsOutside, List.append_eq_nil_iff] at h ⊢
        exact ⟨Shape.abortsOutside_eq_nil_of_target target through inside body h.1,
          Shape.abortsOutside_eq_nil_of_target target through inside rest h.2⟩
    | .guard _ _ _ rest, h => by
        simp only [Shape.abortsOutsideTarget, Shape.abortsOutside, List.append_eq_nil_iff] at h ⊢
        exact ⟨h.1, Shape.abortsOutside_eq_nil_of_target target through inside rest h.2⟩
    | .attempt _ _ body rest, h => by
        simp only [Shape.abortsOutsideTarget, Shape.abortsOutside, List.append_eq_nil_iff] at h ⊢
        exact ⟨Shape.abortsOutside_true_eq_nil through body,
          Shape.abortsOutside_eq_nil_of_target target through inside rest h.2⟩

  theorem Shapes.abortsOutside_eq_nil_of_target {V : Vocabulary} (target : Site)
      (through : List Key) (inside : Bool) :
      ∀ (ss : Shapes V),
        Shapes.abortsOutsideTarget target through inside ss = [] →
        Shapes.abortsOutside through inside ss = []
    | .nil, _ => rfl
    | .cons arm rest, h => by
        simp only [Shapes.abortsOutsideTarget, Shapes.abortsOutside, List.append_eq_nil_iff] at h ⊢
        exact ⟨Shape.abortsOutside_eq_nil_of_target target through inside arm h.1,
          Shapes.abortsOutside_eq_nil_of_target target through inside rest h.2⟩
end

mutual
  /-- Whether `target` never occurs inside the body of an `.attempt` at `target`.
  Holds for every standard scheme (including attempts inside loops, choices, and sub-protocols). -/
  def Shape.noNestedAttempt {V : Vocabulary} (target : Site) (through : List Key) : Shape V → Bool
    | .nil => true
    | .event _ _ _ rest => Shape.noNestedAttempt target through rest
    | .choice _ _ arms rest =>
        Shapes.noNestedAttempt target through arms && Shape.noNestedAttempt target through rest
    | .loop _ _ body rest =>
        Shape.noNestedAttempt target through body && Shape.noNestedAttempt target through rest
    | .apply key _ _ inner rest =>
        Shape.noNestedAttempt target (through ++ [key]) inner && Shape.noNestedAttempt target through rest
    | .block _ _ body rest =>
        Shape.noNestedAttempt target through body && Shape.noNestedAttempt target through rest
    | .guard _ _ _ rest => Shape.noNestedAttempt target through rest
    | .attempt key _ body rest =>
        (if ⟨through, key⟩ = target then !decide (target ∈ body.attemptSites through) else true) &&
        Shape.noNestedAttempt target through body &&
        Shape.noNestedAttempt target through rest

  def Shapes.noNestedAttempt {V : Vocabulary} (target : Site) (through : List Key) : Shapes V → Bool
    | .nil => true
    | .cons arm rest =>
        Shape.noNestedAttempt target through arm && Shapes.noNestedAttempt target through rest
end

end Zkc.Core
