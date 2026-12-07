module

public import Zkc.Core.Program.Shape
public import Zkc.Core.Program.Located

@[expose] public section

/-!
The scopes of a shape that a scheme's declaration is checked against: the sites of its
attempts, whether the attempt at a site is reached at most once on a path and whether a role
alone owns it, the guards with the reason `abort` that are outside an attempt or outside a
given one.

An application is read by the role map of its roles (`RoleMap.ofRoles`), as the role's process
reads it.
-/

namespace Zkc.Core

mutual
  /-- The sites of the attempts of a shape, through its applications. -/
  def Shape.attemptSites {V : Vocabulary} (through : List Key) : Shape V → List Site
    | .nil => []
    | .event _ _ _ _ rest => Shape.attemptSites through rest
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
    | .event _ _ _ _ rest => Shape.atMostOnce target through rest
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
    | .event _ _ _ _ rest => Shape.ownsAt j target through rest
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
    | .event _ _ _ _ rest => Shape.abortsOutside through inside rest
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
    | .event _ _ _ _ rest => Shape.abortsOutsideTarget target through inside rest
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

end Zkc.Core
