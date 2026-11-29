module

public import Zkc.Core.Meaning.Program
public import Zkc.Core.Projection.Sound

@[expose] public section

/-!
The projection theorem for every definition of a program: the program of every role of every
protocol is a projection of the protocol's process with the marks of its attempts
(`projectionMarked`), and so of the protocol as written (`projection`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- What a role holds of the inputs of a definition, bound to their names, is what it holds of
their values, bound to the same names. -/
theorem restrict_inputs (r : Role) {items : List (LTy V)} (inputs : Names items)
    (vs : HList (LVal M) items) :
    restrict M r (Env.empty.extend inputs vs) = Env.empty.extend inputs (hideAll M r vs) := by
  rw [restrict_extend, restrict_empty]

/-- A role at or above a protocol's roles does nothing while it runs. -/
theorem Defs.quiet : ∀ {hs : Headers V} (defs : Defs V hs), TableQuiet M (Defs.mTable M defs)
  | _, .nil => fun _ p => nomatch p
  | _, .fn _ _ _ _ rest _ => Defs.quiet rest
  | _, .protocol hdr inputs body ok rest => fun _ p j path ins out => by
      cases p with
      | head =>
          exact Zkc.Core.quiet M (Defs.fnTable M rest) (Defs.mTable M rest) (r := j)
            (parts := List.range hdr.roles)
            (fun m => absurd out (Nat.not_le.mpr (List.mem_range.mp m)))
            (Defs.quiet rest) body path (Env.empty.extend inputs ins) ok.within
      | tail p => exact Defs.quiet rest _ p j path ins out

/-- The program of every role of every protocol is a projection of the protocol. -/
theorem Defs.sound : ∀ {hs : Headers V} (defs : Defs V hs),
    TableSound M (Defs.mTable M defs) (Defs.rTable M defs)
  | _, .nil => fun _ p => nomatch p
  | _, .fn _ _ _ _ rest _ => Defs.sound rest
  | _, .protocol _ inputs body ok rest => fun _ p j path ins => by
      cases p with
      | head =>
          have hs' := project_sound M (Defs.fnTable M rest) (Defs.mTable M rest) j
            (Defs.rTable M rest) (Defs.sound rest) (Defs.quiet M rest)
            body path (Env.empty.extend inputs ins) ok.enclosed
          rw [restrict_inputs] at hs'
          exact hs'
      | tail p => exact Defs.sound rest _ p j path ins

unseal roleMeaning protocolMarked in
/-- **Every role program is a projection of its protocol's process with marks**, on parts of
one input: the owner of an attempt begins it with the protocol at every number. -/
theorem projectionMarked (p : Typed V) {hdr : ProtocolHeader V}
    (x : Member p.headers.protocols hdr) (r : Role) (path : List Frame)
    (ins : HList (LVal M) hdr.ins) :
    MProj M r (fun out mine => mine = hideAll M r out) (protocolMarked M p x path ins)
      (roleMeaning M p x r path (hideAll M r ins)) :=
  Defs.sound M p.defs _ x r path ins

/-- Every role program is a projection of its protocol, on parts of one input: the projection
with marks, every mark resolved as the protocol as written does. -/
theorem projection (p : Typed V) {hdr : ProtocolHeader V} (x : Member p.headers.protocols hdr)
    (r : Role) (path : List Frame) (ins : HList (LVal M) hdr.ins) :
    Proj M r (fun out mine => mine = hideAll M r out.1)
      (protocolMeaning M p x path ins) (roleMeaning M p x r path (hideAll M r ins)) :=
  Proj.of_map_left M _ (protocolMarked_plain M p x path ins ▸
    (projectionMarked M p x r path ins).plain M)

end

end Zkc.Core
