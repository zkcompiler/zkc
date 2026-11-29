module

public import Zkc.Core.Projection.Theorem
public import Zkc.Core.Projection.SoundMarked

@[expose] public section

/-!
The projection theorem with marks, for every definition of a program.

`protocolMarked` is a protocol's process with the marks of its attempts: the fold of its body
under `markedSem`, over the marked processes of the definitions before it. The program of
every role is a projection of it (`projectionMarked`), and resolved as the protocol as written
does it is `protocolMeaning` without the record (`protocolMarked_plain`). So the projection
theorem of `Projection/Theorem.lean`, at the number `0`, is this one resolved.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- The marked process of each protocol of a program. -/
def Defs.mTable : {hs : Headers V} → Defs V hs → MTable M hs.protocols
  | _, .nil => fun _ p => nomatch p
  | _, .fn (hs := hs) _ _ _ _ rest _ => Defs.mTable (hs := hs) rest
  | _, .protocol _ inputs body _ rest => fun hdr' p path ins =>
      match hdr', p, ins with
      | _, .head, ins =>
          body.denote (markedSem M (Defs.fnTable M rest) (Defs.mTable rest)) path
            (Env.empty.extend inputs ins)
      | _, .tail p, ins => Defs.mTable rest _ p path ins

/-- A protocol, with the marks of its attempts: one process of all its roles, which returns its
results. -/
def protocolMarked (p : Typed V) {hdr : ProtocolHeader V} (x : Member p.headers.protocols hdr)
    (path : List Frame) (ins : HList (LVal M) hdr.ins) : Marked M (HList (LVal M) hdr.outs) :=
  Defs.mTable M p.defs _ x path ins

/-- A role at or above a protocol's roles does nothing while it runs. -/
theorem Defs.markedQuiet : ∀ {hs : Headers V} (defs : Defs V hs),
    MTableQuiet M (Defs.mTable M defs)
  | _, .nil => fun _ p => nomatch p
  | _, .fn _ _ _ _ rest _ => Defs.markedQuiet rest
  | _, .protocol hdr inputs body ok rest => fun _ p j path ins out => by
      cases p with
      | head =>
          exact marked_quiet M (Defs.fnTable M rest) (Defs.mTable M rest) (r := j)
            (parts := List.range hdr.roles)
            (fun m => absurd out (Nat.not_le.mpr (List.mem_range.mp m)))
            (Defs.markedQuiet rest) body path (Env.empty.extend inputs ins) ok.within
      | tail p => exact Defs.markedQuiet rest _ p j path ins out

/-- The program of every role of every protocol is a projection of the protocol's marked
process. -/
theorem Defs.markedSound : ∀ {hs : Headers V} (defs : Defs V hs),
    MTableSound M (Defs.mTable M defs) (Defs.rTable M defs)
  | _, .nil => fun _ p => nomatch p
  | _, .fn _ _ _ _ rest _ => Defs.markedSound rest
  | _, .protocol _ inputs body ok rest => fun _ p j path ins => by
      cases p with
      | head =>
          have hs' := marked_project_sound M (Defs.fnTable M rest) (Defs.mTable M rest) j
            (Defs.rTable M rest) (Defs.markedSound rest) (Defs.markedQuiet M rest)
            body path (Env.empty.extend inputs ins) ok.enclosed
          rw [restrict_inputs] at hs'
          exact hs'
      | tail p => exact Defs.markedSound rest _ p j path ins

/-- Each marked process of a program, resolved as written, is the protocol's process without
its record. -/
theorem Defs.tablePlain : ∀ {hs : Headers V} (defs : Defs V hs),
    TablePlain M (Defs.mTable M defs) (Defs.gTable M defs)
  | _, .nil => fun _ p => nomatch p
  | _, .fn _ _ _ _ rest _ => Defs.tablePlain rest
  | _, .protocol _ inputs body ok rest => fun _ p path ins => by
      cases p with
      | head =>
          show Marked.plain M (body.denote (markedSem M (Defs.fnTable M rest)
              (Defs.mTable M rest)) path (Env.empty.extend inputs ins)) =
            ((Term.observe M (Defs.fnTable M rest) (Defs.gTable M rest) body path
              (Env.empty.extend inputs ins)).map _).map Prod.fst
          rw [Term.plain_denote M (Defs.fnTable M rest) (Defs.tablePlain rest), Process.map_map,
            ← Term.observe_fst]
      | tail p => exact Defs.tablePlain rest _ p path ins

unseal roleMeaning in
/-- **Every role program is a projection of its protocol's marked process**, on parts of one
input: the owner of an attempt begins it with the protocol at every number. -/
theorem projectionMarked (p : Typed V) {hdr : ProtocolHeader V}
    (x : Member p.headers.protocols hdr) (r : Role) (path : List Frame)
    (ins : HList (LVal M) hdr.ins) :
    MProj M r (fun out mine => mine = hideAll M r out) (protocolMarked M p x path ins)
      (roleMeaning M p x r path (hideAll M r ins)) :=
  Defs.markedSound M p.defs _ x r path ins

unseal protocolMeaning in
/-- **Resolved as the protocol as written does, the marked process is the protocol's meaning**
without the record of its run. -/
theorem protocolMarked_plain (p : Typed V) {hdr : ProtocolHeader V}
    (x : Member p.headers.protocols hdr) (path : List Frame) (ins : HList (LVal M) hdr.ins) :
    Marked.plain M (protocolMarked M p x path ins) =
      (protocolMeaning M p x path ins).map Prod.fst :=
  Defs.tablePlain M p.defs _ x path ins

end

end Zkc.Core
