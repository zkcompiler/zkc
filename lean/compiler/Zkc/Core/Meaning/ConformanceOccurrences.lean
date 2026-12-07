module

public import Zkc.Core.Meaning.ConformanceRole
public import Zkc.Core.Process.Each
public import Zkc.Core.Program.OccurrenceLemmas

@[expose] public section

/-!
A role's meaning asks at occurrences of the program.

The conformance of a role's process to its protocol's shape names the occurrence of each of
its effects: the path that the meaning was given, under the frames of the applications and of
the blocks that it is in. So from a path of frames of a program, every effect of the meaning
of a role of a typed protocol is at an occurrence of a program, whatever the replies
(`roleMeaning_atProgram`, from any such path). A line of a scheme tells what it adds from what the role does by
this: what a line adds is at an occurrence under the line's frame, which is no frame of a
program.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V}

/-- **Every effect of a role's process is at an occurrence of a program**, on every path,
whatever the replies. -/
abbrev Program.AtProgram {A : Type} (p : Program M A) : Prop :=
  p.Each (fun _ _ => True) (fun op => (ROp.occurrence M op).OfProgram) (fun _ => True)
    (fun _ => True)

/-- A path of frames of a program with one more such frame. -/
theorem Frame.allOfProgram_snoc {path : List Frame} (root : Frame.AllOfProgram path)
    {frame : Frame} (made : frame.ofProgram = true) : Frame.AllOfProgram (path ++ [frame]) := by
  intro f here
  rcases List.mem_append.mp here with early | last
  · exact root f early
  · cases List.mem_singleton.mp last
    exact made

/-- Iterations of a body, each of which has a property where what follows it has, have the
property where what follows them has. -/
theorem Shape.Iterations.elim {A : Type}
    {body : List Frame → (Program M A → Prop) → Program M A → Prop} {key : Key}
    {path : List Frame} {Q : Program M A → Prop}
    (each : ∀ (i : Nat) (K : Program M A → Prop) (q : Program M A), (∀ q', K q' → Q q') →
      body (path ++ [.iteration key i]) K q → Q q) :
    ∀ (n i : Nat) (K : Program M A → Prop) (q : Program M A), (∀ q', K q' → Q q') →
      Shape.Iterations M body key path n i K q → Q q
  | 0, _, _, q, after, done => after q done
  | n + 1, i, K, q, after, stepped =>
      each i _ q (fun q' later => Shape.Iterations.elim each n (i + 1) K q' after later) stepped

mutual
  /-- **A process that conforms to a shape from a path of frames of a program asks at
  occurrences of a program**, where what follows it does. -/
  theorem Shape.Conforms.atProgram {fnStop : Stop → Prop} {A : Type} :
      ∀ (s : Shape V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A), Frame.AllOfProgram path →
        (∀ q, K q → q.AtProgram) → Shape.Conforms M fnStop s j ren path K p → p.AtProgram
    | .nil, _, _, _, _, _, _, after, h => by
        rw [Shape.Conforms] at h
        rcases h with ⟨why, rfl, _⟩ | kept
        · trivial
        · exact after _ kept
    | .event key (.flow kind giver getters) _ τ rest, j, ren, path, K, p, root, after, h => by
        rw [Shape.Conforms] at h
        split at h
        · rcases h with ⟨why, rfl, _⟩ | ⟨x, k, rfl, later⟩
          · trivial
          · exact ⟨root, fun u _ =>
              Shape.Conforms.atProgram rest j ren path K (k u) root after (later u)⟩
        · split at h
          · rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, later⟩
            · trivial
            · exact ⟨root, fun x _ =>
                Shape.Conforms.atProgram rest j ren path K (k x) root after (later x)⟩
          · exact Shape.Conforms.atProgram rest j ren path K p root after h
    | .event key (.given kind owner hearers) _ τ rest, j, ren, path, K, p, root, after, h => by
        rw [Shape.Conforms] at h
        split at h
        · rcases h with ⟨why, rfl, _⟩ | ⟨ins, payload, k, rfl, later⟩
          · trivial
          · exact ⟨root, fun x _ =>
              Shape.Conforms.atProgram rest j ren path K (k x) root after (later x)⟩
        · split at h
          · rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, later⟩
            · trivial
            · exact ⟨root, fun x _ =>
                Shape.Conforms.atProgram rest j ren path K (k x) root after (later x)⟩
          · exact Shape.Conforms.atProgram rest j ren path K p root after h
    | .choice _ ps arms rest, j, ren, path, K, p, root, after, h => by
        rw [Shape.Conforms] at h
        split at h
        · exact Shapes.Conforms.atProgram arms j ren path _ p root
            (fun q kept => Shape.Conforms.atProgram rest j ren path K q root after kept) h
        · exact Shape.Conforms.atProgram rest j ren path K p root after h
    | .loop key ps body rest, j, ren, path, K, p, root, after, h => by
        rw [Shape.Conforms] at h
        split at h
        · obtain ⟨n, iterated⟩ := h
          exact Shape.Iterations.elim
            (fun i K' q afterK stepped =>
              Shape.Conforms.atProgram body j ren (path ++ [.iteration key i]) K' q
                (Frame.allOfProgram_snoc root rfl) afterK stepped)
            n 0 _ p
            (fun q kept => Shape.Conforms.atProgram rest j ren path K q root after kept)
            iterated
        · exact Shape.Conforms.atProgram rest j ren path K p root after h
    | .apply key _ roles inner rest, j, ren, path, K, p, root, after, h => by
        rw [Shape.Conforms] at h
        exact Shape.Conforms.atProgram inner _ _ (path ++ [.application key]) _ p
          (Frame.allOfProgram_snoc root rfl)
          (fun q kept => Shape.Conforms.atProgram rest j ren path K q root after kept) h
    | .block key number body rest, j, ren, path, K, p, root, after, h => by
        rw [Shape.Conforms] at h
        exact Shape.Conforms.atProgram body j ren (path ++ [.iteration key number]) _ p
          (Frame.allOfProgram_snoc root rfl)
          (fun q kept => Shape.Conforms.atProgram rest j ren path K q root after kept) h
    | .guard key who why rest, j, ren, path, K, p, root, after, h => by
        rw [Shape.Conforms] at h
        split at h
        · rcases h with rfl | kept
          · trivial
          · exact Shape.Conforms.atProgram rest j ren path K p root after kept
        · exact Shape.Conforms.atProgram rest j ren path K p root after h
    | .attempt key w body rest, j, ren, path, K, p, root, after, h => by
        rw [Shape.Conforms] at h
        split at h
        · rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, later⟩
          · trivial
          · exact ⟨root, fun n _ =>
              Shape.Conforms.atProgram body j ren path _ (k n) root
                (fun q settled => by
                  obtain ⟨k', rfl, more⟩ := settled
                  exact ⟨root, fun u _ =>
                    Shape.Conforms.atProgram rest j ren path K (k' u) root after (more u)⟩)
                (later n)⟩
        · exact Shape.Conforms.atProgram body j ren path _ p root
            (fun q kept => Shape.Conforms.atProgram rest j ren path K q root after kept) h
  theorem Shapes.Conforms.atProgram {fnStop : Stop → Prop} {A : Type} :
      ∀ (arms : Shapes V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A), Frame.AllOfProgram path →
        (∀ q, K q → q.AtProgram) → Shapes.Conforms M fnStop arms j ren path K p → p.AtProgram
    | .nil, _, _, _, _, _, _, _, h => by
        rw [Shapes.Conforms] at h
        obtain ⟨why, rfl, _⟩ := h
        trivial
    | .cons arm rest, j, ren, path, K, p, root, after, h => by
        rw [Shapes.Conforms] at h
        rcases h with here | later
        · exact Shape.Conforms.atProgram arm j ren path K p root after here
        · exact Shapes.Conforms.atProgram rest j ren path K p root after later
end

/-- **The meaning of a role of a typed protocol asks at occurrences of a program**, whatever
the replies, from a path of frames of a program: from the role's conformance to the protocol's
shape. -/
theorem roleMeaning_atProgram (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (r : Role) (path : List Frame)
    (root : Frame.AllOfProgram path) (args : HList (RV M r) hdr.ins) :
    (roleMeaning M p callee r path args).AtProgram :=
  Shape.Conforms.atProgram hdr.shape r id path _ _ root
    (fun q returned => by
      obtain ⟨v, rfl⟩ := returned
      trivial)
    (roleMeaning_conforms p callee r path args (fun _ => True)
      (fun _ _ => Process.every_true _ _))

end

end Zkc.Core
