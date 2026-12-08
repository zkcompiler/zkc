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

/-- **An effect of a role is an event of a list**: at the event's site, of its class with the
role in its place (the giver or a getter of a flow, the owner or a hearer of a coin or a
request), of its type, and for what the role owns of its operand types. The marks of an attempt
are no events. -/
def ROp.OfEvents (who : Role) (events : List (ShapeEvent V)) : ROp M → Prop
  | .give kind getters at_ τ _ =>
      ∃ e ∈ events, e.site = at_.site ∧ e.cls = .flow kind who getters ∧ e.τ = τ
  | .get kind giver at_ τ =>
      ∃ e ∈ events, e.site = at_.site ∧ e.τ = τ ∧
        ∃ getters, e.cls = .flow kind giver getters ∧ who ∈ getters
  | .own kind hearers at_ ins _ τ =>
      ∃ e ∈ events, e.site = at_.site ∧ e.cls = .given kind who hearers ∧ e.ins = ins ∧ e.τ = τ
  | .hear kind owner at_ τ =>
      ∃ e ∈ events, e.site = at_.site ∧ e.τ = τ ∧
        ∃ hearers, e.cls = .given kind owner hearers ∧ who ∈ hearers
  | .begin _ => True
  | .settle _ => True

/-- Every effect of a role's process is at an occurrence of a program and is an event of a
list, whatever the replies. -/
abbrev Program.OfShape {A : Type} (who : Role) (events : List (ShapeEvent V)) (p : Program M A) :
    Prop :=
  p.Each (fun _ _ => True)
    (fun op => (ROp.occurrence M op).OfProgram ∧ ROp.OfEvents who events op) (fun _ => True)
    (fun _ => True)

mutual
  /-- **A process that conforms to a shape from a path of frames of a program asks at
  occurrences of a program, and each of its effects is an event of the shape**, where what
  follows it does: the role under its renaming is the event's, and the events are the shape's
  under the applications of the path. -/
  theorem Shape.Conforms.ofShape {fnStop : Stop → Prop} {A : Type} (who : Role)
      (all : List (ShapeEvent V)) :
      ∀ (s : Shape V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A), Frame.AllOfProgram path → ren j = who →
        (∀ e, e ∈ s.events (Frame.applications path) ren → e ∈ all) →
        (∀ q, K q → q.OfShape who all) → Shape.Conforms M fnStop s j ren path K p →
        p.OfShape who all
    | .nil, _, _, _, _, _, _, _, _, after, h => by
        rw [Shape.Conforms] at h
        rcases h with ⟨why, rfl, _⟩ | kept
        · trivial
        · exact after _ kept
    | .event key (.flow kind giver getters) ins τ rest, j, ren, path, K, p, root, role, sub,
        after, h => by
        have here : (⟨⟨Frame.applications path, key⟩, .flow kind (ren giver) (getters.map ren),
            ins, τ⟩ : ShapeEvent V) ∈ all :=
          sub _ (by simp only [Shape.events, EventClass.rename]; exact List.mem_cons_self)
        have later : ∀ e, e ∈ rest.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_cons_of_mem _ found)
        rw [Shape.Conforms] at h
        split at h
        · next gives =>
            rcases h with ⟨why, rfl, _⟩ | ⟨x, k, rfl, more⟩
            · trivial
            · exact ⟨⟨root, _, here, rfl, by rw [← role, gives], rfl⟩, fun u _ =>
                Shape.Conforms.ofShape who all rest j ren path K (k u) root role later after
                  (more u)⟩
        · split at h
          · next gets =>
              rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, more⟩
              · trivial
              · exact ⟨⟨root, _, here, rfl, rfl, _, rfl, role ▸ List.mem_map_of_mem gets⟩,
                  fun x _ =>
                    Shape.Conforms.ofShape who all rest j ren path K (k x) root role later after
                      (more x)⟩
          · exact Shape.Conforms.ofShape who all rest j ren path K p root role later after h
    | .event key (.given kind owner hearers) ins τ rest, j, ren, path, K, p, root, role, sub,
        after, h => by
        have here : (⟨⟨Frame.applications path, key⟩, .given kind (ren owner) (hearers.map ren),
            ins, τ⟩ : ShapeEvent V) ∈ all :=
          sub _ (by simp only [Shape.events, EventClass.rename]; exact List.mem_cons_self)
        have later : ∀ e, e ∈ rest.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_cons_of_mem _ found)
        rw [Shape.Conforms] at h
        split at h
        · next owns =>
            rcases h with ⟨why, rfl, _⟩ | ⟨payload, k, rfl, more⟩
            · trivial
            · exact ⟨⟨root, _, here, rfl, by rw [← role, owns], rfl, rfl⟩, fun x _ =>
                Shape.Conforms.ofShape who all rest j ren path K (k x) root role later after
                  (more x)⟩
        · split at h
          · next hears =>
              rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, more⟩
              · trivial
              · exact ⟨⟨root, _, here, rfl, rfl, _, rfl, role ▸ List.mem_map_of_mem hears⟩,
                  fun x _ =>
                    Shape.Conforms.ofShape who all rest j ren path K (k x) root role later after
                      (more x)⟩
          · exact Shape.Conforms.ofShape who all rest j ren path K p root role later after h
    | .choice _ ps arms rest, j, ren, path, K, p, root, role, sub, after, h => by
        have first : ∀ e, e ∈ arms.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_append_left _ found)
        have later : ∀ e, e ∈ rest.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_append_right _ found)
        rw [Shape.Conforms] at h
        split at h
        · exact Shapes.Conforms.ofShape who all arms j ren path _ p root role first
            (fun q kept =>
              Shape.Conforms.ofShape who all rest j ren path K q root role later after kept) h
        · exact Shape.Conforms.ofShape who all rest j ren path K p root role later after h
    | .loop key ps body rest, j, ren, path, K, p, root, role, sub, after, h => by
        have first : ∀ e, e ∈ body.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_append_left _ found)
        have later : ∀ e, e ∈ rest.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_append_right _ found)
        rw [Shape.Conforms] at h
        split at h
        · obtain ⟨n, iterated⟩ := h
          exact Shape.Iterations.elim
            (fun i K' q afterK stepped =>
              Shape.Conforms.ofShape who all body j ren (path ++ [.iteration key i]) K' q
                (Frame.allOfProgram_snoc root rfl) role
                (by rw [Frame.applications_iteration]; exact first) afterK stepped)
            n 0 _ p
            (fun q kept =>
              Shape.Conforms.ofShape who all rest j ren path K q root role later after kept)
            iterated
        · exact Shape.Conforms.ofShape who all rest j ren path K p root role later after h
    | .apply key _ roles inner rest, j, ren, path, K, p, root, role, sub, after, h => by
        have first : ∀ e, e ∈ inner.events (Frame.applications path ++ [key])
            (fun x => ren ((RoleMap.ofRoles roles).to x)) → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_append_left _ found)
        have later : ∀ e, e ∈ rest.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_append_right _ found)
        rw [Shape.Conforms] at h
        exact Shape.Conforms.ofShape who all inner _ _ (path ++ [.application key]) _ p
          (Frame.allOfProgram_snoc root rfl)
          (by rw [(RoleMap.ofRoles roles).right]; exact role)
          (by rw [Frame.applications_application]; exact first)
          (fun q kept =>
            Shape.Conforms.ofShape who all rest j ren path K q root role later after kept) h
    | .block key number body rest, j, ren, path, K, p, root, role, sub, after, h => by
        have first : ∀ e, e ∈ body.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_append_left _ found)
        have later : ∀ e, e ∈ rest.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_append_right _ found)
        rw [Shape.Conforms] at h
        exact Shape.Conforms.ofShape who all body j ren (path ++ [.iteration key number]) _ p
          (Frame.allOfProgram_snoc root rfl) role
          (by rw [Frame.applications_iteration]; exact first)
          (fun q kept =>
            Shape.Conforms.ofShape who all rest j ren path K q root role later after kept) h
    | .guard key guards why rest, j, ren, path, K, p, root, role, sub, after, h => by
        have later : ∀ e, e ∈ rest.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact found)
        rw [Shape.Conforms] at h
        split at h
        · rcases h with rfl | kept
          · trivial
          · exact Shape.Conforms.ofShape who all rest j ren path K p root role later after kept
        · exact Shape.Conforms.ofShape who all rest j ren path K p root role later after h
    | .attempt key w body rest, j, ren, path, K, p, root, role, sub, after, h => by
        have first : ∀ e, e ∈ body.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_append_left _ found)
        have later : ∀ e, e ∈ rest.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shape.events]; exact List.mem_append_right _ found)
        rw [Shape.Conforms] at h
        split at h
        · rcases h with ⟨why, rfl, _⟩ | ⟨k, rfl, more⟩
          · trivial
          · exact ⟨⟨root, trivial⟩, fun n _ =>
              Shape.Conforms.ofShape who all body j ren path _ (k n) root role first
                (fun q settled => by
                  obtain ⟨k', rfl, last⟩ := settled
                  exact ⟨⟨root, trivial⟩, fun u _ =>
                    Shape.Conforms.ofShape who all rest j ren path K (k' u) root role later
                      after (last u)⟩)
                (more n)⟩
        · exact Shape.Conforms.ofShape who all body j ren path _ p root role first
            (fun q kept =>
              Shape.Conforms.ofShape who all rest j ren path K q root role later after kept) h
  theorem Shapes.Conforms.ofShape {fnStop : Stop → Prop} {A : Type} (who : Role)
      (all : List (ShapeEvent V)) :
      ∀ (arms : Shapes V) (j : Role) (ren : Role → Role) (path : List Frame)
        (K : Program M A → Prop) (p : Program M A), Frame.AllOfProgram path → ren j = who →
        (∀ e, e ∈ arms.events (Frame.applications path) ren → e ∈ all) →
        (∀ q, K q → q.OfShape who all) → Shapes.Conforms M fnStop arms j ren path K p →
        p.OfShape who all
    | .nil, _, _, _, _, _, _, _, _, _, h => by
        rw [Shapes.Conforms] at h
        obtain ⟨why, rfl, _⟩ := h
        trivial
    | .cons arm rest, j, ren, path, K, p, root, role, sub, after, h => by
        have first : ∀ e, e ∈ arm.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shapes.events]; exact List.mem_append_left _ found)
        have later : ∀ e, e ∈ rest.events (Frame.applications path) ren → e ∈ all :=
          fun e found => sub e (by simp only [Shapes.events]; exact List.mem_append_right _ found)
        rw [Shapes.Conforms] at h
        rcases h with here | there
        · exact Shape.Conforms.ofShape who all arm j ren path K p root role first after here
        · exact Shapes.Conforms.ofShape who all rest j ren path K p root role later after there
end

/-- **Every effect of a role of a typed protocol is at an occurrence of a program and is an
event of the protocol's shape**, whatever the replies, from a path of frames of a program:
from the role's conformance to the shape. A request that the role owns has the event's
operand types and result type. -/
theorem roleMeaning_ofShape (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (r : Role) (path : List Frame)
    (root : Frame.AllOfProgram path) (args : HList (RV M r) hdr.ins) :
    (roleMeaning M p callee r path args).OfShape r
      (hdr.shape.events (Frame.applications path) id) :=
  Shape.Conforms.ofShape r _ hdr.shape r id path _ _ root rfl (fun _ found => found)
    (fun q returned => by
      obtain ⟨v, rfl⟩ := returned
      trivial)
    (roleMeaning_conforms p callee r path args (fun _ => True)
      (fun _ _ => Process.every_true _ _))

/-- **The meaning of a role of a typed protocol asks at occurrences of a program**, whatever
the replies, from a path of frames of a program. -/
theorem roleMeaning_atProgram (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (r : Role) (path : List Frame)
    (root : Frame.AllOfProgram path) (args : HList (RV M r) hdr.ins) :
    (roleMeaning M p callee r path args).AtProgram :=
  Process.Each.mono (fun _ _ ok => ok) (fun _ both => both.1) (fun _ ok => ok) (fun _ ok => ok)
    (roleMeaning_ofShape p callee r path root args)

end

end Zkc.Core
