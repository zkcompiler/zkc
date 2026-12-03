module

public import Zkc.Core.Projection.Channels
public import Zkc.Core.Meaning.Program
import Zkc.Core.Program.ListsLemmas

@[expose] public section

/-!
Every stop of a typed protocol names a role of the protocol.

A typed protocol with its marks stops in a computation, which has a role, in a guard, which
those who perform it hold, or in a protocol that it applies, whose roles are roles of the
caller: every stop names at least one role, and only roles of the protocol
(`protocolMarked_blames`). This is what a line that blames a role needs of the process under
it (`Channel.Blames.run`): a typed protocol under such lines stops naming a role.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- Every stop of a process with marks names a role of `roles`. -/
abbrev Marked.Blames {A : Type} (roles : List Role) (p : Marked M A) : Prop :=
  p.Each (fun _ _ => True) (fun _ => True) (fun _ => True) (Blame roles)

private theorem mapMarked_blames {A : Type} (ρ : Role → Role) {parts into : List Role}
    (renamed : ∀ r ∈ parts, ρ r ∈ into) :
    ∀ (p : Marked M A), Marked.Blames M parts p → Marked.Blames M into (mapMarked M ρ p)
  | .done _, _ => trivial
  | .halt (_, _), ⟨named, within⟩ =>
      ⟨fun empty => named (List.map_eq_nil_iff.mp empty), fun r mem => by
        obtain ⟨r0, m0, rfl⟩ := List.mem_map.mp mem
        exact renamed r0 (within r0 m0)⟩
  | .call (.event (.flow ..)) k, ⟨_, later⟩ =>
      ⟨trivial, fun v _ => mapMarked_blames ρ renamed (k v) (later v trivial)⟩
  | .call (.event (.given ..)) k, ⟨_, later⟩ =>
      ⟨trivial, fun v _ => mapMarked_blames ρ renamed (k v) (later v trivial)⟩
  | .call (.begin ..) k, ⟨_, later⟩ =>
      ⟨trivial, fun v _ => mapMarked_blames ρ renamed (k v) (later v trivial)⟩
  | .call (.settle ..) k, ⟨_, later⟩ =>
      ⟨trivial, fun v _ => mapMarked_blames ρ renamed (k v) (later v trivial)⟩

private theorem markBegin_blames {roles : List Role} (w : Holders) (at_ : Occurrence) :
    Marked.Blames M roles (markBegin M w at_) := by
  unfold markBegin
  split
  · exact ⟨trivial, fun _ _ => trivial⟩
  · trivial

private theorem markEnd_blames {roles : List Role} (w : Holders) (at_ : Occurrence) :
    Marked.Blames M roles (markEnd M w at_) := by
  unfold markEnd
  split
  · exact ⟨trivial, fun _ _ => trivial⟩
  · trivial

private theorem term_marked_blames {hs : Headers V}
    (fns : FnTable M hs.fns) (mTable : MTable M hs.protocols)
    (callees : ∀ hdr (callee : Member hs.protocols hdr) (path : List Frame)
      (args : HList (LVal M) hdr.ins),
      Marked.Blames M (List.range hdr.roles) (mTable hdr callee path args)) :
    ∀ {parts : List Role} {Γ outs} (t : Term (protocolDialect V hs) Γ outs), Within parts t →
      ∀ (path : List Frame) (env : Env (LVal M) Γ),
        Marked.Blames M parts (t.denote (markedSem M fns mTable) path env)
  | _, _, _, .ret _, _, _, _ => trivial
  | parts, _, _, .op key o args results rest, w, path, env => by
      rw [Term.denote_op]
      refine Process.Each.bind (onDone := fun _ => True) ?_ fun ys _ =>
        term_marked_blames fns mTable callees rest w.2 path _
      cases o with
      | compute R op operands types held acts =>
          show Marked.Blames M parts
            ((liftLocal (fun why => (R, why))
              (localOp M fns op (computeArgs M types (env.all args)))).map (HList.located M R))
          cases localOp M fns op (computeArgs M types (env.all args)) with
          | done _ => trivial
          | halt _ => exact ⟨acts, w.1⟩
          | call op _ => cases op
      | narrow R among =>
          obtain ⟨x, rfl⟩ := HList.one args
          trivial
      | flow kind giver getters holds unique =>
          obtain ⟨x, rfl⟩ := HList.one args
          exact ⟨trivial, fun _ _ => trivial⟩
      | given kind owner hearers operands τ typed held unique =>
          exact ⟨trivial, fun _ _ => trivial⟩
      | @apply hdr callee peers distinct covers operands fits =>
          exact Process.Each.map _ (mapMarked_blames M _ (fun r mem => by
            have below : r < peers.length := covers.symm ▸ List.mem_range.mp mem
            rw [RoleMap.ofRoles_to peers distinct r below]
            exact w.1 _ (List.getElem_mem below)) _ (callees hdr callee _ _))
  | parts, _, _, .guard key ps c ok why rest, w, path, env => by
      rw [Term.denote_guard]
      cases (markedSem M fns mTable).holds ok (env.get c)
      · exact ⟨ok.2.2, w.1⟩
      · exact term_marked_blames fns mTable callees rest w.2 path env
  | parts, _, _, .choose key ps c ok gives onTrue onFalse results rest, w, path, env => by
      rw [Term.denote_choose]
      refine Process.Each.bind (onDone := fun _ => True) ?_ fun out _ =>
        term_marked_blames fns mTable callees rest w.2.2.2 path _
      cases (markedSem M fns mTable).holds ok (env.get c)
      · exact term_marked_blames fns mTable callees onFalse w.2.2.1 path env
      · exact term_marked_blames fns mTable callees onTrue w.2.1 path env
  | parts, _, _, .cases key ps x ok gives arms results rest, w, path, env => by
      rw [Term.denote_cases]
      exact Process.Each.bind (onDone := fun _ => True)
        (arms_marked_blames fns mTable callees arms w.2.1 path env _) fun out _ =>
        term_marked_blames fns mTable callees rest w.2.2 path _
  | parts, _, _, .loop key ps times ok carried inputs body results rest, w, path, env => by
      rw [Term.denote_loop]
      refine Process.Each.bind (onDone := fun _ => True) ?_ fun out _ =>
        term_marked_blames fns mTable callees rest w.2.2 path _
      refine Process.Each.iterate (inv := fun _ => True) (fun i state _ => ?_) _ 0 _ trivial
      simp only [Semantics.loopStep]
      exact Process.Each.bind (onDone := fun _ => True)
        (term_marked_blames fns mTable callees body w.2.1 _ _) fun _ _ => trivial
  | parts, _, _, .block key number body results rest, w, path, env => by
      rw [Term.denote_block]
      exact Process.Each.bind (onDone := fun _ => True)
        (term_marked_blames fns mTable callees body w.1 _ env) fun out _ =>
        term_marked_blames fns mTable callees rest w.2 path _
  | parts, _, _, .attempt key ps ok inputs body results rest, w, path, env => by
      rw [Term.denote_attempt]
      refine Process.Each.bind (onDone := fun _ => True) (markBegin_blames M _ _) fun n _ => ?_
      refine Process.Each.bind (onDone := fun _ => True)
        (term_marked_blames fns mTable callees body w.2.1 path _) fun out _ => ?_
      exact Process.Each.bind (onDone := fun _ => True) (markEnd_blames M _ _) fun _ _ =>
        term_marked_blames fns mTable callees rest w.2.2 path _
where
  arms_marked_blames {hs : Headers V}
      (fns : FnTable M hs.fns) (mTable : MTable M hs.protocols)
      (callees : ∀ hdr (callee : Member hs.protocols hdr) (path : List Frame)
        (args : HList (LVal M) hdr.ins),
        Marked.Blames M (List.range hdr.roles) (mTable hdr callee path args)) :
      ∀ {parts : List Role} {Γ mid payloads} (arms : Arms (protocolDialect V hs) Γ mid payloads),
        WithinArms parts arms → ∀ (path : List Frame) (env : Env (LVal M) Γ)
          (p : Pick (LVal M) payloads),
          Marked.Blames M parts (arms.denote (markedSem M fns mTable) path env p)
    | _, _, _, _, .nil, _, _, _, p => nomatch p
    | _, _, _, _, .cons inputs arm _, w, path, env, .here v =>
        term_marked_blames fns mTable callees arm w.1 path _
    | _, _, _, _, .cons _ _ rest, w, path, env, .there p =>
        arms_marked_blames fns mTable callees rest w.2 path env p

private theorem defs_mTable_blames :
    ∀ {hs : Headers V} (defs : Defs V hs) (hdr : ProtocolHeader V)
      (callee : Member hs.protocols hdr) (path : List Frame) (args : HList (LVal M) hdr.ins),
      Marked.Blames M (List.range hdr.roles) (Defs.mTable M defs hdr callee path args)
  | _, .nil, _, p, _, _ => nomatch p
  | _, .fn _ _ _ _ rest _, hdr, callee, path, args => defs_mTable_blames rest hdr callee path args
  | _, .protocol hdr inputs body ok rest, _, callee, path, args => by
      cases callee with
      | head =>
          exact term_marked_blames M (Defs.fnTable M rest) (Defs.mTable M rest)
            (defs_mTable_blames rest) body ok.within path (Env.empty.extend inputs args)
      | tail callee => exact defs_mTable_blames rest _ callee path args

unseal protocolMarked in
/-- **Every stop of a typed protocol names a role of the protocol**: at least one role, and
only roles of the header. A computation has a role, a guard is of those who perform it, and a
callee's roles are roles of its caller. -/
theorem protocolMarked_blames (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (args : HList (LVal M) hdr.ins) :
    Marked.Blames M (List.range hdr.roles) (protocolMarked M p callee path args) :=
  defs_mTable_blames M p.defs hdr callee path args

end

end Zkc.Core
