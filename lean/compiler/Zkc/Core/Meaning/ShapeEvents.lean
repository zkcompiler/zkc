module

public import Zkc.Core.Meaning.Occurrences
public import Zkc.Core.Process.Each

@[expose] public section

/-!
The events of a protocol's meaning are events of its shape.

Every event of a typed protocol with its marks is an event of the header's shape, at its site,
with its class and its type (`protocolMarked_matchesShape`), whatever number a beginning is
answered with; resolved as written, so is every event of the protocol's meaning
(`protocolMeaning_matchesShape`). A fact of the meaning of a program, for every program.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-! ## The events of a shape -/

theorem list_getD_of_lt {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem eventClass_rename_comp (f g : Role → Role) (c : EventClass V) :
    (c.rename g).rename f = c.rename (fun j => f (g j)) := by
  cases c with
  | flow kind giver getters => simp [EventClass.rename, List.map_map, Function.comp_def]
  | given kind owner hearers => simp [EventClass.rename, List.map_map, Function.comp_def]

theorem eventClass_rename_id (c : EventClass V) : c.rename id = c := by
  cases c <;> simp [EventClass.rename]

mutual
  theorem shape_events_map (through : List Key) (rename : Role → Role) :
      ∀ (s : Shape V),
        s.events through rename =
          (s.events [] id).map fun e =>
            ⟨⟨through ++ e.site.through, e.site.key⟩, e.cls.rename rename, e.τ⟩
    | .nil => rfl
    | .event key cls τ rest => by
        simp only [Shape.events, List.map_cons, List.append_nil, eventClass_rename_id,
          shape_events_map through rename rest]
    | .choice _ _ arms rest => by
        simp only [Shape.events, List.map_append, shapes_events_map through rename arms,
          shape_events_map through rename rest]
    | .loop _ _ body rest => by
        simp only [Shape.events, List.map_append, shape_events_map through rename body,
          shape_events_map through rename rest]
    | .apply key _ roles inner rest => by
        simp only [Shape.events, List.map_append, List.nil_append, id_eq,
          shape_events_map (through ++ [key]) _ inner, shape_events_map [key] _ inner,
          shape_events_map through rename rest, List.map_map]
        congr 1
        apply List.map_congr_left
        intro e _
        simp only [Function.comp_def, List.append_assoc, eventClass_rename_comp]
    | .block _ _ body rest => by
        simp only [Shape.events, List.map_append, shape_events_map through rename body,
          shape_events_map through rename rest]
    | .guard _ _ _ rest => shape_events_map through rename rest
    | .attempt _ _ body rest => by
        simp only [Shape.events, List.map_append, shape_events_map through rename body,
          shape_events_map through rename rest]
  theorem shapes_events_map (through : List Key) (rename : Role → Role) :
      ∀ (ss : Shapes V),
        ss.events through rename =
          (ss.events [] id).map fun e =>
            ⟨⟨through ++ e.site.through, e.site.key⟩, e.cls.rename rename, e.τ⟩
    | .nil => rfl
    | .cons arm rest => by
        simp only [Shapes.events, List.map_append, shape_events_map through rename arm,
          shapes_events_map through rename rest]
end

def EventClass.AllIn (parts : List Role) : EventClass V → Prop
  | .flow _ giver getters => giver ∈ parts ∧ ∀ g ∈ getters, g ∈ parts
  | .given _ owner hearers => owner ∈ parts ∧ ∀ h ∈ hearers, h ∈ parts

theorem eventClass_rename_congr {parts : List Role} {f g : Role → Role}
    (h : ∀ j ∈ parts, f j = g j) : ∀ {c : EventClass V}, c.AllIn parts → c.rename f = c.rename g
  | .flow kind giver getters, ⟨hg, hgs⟩ => by
      simp only [EventClass.rename, h giver hg]
      congr 1
      exact List.map_congr_left fun x hx => h x (hgs x hx)
  | .given kind owner hearers, ⟨ho, hhs⟩ => by
      simp only [EventClass.rename, h owner ho]
      congr 1
      exact List.map_congr_left fun x hx => h x (hhs x hx)

theorem shape_events_within {hs : Headers V}
    (hProt : ∀ hdr ∈ hs.protocols, ∀ e ∈ hdr.shape.events [] id, e.cls.AllIn (List.range hdr.roles)) :
    ∀ {parts : List Role} {Γ outs} (t : Term (protocolDialect V hs) Γ outs),
      Within parts t → ∀ e ∈ (shapeOf t).events [] id, e.cls.AllIn parts
  | _, _, _, .ret _, _, e, he => nomatch he
  | parts, _, _, .op key o _ _ rest, w, e, he => by
      have hRest := shape_events_within hProt rest w.2
      cases o with
      | compute | narrow => exact hRest e he
      | flow kind giver getters =>
          simp only [shapeOf, ProtocolOp.shape, Shape.events, List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨w.1.1, by simpa [EventClass.rename] using w.1.2⟩
          · exact hRest e he
      | given kind owner hearers =>
          simp only [shapeOf, ProtocolOp.shape, Shape.events, List.mem_cons] at he
          rcases he with rfl | he
          · exact ⟨w.1.1, by simpa [EventClass.rename] using w.1.2⟩
          · exact hRest e he
      | @apply hdr callee roles distinct covers _ _ =>
          simp only [shapeOf, ProtocolOp.shape, Shape.events, List.mem_append] at he
          rcases he with he | he
          · rw [shape_events_map] at he
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
            have hall0 := hProt hdr (Member.mem callee) e0 he0
            have hMap : ∀ j ∈ List.range hdr.roles, roles.getD j j ∈ parts := by
              intro j hj
              have hlt : j < roles.length := covers.symm ▸ List.mem_range.mp hj
              rw [list_getD_of_lt roles j j hlt]
              exact w.1 _ (List.getElem_mem hlt)
            cases hcls : e0.cls with
            | flow kind giver getters =>
                rw [hcls] at hall0
                refine ⟨hMap giver hall0.1, fun x hx => ?_⟩
                obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
                exact hMap g (hall0.2 g hg)
            | given kind owner hearers =>
                rw [hcls] at hall0
                refine ⟨hMap owner hall0.1, fun x hx => ?_⟩
                obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
                exact hMap h (hall0.2 h hh)
          · exact hRest e he
  | parts, _, _, .guard _ _ _ _ _ rest, w, e, he =>
      shape_events_within hProt rest w.2 e he
  | parts, _, _, .choose _ _ _ _ _ onTrue onFalse _ rest, w, e, he => by
      simp only [shapeOf, Shape.events, Shapes.events, List.append_nil, List.mem_append] at he
      rcases he with (he | he) | he
      · exact shape_events_within hProt onTrue w.2.1 e he
      · exact shape_events_within hProt onFalse w.2.2.1 e he
      · exact shape_events_within hProt rest w.2.2.2 e he
  | parts, _, _, .cases _ _ _ _ _ arms _ rest, w, e, he => by
      simp only [shapeOf, Shape.events, List.mem_append] at he
      rcases he with he | he
      · exact arms_shape_events_within hProt arms w.2.1 e he
      · exact shape_events_within hProt rest w.2.2 e he
  | parts, _, _, .loop _ _ _ _ _ _ body _ rest, w, e, he => by
      simp only [shapeOf, Shape.events, List.mem_append] at he
      rcases he with he | he
      · exact shape_events_within hProt body w.2.1 e he
      · exact shape_events_within hProt rest w.2.2 e he
  | parts, _, _, .block _ _ body _ rest, w, e, he => by
      simp only [shapeOf, Shape.events, List.mem_append] at he
      rcases he with he | he
      · exact shape_events_within hProt body w.1 e he
      · exact shape_events_within hProt rest w.2 e he
  | parts, _, _, .attempt _ _ _ _ body _ rest, w, e, he => by
      simp only [shapeOf, Shape.events, List.mem_append] at he
      rcases he with he | he
      · exact shape_events_within hProt body w.2.1 e he
      · exact shape_events_within hProt rest w.2.2 e he
where
  arms_shape_events_within {hs : Headers V}
      (hProt : ∀ hdr ∈ hs.protocols, ∀ e ∈ hdr.shape.events [] id, e.cls.AllIn (List.range hdr.roles)) :
      ∀ {parts : List Role} {Γ mid payloads} (arms : Arms (protocolDialect V hs) Γ mid payloads),
        WithinArms parts arms → ∀ e ∈ (shapesOf arms).events [] id, e.cls.AllIn parts
    | _, _, _, _, .nil, _, e, he => nomatch he
    | parts, _, _, _, .cons _ arm rest, w, e, he => by
        simp only [shapesOf, Shapes.events, List.mem_append] at he
        rcases he with he | he
        · exact shape_events_within hProt arm w.1 e he
        · exact arms_shape_events_within hProt rest w.2 e he

/-! ## An event that matches -/

/-- A single protocol-level effect matches a `ShapeEvent`. -/
def GOp.MatchesShape (events : List (ShapeEvent V)) : GOp M → Prop
  | .flow kind giver getters at_ τ _ =>
      ∃ e ∈ events, e.site = at_.site ∧ e.τ = τ ∧ e.cls = .flow kind giver getters
  | .given kind owner hearers at_ _ _ τ =>
      ∃ e ∈ events, e.site = at_.site ∧ e.τ = τ ∧ e.cls = .given kind owner hearers

/-- Every effect emitted along a protocol process matches an event in `events`. -/
def Protocol.MatchesShape {A : Type} (events : List (ShapeEvent V)) : Protocol M A → Prop
  | .done _ => True
  | .halt _ => True
  | .call op k => GOp.MatchesShape M events op ∧ ∀ v, Protocol.MatchesShape events (k v)
theorem Protocol.matchesShape_of_map {A B : Type} {events : List (ShapeEvent V)} (g : A → B) :
    ∀ (p : Protocol M A), Protocol.MatchesShape M events (p.map g) →
      Protocol.MatchesShape M events p
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call _ k, ⟨here, later⟩ => ⟨here, fun v => Protocol.matchesShape_of_map g (k v) (later v)⟩

/-- An effect of a process with marks matches an event of a list where it is an event that
does; a mark of an attempt is no event. -/
def MarkedOp.MatchesShape (events : List (ShapeEvent V)) : MarkedOp M → Prop
  | .event op => GOp.MatchesShape M events op
  | .begin _ _ => True
  | .settle _ _ => True

/-- Every event along a process with marks matches an event in `events`, for every reply. -/
def Marked.MatchesShape {A : Type} (events : List (ShapeEvent V)) (p : Marked M A) : Prop :=
  p.Each (fun _ _ => True) (MarkedOp.MatchesShape M events) (fun _ => True) (fun _ => True)

theorem MarkedOp.matchesShape_mono {ev₁ ev₂ : List (ShapeEvent V)}
    (sub : ∀ e ∈ ev₁, e ∈ ev₂) :
    ∀ op : MarkedOp M, MarkedOp.MatchesShape M ev₁ op → MarkedOp.MatchesShape M ev₂ op
  | .event (.flow ..), ⟨e, inside, same⟩ => ⟨e, sub e inside, same⟩
  | .event (.given ..), ⟨e, inside, same⟩ => ⟨e, sub e inside, same⟩
  | .begin _ _, _ => trivial
  | .settle _ _, _ => trivial

theorem Marked.MatchesShape.mono {A : Type} {ev₁ ev₂ : List (ShapeEvent V)}
    (sub : ∀ e ∈ ev₁, e ∈ ev₂) {p : Marked M A} (h : Marked.MatchesShape M ev₁ p) :
    Marked.MatchesShape M ev₂ p :=
  Process.Each.mono (fun _ _ h => h) (MarkedOp.matchesShape_mono M sub) (fun _ h => h)
    (fun _ h => h) h

theorem Marked.MatchesShape.bind {A B : Type} {events : List (ShapeEvent V)} {p : Marked M A}
    {f : A → Marked M B} (first : Marked.MatchesShape M events p)
    (rest : ∀ a, Marked.MatchesShape M events (f a)) : Marked.MatchesShape M events (p.bind f) :=
  Process.Each.bind first fun a _ => rest a

theorem Marked.MatchesShape.map {A B : Type} {events : List (ShapeEvent V)} (g : A → B)
    {p : Marked M A} (h : Marked.MatchesShape M events p) :
    Marked.MatchesShape M events (p.map g) :=
  Process.Each.map g h

/-- Resolved as written, the events of a process with marks are the protocol's. -/
theorem Marked.plain_matchesShape {A : Type} {events : List (ShapeEvent V)} :
    ∀ (p : Marked M A), Marked.MatchesShape M events p →
      Protocol.MatchesShape M events (Marked.plain M p)
  | .done _, _ => trivial
  | .halt _, _ => trivial
  | .call (.event _) k, ⟨here, later⟩ =>
      ⟨here, fun v => Marked.plain_matchesShape (k v) (later v trivial)⟩
  | .call (.begin _ _) k, ⟨_, later⟩ => Marked.plain_matchesShape (k 0) (later 0 trivial)
  | .call (.settle _ _) k, ⟨_, later⟩ => Marked.plain_matchesShape (k ()) (later () trivial)

private theorem mapMarked_matchesShape {A : Type} (ρ : Role → Role)
    {ev₁ ev₂ : List (ShapeEvent V)}
    (mapped : ∀ e ∈ ev₁, ⟨e.site, e.cls.rename ρ, e.τ⟩ ∈ ev₂) :
    ∀ (p : Marked M A), Marked.MatchesShape M ev₁ p →
      Marked.MatchesShape M ev₂ (mapMarked M ρ p)
  | .done _, _ => trivial
  | .halt (_, _), _ => trivial
  | .call (.event (.flow ..)) k, ⟨⟨e, inside, atSite, ofType, ofClass⟩, later⟩ =>
      ⟨⟨⟨e.site, e.cls.rename ρ, e.τ⟩, mapped e inside, atSite, ofType,
          by simp [ofClass, EventClass.rename]⟩,
        fun v _ => mapMarked_matchesShape ρ mapped (k v) (later v trivial)⟩
  | .call (.event (.given ..)) k, ⟨⟨e, inside, atSite, ofType, ofClass⟩, later⟩ =>
      ⟨⟨⟨e.site, e.cls.rename ρ, e.τ⟩, mapped e inside, atSite, ofType,
          by simp [ofClass, EventClass.rename]⟩,
        fun v _ => mapMarked_matchesShape ρ mapped (k v) (later v trivial)⟩
  | .call (.begin ..) k, ⟨_, later⟩ =>
      ⟨trivial, fun v _ => mapMarked_matchesShape ρ mapped (k v) (later v trivial)⟩
  | .call (.settle ..) k, ⟨_, later⟩ =>
      ⟨trivial, fun v _ => mapMarked_matchesShape ρ mapped (k v) (later v trivial)⟩

theorem markBegin_matchesShape {events : List (ShapeEvent V)} (w : Holders)
    (at_ : Occurrence) : Marked.MatchesShape M events (markBegin M w at_) := by
  unfold markBegin
  split
  · exact ⟨trivial, fun _ _ => trivial⟩
  · trivial

theorem markEnd_matchesShape {events : List (ShapeEvent V)} (w : Holders) (at_ : Occurrence) :
    Marked.MatchesShape M events (markEnd M w at_) := by
  unfold markEnd
  split
  · exact ⟨trivial, fun _ _ => trivial⟩
  · trivial

/-! ## On the fold with marks -/

private theorem term_marked_matchesShape {hs : Headers V}
    (fns : FnTable M hs.fns) (mTable : MTable M hs.protocols)
    (hProt : ∀ hdr ∈ hs.protocols, ∀ e ∈ hdr.shape.events [] id,
      e.cls.AllIn (List.range hdr.roles))
    (hCallee : ∀ hdr (callee : Member hs.protocols hdr) (path : List Frame)
      (args : HList (LVal M) hdr.ins),
      Marked.MatchesShape M (hdr.shape.events (Frame.applications path) id)
        (mTable hdr callee path args)) :
    ∀ {Γ outs} (t : Term (protocolDialect V hs) Γ outs) (path : List Frame)
      (env : Env (LVal M) Γ),
      Marked.MatchesShape M ((shapeOf t).events (Frame.applications path) id)
        (t.denote (markedSem M fns mTable) path env)
  | _, _, .ret _, _, _ => trivial
  | _, _, .op key o args results rest, path, env => by
      have hRest := fun ys => term_marked_matchesShape fns mTable hProt hCallee rest path
        (env.extend results ys)
      rw [Term.denote_op]
      cases o with
      | compute R op operands types held acts =>
          refine Marked.MatchesShape.bind M ?_ fun ys => hRest ys
          show Marked.MatchesShape M _
            ((liftLocal (fun why => (R, why))
              (localOp M fns op (computeArgs M types (env.all args)))).map (HList.located M R))
          cases localOp M fns op (computeArgs M types (env.all args)) with
          | done _ => trivial
          | halt _ => trivial
          | call op _ => cases op
      | narrow R among =>
          obtain ⟨x, rfl⟩ := HList.one args
          exact hRest _
      | flow kind giver getters holds unique =>
          obtain ⟨x, rfl⟩ := HList.one args
          simp only [shapeOf, ProtocolOp.shape, Shape.events]
          refine ⟨⟨⟨⟨Frame.applications path, key⟩,
              (EventClass.flow kind giver getters).rename id, _⟩,
            List.mem_cons_self, rfl, rfl, eventClass_rename_id (.flow kind giver getters)⟩,
            fun _ _ => ?_⟩
          exact Marked.MatchesShape.mono M (fun e he => List.mem_cons_of_mem _ he) (hRest _)
      | given kind owner hearers operands τ typed held unique =>
          simp only [shapeOf, ProtocolOp.shape, Shape.events]
          refine ⟨⟨⟨⟨Frame.applications path, key⟩,
              (EventClass.given kind owner hearers).rename id, τ⟩,
            List.mem_cons_self, rfl, rfl, eventClass_rename_id (.given kind owner hearers)⟩,
            fun _ _ => ?_⟩
          exact Marked.MatchesShape.mono M (fun e he => List.mem_cons_of_mem _ he) (hRest _)
      | @apply hdr callee peers distinct covers operands fits =>
          let ρ := RoleMap.ofList peers distinct
          have hApp : Frame.applications (path ++ [.application key]) =
              Frame.applications path ++ [key] := by
            rw [Frame.applications_append]; rfl
          have hCall := hCallee hdr callee (path ++ [.application key])
            (unmapAll M ρ.to (fitAll M fits (env.all args)))
          rw [hApp] at hCall
          have hMap : ∀ e ∈ hdr.shape.events (Frame.applications path ++ [key]) id,
              ⟨e.site, e.cls.rename ρ.to, e.τ⟩ ∈
                ((shapeOf (.op key (.apply callee peers distinct covers _ fits) args results
                  rest)).events (Frame.applications path) id) := by
            intro e he
            simp only [shapeOf, ProtocolOp.shape, Shape.events, List.mem_append]
            left
            rw [shape_events_map] at he ⊢
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
            refine List.mem_map.mpr ⟨e0, he0, ?_⟩
            have hall := hProt hdr (Member.mem callee) e0 he0
            have hCong := eventClass_rename_congr (parts := List.range hdr.roles)
              (f := fun j => peers.getD j j) (g := ρ.to) (fun j hj => by
                have hlt : j < peers.length := covers.symm ▸ List.mem_range.mp hj
                rw [list_getD_of_lt peers j j hlt, RoleMap.ofList_to peers distinct j hlt]) hall
            simp only [eventClass_rename_id]
            exact congrArg (fun c => ShapeEvent.mk _ c e0.τ) hCong
          refine Marked.MatchesShape.bind M ?_ fun ys =>
            Marked.MatchesShape.mono M (fun e he => by
              simp only [shapeOf, ProtocolOp.shape, Shape.events, List.mem_append]
              exact .inr he) (hRest ys)
          exact Marked.MatchesShape.map M _ (mapMarked_matchesShape M ρ.to hMap _ hCall)
  | _, _, .guard key ps c ok why rest, path, env => by
      rw [Term.denote_guard]
      simp only [shapeOf, Shape.events]
      cases asBool M ok.1 (env.get c)
      · trivial
      · exact term_marked_matchesShape fns mTable hProt hCallee rest path env
  | _, _, .choose key ps c ok gives onTrue onFalse results rest, path, env => by
      rw [Term.denote_choose]
      simp only [shapeOf, Shape.events]
      refine Marked.MatchesShape.bind M ?_ fun out =>
        Marked.MatchesShape.mono M (fun e he => List.mem_append.mpr (.inr he))
          (term_marked_matchesShape fns mTable hProt hCallee rest path (env.extend results out))
      cases asBool M ok.1 (env.get c)
      · exact Marked.MatchesShape.mono M (fun e he => by
          simp only [Shapes.events, List.mem_append]; exact .inl (.inr (.inl he)))
          (term_marked_matchesShape fns mTable hProt hCallee onFalse path env)
      · exact Marked.MatchesShape.mono M (fun e he => by
          simp only [Shapes.events, List.mem_append]; exact .inl (.inl he))
          (term_marked_matchesShape fns mTable hProt hCallee onTrue path env)
  | _, _, .cases key ps s ok gives arms results rest, path, env => by
      rw [Term.denote_cases]
      simp only [shapeOf, Shape.events]
      exact Marked.MatchesShape.bind M
        (Marked.MatchesShape.mono M (fun e he => List.mem_append.mpr (.inl he))
          (arms_marked_matchesShape fns mTable hProt hCallee arms path env
            ((markedSem M fns mTable).pick ok (env.get s))))
        fun out => Marked.MatchesShape.mono M (fun e he => List.mem_append.mpr (.inr he))
          (term_marked_matchesShape fns mTable hProt hCallee rest path (env.extend results out))
  | _, _, .loop key ps times ok carried inputs body results rest, path, env => by
      rw [Term.denote_loop]
      simp only [shapeOf, Shape.events]
      refine Marked.MatchesShape.bind M ?_ fun out =>
        Marked.MatchesShape.mono M (fun e he => List.mem_append.mpr (.inr he))
          (term_marked_matchesShape fns mTable hProt hCallee rest path _)
      refine Process.Each.iterate (inv := fun _ => True) (fun i state _ => ?_) _ 0 _ trivial
      simp only [Semantics.loopStep]
      refine Marked.MatchesShape.bind M ?_ fun _ => trivial
      have hBody := term_marked_matchesShape fns mTable hProt hCallee body
        (path ++ [.iteration key i])
        (env.extend inputs (.cons ((markedSem M fns mTable).index ps i) state.1))
      have hApp : Frame.applications (path ++ [.iteration key i]) = Frame.applications path := by
        rw [Frame.applications_append]; simp [Frame.applications]
      rw [hApp] at hBody
      exact Marked.MatchesShape.mono M (fun e he => List.mem_append.mpr (.inl he)) hBody
  | _, _, .block key number body results rest, path, env => by
      rw [Term.denote_block]
      simp only [shapeOf, Shape.events]
      have hApp : Frame.applications (path ++ [.iteration key number]) =
          Frame.applications path := by
        rw [Frame.applications_append]; simp [Frame.applications]
      have hBody := term_marked_matchesShape fns mTable hProt hCallee body
        (path ++ [.iteration key number]) env
      rw [hApp] at hBody
      exact Marked.MatchesShape.bind M
        (Marked.MatchesShape.mono M (fun e he => List.mem_append.mpr (.inl he)) hBody)
        fun out => Marked.MatchesShape.mono M (fun e he => List.mem_append.mpr (.inr he))
          (term_marked_matchesShape fns mTable hProt hCallee rest path (env.extend results out))
  | _, _, .attempt key ps ok inputs body results rest, path, env => by
      rw [Term.denote_attempt]
      simp only [shapeOf, Shape.events]
      refine Marked.MatchesShape.bind M (markBegin_matchesShape M _ _) fun n => ?_
      refine Marked.MatchesShape.bind M
        (Marked.MatchesShape.mono M (fun e he => List.mem_append.mpr (.inl he))
          (term_marked_matchesShape fns mTable hProt hCallee body path
            (env.extend inputs (.cons n .nil)))) fun out => ?_
      exact Marked.MatchesShape.bind M (markEnd_matchesShape M _ _) fun _ =>
        Marked.MatchesShape.mono M (fun e he => List.mem_append.mpr (.inr he))
          (term_marked_matchesShape fns mTable hProt hCallee rest path (env.extend results out))
where
  arms_marked_matchesShape {hs : Headers V}
      (fns : FnTable M hs.fns) (mTable : MTable M hs.protocols)
      (hProt : ∀ hdr ∈ hs.protocols, ∀ e ∈ hdr.shape.events [] id,
        e.cls.AllIn (List.range hdr.roles))
      (hCallee : ∀ hdr (callee : Member hs.protocols hdr) (path : List Frame)
        (args : HList (LVal M) hdr.ins),
        Marked.MatchesShape M (hdr.shape.events (Frame.applications path) id)
          (mTable hdr callee path args)) :
      ∀ {Γ mid payloads} (arms : Arms (protocolDialect V hs) Γ mid payloads)
        (path : List Frame) (env : Env (LVal M) Γ) (p : Pick (LVal M) payloads),
        Marked.MatchesShape M ((shapesOf arms).events (Frame.applications path) id)
          (arms.denote (markedSem M fns mTable) path env p)
    | _, _, _, .nil, _, _, p => nomatch p
    | _, _, _, .cons inputs arm _, path, env, .here v =>
        Marked.MatchesShape.mono M (fun e he => by
          simp only [shapesOf, Shapes.events, List.mem_append]; exact .inl he)
          (term_marked_matchesShape fns mTable hProt hCallee arm path
            (env.extend inputs (.cons v .nil)))
    | _, _, _, .cons _ _ rest, path, env, .there p =>
        Marked.MatchesShape.mono M (fun e he => by
          simp only [shapesOf, Shapes.events, List.mem_append]; exact .inr he)
          (arms_marked_matchesShape fns mTable hProt hCallee rest path env p)

/-- The roles of every event of a header's shape are roles of the header. -/
theorem defs_shapes_within : ∀ {hs : Headers V} (_ : Defs V hs),
    ∀ hdr ∈ hs.protocols, ∀ e ∈ hdr.shape.events [] id, e.cls.AllIn (List.range hdr.roles)
  | _, .nil => fun _ h => nomatch h
  | _, .fn _ _ _ _ rest _ => fun hdr inside => defs_shapes_within rest hdr inside
  | _, .protocol hdr inputs body ok rest => fun h inside => by
      rcases List.mem_cons.mp inside with rfl | inside
      · rw [ok.shaped]
        exact shape_events_within (defs_shapes_within rest) body ok.within
      · exact defs_shapes_within rest h inside

private theorem defs_mTable_matchesShape :
    ∀ {hs : Headers V} (defs : Defs V hs) (hdr : ProtocolHeader V)
      (callee : Member hs.protocols hdr) (path : List Frame) (args : HList (LVal M) hdr.ins),
      Marked.MatchesShape M (hdr.shape.events (Frame.applications path) id)
        (Defs.mTable M defs hdr callee path args)
  | _, .nil, _, p, _, _ => nomatch p
  | _, .fn _ _ _ _ rest _, hdr, callee, path, args =>
      defs_mTable_matchesShape rest hdr callee path args
  | _, .protocol hdr inputs body ok rest, _, callee, path, args => by
      cases callee with
      | head =>
          rw [ok.shaped]
          exact term_marked_matchesShape M (Defs.fnTable M rest) (Defs.mTable M rest)
            (defs_shapes_within rest) (defs_mTable_matchesShape rest) body path
            (Env.empty.extend inputs args)
      | tail callee => exact defs_mTable_matchesShape rest _ callee path args

unseal protocolMarked in
/-- **Every event of a typed protocol with its marks is an event of the header's shape**, at
its site, of its class and its type, whatever number a beginning is answered with. -/
theorem protocolMarked_matchesShape (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (args : HList (LVal M) hdr.ins) :
    Marked.MatchesShape M (hdr.shape.events (Frame.applications path) id)
      (protocolMarked M p callee path args) :=
  defs_mTable_matchesShape M p.defs hdr callee path args

/-- Every effect emitted along a protocol process matches an event of
`hdr.shape.events (Frame.applications path) id`. -/
theorem protocolMeaning_matchesShape (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (args : HList (LVal M) hdr.ins) :
    Protocol.MatchesShape M (hdr.shape.events (Frame.applications path) id)
      (protocolMeaning M p callee path args) :=
  Protocol.matchesShape_of_map M Prod.fst _
    (protocolMarked_plain M p callee path args ▸
      Marked.plain_matchesShape M _ (protocolMarked_matchesShape M p callee path args))

end

end Zkc.Core
