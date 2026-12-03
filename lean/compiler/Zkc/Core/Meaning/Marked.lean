module

public import Zkc.Core.Meaning.Protocol

@[expose] public section

/-!
The meaning of a protocol with the marks of its attempts.

A role's process marks the beginning of an attempt that it owns and the end of its body, with
effects. The protocol's process of `Meaning/Protocol.lean` has neither: the body runs once at
the number `0`, and nothing shows where it begins and ends. Here the protocol's process has
both marks, as events in a signature of its own: a beginning names the owner and its reply is
the attempt's number, an end names the owner. It is the same fold of the same term, under a
semantics whose beginning and end are the two marks (`markedSem`).

`Marked.plain` resolves every mark as the protocol as written does (the number `0`, the end as
nothing); `plain_denote` says that this gives the process of `Meaning/Protocol.lean`. The
marks of an owner's attempts at a site are resolved at other numbers in
`Projection/AtAttempt.lean`.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-! ## The events, with the marks -/

/-- An event of the protocol, the beginning of an attempt by its owner, or the end of its
body. -/
inductive MarkedOp where
  | event (op : GOp M)
  | begin (owner : Role) (at_ : Occurrence)
  | settle (owner : Role) (at_ : Occurrence)

@[reducible] def MarkedSig : Sig :=
  ⟨MarkedOp M, fun
    | .event op => (GSig M).Reply op
    | .begin _ _ => Nat
    | .settle _ _ => Unit⟩

/-- The process of a protocol with the marks of its attempts. -/
abbrev Marked (A : Type) : Type := Process (MarkedSig M) (List Role × Stop) A

/-- Every mark resolved as the protocol as written does: a beginning at the number `0`, an end
as nothing. -/
def Marked.plain {A : Type} : Marked M A → Protocol M A
  | .done a => .done a
  | .halt why => .halt why
  | .call (.event op) k => .call op fun x => Marked.plain (k x)
  | .call (.begin _ _) k => Marked.plain (k 0)
  | .call (.settle _ _) k => Marked.plain (k ())

/-- A protocol as a process with marks: every effect is an event. -/
def Marked.ofProtocol {H A : Type} : Process (GSig M) H A → Process (MarkedSig M) H A
  | .done a => .done a
  | .halt why => .halt why
  | .call op k => .call (.event op) fun x => Marked.ofProtocol (k x)

/-- A protocol's process as one with marks, after a sequencing: the sequencing of the two. -/
theorem Marked.ofProtocol_bind {H A B : Type} (f : A → Process (GSig M) H B) :
    ∀ p : Process (GSig M) H A,
      Marked.ofProtocol M (p.bind f) =
        (Marked.ofProtocol M p).bind fun a => Marked.ofProtocol M (f a)
  | .done _ => rfl
  | .halt _ => rfl
  | .call _ k => by
      simp only [Process.bind, Marked.ofProtocol]
      exact congrArg _ (funext fun x => Marked.ofProtocol_bind f (k x))

/-- And after a map of its results. -/
theorem Marked.ofProtocol_map {H A B : Type} (f : A → B) :
    ∀ p : Process (GSig M) H A,
      Marked.ofProtocol M (p.map f) = (Marked.ofProtocol M p).map f
  | .done _ => rfl
  | .halt _ => rfl
  | .call _ k => by
      simp only [Process.map, Marked.ofProtocol]
      exact congrArg _ (funext fun x => Marked.ofProtocol_map f (k x))

/-- Resolved, a protocol as a process with marks is the protocol. -/
theorem Marked.plain_ofProtocol {A : Type} :
    ∀ p : Protocol M A, Marked.plain M (Marked.ofProtocol M p) = p
  | .done _ => rfl
  | .halt _ => rfl
  | .call op k => by
      simp only [Marked.ofProtocol, Marked.plain]
      exact congrArg _ (funext fun x => Marked.plain_ofProtocol (k x))

/-- The process of a callee as the caller's roles perform it: every role that takes part in
an event, owns an attempt or stops is renamed. -/
def mapMarked (ρ : Role → Role) {A : Type} : Marked M A → Marked M A
  | .done a => .done a
  | .halt (who, why) => .halt (who.map ρ, why)
  | .call (.event (.flow kind giver getters at_ τ x)) k =>
      .call (.event (.flow kind (ρ giver) (getters.map ρ) at_ τ x)) fun u => mapMarked ρ (k u)
  | .call (.event (.given kind owner hearers at_ ins payload τ)) k =>
      .call (.event (.given kind (ρ owner) (hearers.map ρ) at_ ins payload τ)) fun v =>
        mapMarked ρ (k v)
  | .call (.begin owner at_) k => .call (.begin (ρ owner) at_) fun n => mapMarked ρ (k n)
  | .call (.settle owner at_) k => .call (.settle (ρ owner) at_) fun u => mapMarked ρ (k u)

/-! ## The semantics -/

/-- The marked processes of the protocols that a region may apply: each returns its results. -/
abbrev MTable (protocols : List (ProtocolHeader V)) : Type :=
  ∀ hdr, Member protocols hdr → List Frame → HList (LVal M) hdr.ins →
    Marked M (HList (LVal M) hdr.outs)

/-- The meaning of an operation of a protocol, at its key, with the marks of the callees. -/
def markedOp {hs : Headers V} (fnTable : FnTable M hs.fns) (mTable : MTable M hs.protocols)
    (key : Key) :
    {ins res : List (LTy V)} → ProtocolOp V hs ins res → List Frame → HList (LVal M) ins →
      Marked M (HList (LVal M) res)
  | _, _, .compute R o _ types _ _, _, vs =>
      (liftLocal (fun why => (R, why)) (localOp M fnTable o (computeArgs M types vs))).map
        (HList.located M R)
  | _, _, .flow (τ := τ) kind giver getters _ _, path, .cons v .nil =>
      .call (.event (.flow kind giver getters ⟨path, key⟩ τ v)) fun _ => .done (.cons v .nil)
  | _, _, .given kind owner hearers operands τ _ _ _, path, vs =>
      .call (.event (.given kind owner hearers ⟨path, key⟩ (operands.map LTy.ty)
          (HList.ofLocated M vs) τ)) fun v => .done (.cons v .nil)
  | _, _, .narrow _ _, _, .cons v .nil => .done (.cons v .nil)
  | _, _, .apply callee roles _ _ _ fits, path, vs =>
      (mapMarked M (RoleMap.ofRoles roles).to
        (mTable _ callee (path ++ [.application key])
          (unmapAll M (RoleMap.ofRoles roles).to (fitAll M fits vs)))).map
        (remapAll M (RoleMap.ofRoles roles).to)

/-- The beginning of an attempt at an occurrence, by those who own it. An attempt has one owner
(`(protocolDialect V hs).Attempt`); for any other list there is no mark and the number is `0`. -/
def markBegin : Holders → Occurrence → Marked M Nat
  | [owner], at_ => .call (.begin owner at_) fun n => .done n
  | _, _ => .done 0

/-- The end of the body of an attempt at an occurrence, by its owner. -/
def markEnd : Holders → Occurrence → Marked M Unit
  | [owner], at_ => .call (.settle owner at_) fun _ => .done ()
  | _, _ => .done ()

theorem markBegin_of {w : Holders} {owner : Role} (single : w = [owner]) (at_ : Occurrence) :
    markBegin M w at_ = .call (.begin owner at_) fun n => .done n := by
  subst single; rfl

theorem markEnd_of {w : Holders} {owner : Role} (single : w = [owner]) (at_ : Occurrence) :
    markEnd M w at_ = .call (.settle owner at_) fun _ => .done () := by
  subst single; rfl

theorem markBegin_plain (w : Holders) (at_ : Occurrence) :
    Marked.plain M (markBegin M w at_) = .done 0 := by
  unfold markBegin
  split <;> rfl

theorem markEnd_plain (w : Holders) (at_ : Occurrence) :
    Marked.plain M (markEnd M w at_) = .done () := by
  unfold markEnd
  split <;> rfl

/-- The semantics of the protocol dialect with the marks: as `protocolSem`, and the beginning
of an attempt and the end of its body are the two marks at the attempt's occurrence. -/
@[reducible] def markedSem {hs : Headers V} (fnTable : FnTable M hs.fns)
    (mTable : MTable M hs.protocols) : Semantics (protocolDialect V hs) where
  Val := LVal M
  S := MarkedSig M
  H := List Role × Stop
  op := fun {_ _} key o path vs => markedOp M fnTable mTable key o path vs
  holds := fun {_ _} ok v => asBool M ok.1 v
  stop := fun ps why at_ => (ps, .declared why at_)
  pick := fun {ps _ _} ok v =>
    locatedPick M ps (W := LVal M) (fun _ u => u)
      (by obtain ⟨key, alternatives, e, p, _⟩ := ok; exact ⟨key, alternatives, e, p⟩) v
  count := fun {_ _} ok v => asNat M ok.1 v
  index := fun _ i => i
  begin := fun w key path => markBegin M w ⟨path, key⟩
  settle := fun w key path => markEnd M w ⟨path, key⟩
  collect := fun _ _ vs => vs

/-! ## Resolved as written, it is the protocol's process -/

theorem Marked.plain_bind {A B : Type} (f : A → Marked M B) :
    ∀ p : Marked M A, Marked.plain M (p.bind f) = (Marked.plain M p).bind fun a =>
      Marked.plain M (f a)
  | .done _ => rfl
  | .halt _ => rfl
  | .call (.event op) k => by
      simp only [Process.bind, Marked.plain]
      exact congrArg _ (funext fun x => Marked.plain_bind f (k x))
  | .call (.begin _ _) k => by
      simp only [Process.bind, Marked.plain]
      exact Marked.plain_bind f (k 0)
  | .call (.settle _ _) k => by
      simp only [Process.bind, Marked.plain]
      exact Marked.plain_bind f (k ())

theorem Marked.plain_map {A B : Type} (f : A → B) (p : Marked M A) :
    Marked.plain M (p.map f) = (Marked.plain M p).map f := by
  rw [Process.map_eq_bind, Process.map_eq_bind, Marked.plain_bind]
  rfl

theorem Marked.plain_liftLocal {A : Type} (f : Stop → List Role × Stop) :
    ∀ p : Local A, Marked.plain M (liftLocal (S := MarkedSig M) f p) = liftLocal f p
  | .done _ => rfl
  | .halt _ => rfl
  | .call op _ => nomatch op

theorem Marked.plain_mapMarked (ρ : Role → Role) {A : Type} :
    ∀ p : Marked M A, Marked.plain M (mapMarked M ρ p) = mapG M ρ (Marked.plain M p)
  | .done _ => rfl
  | .halt (_, _) => rfl
  | .call (.event (.flow ..)) k => by
      simp only [mapMarked, Marked.plain, mapG]
      exact congrArg _ (funext fun x => Marked.plain_mapMarked ρ (k x))
  | .call (.event (.given ..)) k => by
      simp only [mapMarked, Marked.plain, mapG]
      exact congrArg _ (funext fun x => Marked.plain_mapMarked ρ (k x))
  | .call (.begin _ _) k => by
      simp only [mapMarked, Marked.plain]
      exact Marked.plain_mapMarked ρ (k 0)
  | .call (.settle _ _) k => by
      simp only [mapMarked, Marked.plain]
      exact Marked.plain_mapMarked ρ (k ())

theorem Marked.plain_iterate {A : Type} (step : Nat → A → Marked M A) :
    ∀ (n i : Nat) (a : A),
      Marked.plain M (Process.iterate n step i a) =
        Process.iterate n (fun i a => Marked.plain M (step i a)) i a
  | 0, _, _ => rfl
  | n + 1, i, a => by
      simp only [Process.iterate]
      rw [Marked.plain_bind]
      exact congrArg _ (funext fun a' => Marked.plain_iterate step n (i + 1) a')

/-- The marked table and the table of `Meaning/Protocol.lean` agree: each marked callee,
resolved as written, is the callee's process without its record. -/
def TablePlain {protocols : List (ProtocolHeader V)} (mTable : MTable M protocols)
    (gTable : GTable M protocols) : Prop :=
  ∀ hdr (callee : Member protocols hdr) (path : List Frame) (ins : HList (LVal M) hdr.ins),
    Marked.plain M (mTable hdr callee path ins) = (gTable hdr callee path ins).map Prod.fst

theorem markedOp_plain {hs : Headers V} (fnTable : FnTable M hs.fns)
    {mTable : MTable M hs.protocols} {gTable : GTable M hs.protocols}
    (same : TablePlain M mTable gTable) (key : Key) :
    ∀ {ins res : List (LTy V)} (o : ProtocolOp V hs ins res) (path : List Frame)
      (vs : HList (LVal M) ins),
      Marked.plain M (markedOp M fnTable mTable key o path vs) =
        protocolOp M fnTable gTable key o path vs
  | _, _, .compute R o _ types _ _, _, vs => by
      simp only [markedOp, protocolOp]
      rw [Marked.plain_map, Marked.plain_liftLocal]
  | _, _, .flow kind giver getters _ _, path, .cons v .nil => rfl
  | _, _, .given kind owner hearers operands τ _ _ _, path, vs => rfl
  | _, _, .narrow _ _, _, .cons v .nil => rfl
  | _, _, .apply callee roles distinct _ _ fits, path, vs => by
      simp only [markedOp, protocolOp]
      rw [Marked.plain_map, Marked.plain_mapMarked, same, mapG_map, Process.map_map]

section
variable {hs : Headers V} (fnTable : FnTable M hs.fns) {mTable : MTable M hs.protocols}
  {gTable : GTable M hs.protocols}

theorem markedSem_times {w : Holders} {Γ : Ctx (LTy V)} (times : Times (protocolDialect V hs) w Γ)
    (env : Env (LVal M) Γ) :
    (markedSem M fnTable mTable).times times env = (protocolSem M fnTable gTable).times times env := by
  cases times <;> rfl

theorem markedSem_collected (size : Option Nat) :
    ∀ {each : List (LTy V)} (xs : HList (fun a => List (LVal M a)) each),
      (markedSem M fnTable mTable).collected size xs =
        (protocolSem M fnTable gTable).collected size xs
  | [], .nil => rfl
  | _ :: _, .cons _ rest =>
      congrArg (HList.cons _) (markedSem_collected size rest)

mutual
  /-- **A term's marked process, resolved as written, is its process.** -/
  theorem Term.plain_denote (same : TablePlain M mTable gTable) :
      ∀ {Γ : Ctx (LTy V)} {outs : List (LTy V)} (t : Term (protocolDialect V hs) Γ outs)
        (path : List Frame) (env : Env (LVal M) Γ),
        Marked.plain M (t.denote (markedSem M fnTable mTable) path env) =
          t.denote (protocolSem M fnTable gTable) path env
    | _, _, .ret _, _, _ => rfl
    | _, _, .step key i results rest, path, env => by
        rw [Term.denote_step, Term.denote_step, Marked.plain_bind,
          Instr.plain_denote same key i path env]
        exact congrArg _ (funext fun values =>
          Term.plain_denote same rest path (env.extend results values))
  theorem Instr.plain_denote (same : TablePlain M mTable gTable) (key : Key) :
      ∀ {Γ : Ctx (LTy V)} {mid : List (LTy V)} (i : Instr (protocolDialect V hs) Γ mid)
        (path : List Frame) (env : Env (LVal M) Γ),
        Marked.plain M (i.denote (markedSem M fnTable mTable) key path env) =
          i.denote (protocolSem M fnTable gTable) key path env
    | _, _, .op o operands, path, env => by
        rw [Instr.denote_op, Instr.denote_op]
        exact markedOp_plain M fnTable same key o path _
    | _, _, .guard w c ok why, path, env => by
        rw [Instr.denote_guard, Instr.denote_guard]
        show Marked.plain M (bif asBool M ok.1 (env.get c) then _ else _) =
          bif asBool M ok.1 (env.get c) then _ else _
        cases asBool M ok.1 (env.get c) <;> rfl
    | _, _, .choose w c ok gives onTrue onFalse, path, env => by
        rw [Instr.denote_choose, Instr.denote_choose]
        show Marked.plain M (bif asBool M ok.1 (env.get c) then _ else _) =
          bif asBool M ok.1 (env.get c) then _ else _
        cases asBool M ok.1 (env.get c)
        · exact Term.plain_denote same onFalse path env
        · exact Term.plain_denote same onTrue path env
    | _, _, .cases w x ok gives arms, path, env => by
        rw [Instr.denote_cases, Instr.denote_cases]
        exact Arms.plain_denote same arms path env _
    | _, _, .loop w times gives initial inputs body, path, env => by
        rw [Instr.denote_loop, Instr.denote_loop, Marked.plain_bind, Marked.plain_iterate]
        have step : (fun i state => Marked.plain M
            ((markedSem M fnTable mTable).loopStep w inputs
              (fun path' env' => body.denote (markedSem M fnTable mTable) path' env') key path env
              i state)) =
            (protocolSem M fnTable gTable).loopStep w inputs
              (fun path' env' => body.denote (protocolSem M fnTable gTable) path' env') key path
              env := by
          funext i state
          simp only [Semantics.loopStep]
          rw [Marked.plain_bind, Term.plain_denote same body]
          rfl
        rw [step, markedSem_times M fnTable (gTable := gTable) times env]
        refine congrArg _ (funext fun state => ?_)
        show Process.done _ = Process.done _
        rw [markedSem_collected M fnTable (gTable := gTable)]
    | _, _, .block number body, path, env => by
        rw [Instr.denote_block, Instr.denote_block]
        exact Term.plain_denote same body _ env
    | _, _, .attempt w owns inputs body, path, env => by
        rw [Instr.denote_attempt, Instr.denote_attempt, Marked.plain_bind]
        show (Marked.plain M (markBegin M w ⟨path, key⟩)).bind _ = _
        rw [markBegin_plain]
        simp only [Process.bind]
        rw [Marked.plain_bind, Term.plain_denote same body]
        refine congrArg _ (funext fun mids => ?_)
        rw [Marked.plain_bind]
        show (Marked.plain M (markEnd M w ⟨path, key⟩)).bind _ = _
        rw [markEnd_plain]
        rfl
  theorem Arms.plain_denote (same : TablePlain M mTable gTable) :
      ∀ {Γ : Ctx (LTy V)} {mid payloads : List (LTy V)}
        (arms : Arms (protocolDialect V hs) Γ mid payloads) (path : List Frame)
        (env : Env (LVal M) Γ) (p : Pick (LVal M) payloads),
        Marked.plain M (arms.denote (markedSem M fnTable mTable) path env p) =
          arms.denote (protocolSem M fnTable gTable) path env p
    | _, _, _, .nil, _, _, p => nomatch p
    | _, _, _, .cons inputs arm _, path, env, .here v =>
        Term.plain_denote same arm path (env.extend inputs (.cons v .nil))
    | _, _, _, .cons _ _ rest, path, env, .there p => Arms.plain_denote same rest path env p
end

end

end

end Zkc.Core
