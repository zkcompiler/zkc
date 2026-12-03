module

public import Zkc.Core.Scheme.Refs
public import Zkc.Core.Process.Each

@[expose] public section

/-!
How a value of a law is drawn from units.

A suite gives a source of units, a draw at a time, and decoders: a decoder reads the units of
one draw and gives a value, or nothing, which asks for the next draw. A draw of a value is a
tree (`DrawTree`): a decoder; the units as they are, where the type is the suite's unit or a
sized collection of it; a Boolean as an index below two; a sized collection element by
element; a tuple component by component. The type alone gives the tree with nothing at the
places of its decoders (`DrawPlan.of`): what the type asks of a suite. The resolution fills
those places with the suite's decoders (`DrawTree.fill`), which gives the draw (`Draw`).

`Draw.run` is the schedule, once: over a source of units that is a process of any signature,
so a source that computes and a source that asks are two arguments of one definition. A
decoder is tried on one draw after another, up to its bound (`drawWithin`); at the bound the
schedule stops with the stop that it is given, which the telling line makes `exhausted` at the
coin's occurrence. `Draw.run_each` is a condition on the schedule's effects and stops;
`Draw.run_valid` is what it returns over a source of valid units of the asked counts: a valid
value of the draw's type.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- The alternatives of what a decoder gives: the value, or nothing. The source's `Option<τ>`,
whose first alternative is `Some`. -/
def decodeAlternatives (τ : V.Ty) : Tys V.TypeKey :=
  .cons τ (.cons (.tuple .nil) .nil)

/-- **A decoder of a suite at a type**, as a member of the program: the count of the units of
one draw, the function from those units to a value or nothing (a variant of the alternatives
`decodeAlternatives τ` under its key), and the bound on the draws of one value. -/
structure Decoder (V : Vocabulary) (fns : List (FnHeader V)) (unitTy τ : V.Ty) where
  count : Nat
  option : Key
  decode : TypedFnRef V fns [.seq unitTy (some count)] [.variant option (decodeAlternatives τ)]
  draws : Nat

mutual
  /-- **How a value of a type is drawn** from units of the type `unitTy`, with a `D τ` at each
  place where a decoder gives a value of the type `τ`. -/
  inductive DrawTree (V : Vocabulary) (D : V.Ty → Type) (unitTy : V.Ty) : V.Ty → Type where
    /-- By a decoder, one draw after another up to its bound. -/
    | decoded {τ : V.Ty} (decoder : D τ) : DrawTree V D unitTy τ
    /-- One unit, as it is drawn. -/
    | unit : DrawTree V D unitTy unitTy
    /-- The units of one draw, as they are drawn. -/
    | units (count : Nat) : DrawTree V D unitTy (.seq unitTy (some count))
    /-- A Boolean, as an index below two. -/
    | bool (index : DrawTree V D unitTy (.fin 2)) : DrawTree V D unitTy .bool
    /-- A collection of no element. -/
    | empty (item : V.Ty) : DrawTree V D unitTy (.seq item (some 0))
    /-- A sized collection, element by element. -/
    | each (item : V.Ty) (count : Nat) (one : DrawTree V D unitTy item) :
        DrawTree V D unitTy (.seq item (some count))
    /-- A tuple, component by component. -/
    | tuple (items : Tys V.TypeKey) (parts : DrawTrees V D unitTy items) :
        DrawTree V D unitTy (.tuple items)
  inductive DrawTrees (V : Vocabulary) (D : V.Ty → Type) (unitTy : V.Ty) :
      Tys V.TypeKey → Type where
    | nil : DrawTrees V D unitTy .nil
    | cons {head : V.Ty} {rest : Tys V.TypeKey} (first : DrawTree V D unitTy head)
        (others : DrawTrees V D unitTy rest) : DrawTrees V D unitTy (.cons head rest)
end

/-- **The draw of a value of a type under a suite**: the tree with the suite's decoder at each
place where one reads. -/
abbrev Draw (V : Vocabulary) (fns : List (FnHeader V)) (unitTy : V.Ty) : V.Ty → Type :=
  DrawTree V (Decoder V fns unitTy) unitTy

/-- The draws of the components of a tuple. -/
abbrev Draws (V : Vocabulary) (fns : List (FnHeader V)) (unitTy : V.Ty) : Tys V.TypeKey → Type :=
  DrawTrees V (Decoder V fns unitTy) unitTy

/-- **The plan of the draw of a type**: the tree before a suite's decoders are looked up, with
nothing at the places where one reads. It is what a type asks of a suite. -/
abbrev DrawPlan (V : Vocabulary) (unitTy : V.Ty) : V.Ty → Type :=
  DrawTree V (fun _ => Unit) unitTy

/-- The plans of the components of a tuple. -/
abbrev DrawPlans (V : Vocabulary) (unitTy : V.Ty) : Tys V.TypeKey → Type :=
  DrawTrees V (fun _ => Unit) unitTy

/-- The draw of the unit where the type is the unit's, and another tree where it is not. -/
def DrawTree.orUnit {D : V.Ty → Type} {unitTy : V.Ty} (τ : V.Ty)
    (other : DrawTree V D unitTy τ) : DrawTree V D unitTy τ :=
  if same : τ = unitTy then by subst same; exact .unit else other

mutual
  /-- **How a value of a type is drawn, by the type**: the suite's unit as it is drawn, and a
  sized collection of it as the units of one draw; a Boolean as an index below two; a sized
  collection element by element, and one of no element as nothing; a tuple component by
  component; any other type by a decoder with that result. -/
  def DrawPlan.of (unitTy : V.Ty) : (τ : V.Ty) → DrawPlan V unitTy τ
    | .bool => DrawTree.orUnit .bool (.bool (DrawTree.orUnit (.fin 2) (.decoded ())))
    | .seq item (some count) =>
        DrawTree.orUnit (.seq item (some count))
          (if same : item = unitTy then by subst same; exact .units count
          else if none : count = 0 then by subst none; exact .empty item
          else .each item count (DrawPlan.of unitTy item))
    | .tuple items => DrawTree.orUnit (.tuple items) (.tuple items (DrawPlans.of unitTy items))
    | .nat => DrawTree.orUnit .nat (.decoded ())
    | .fin bound => DrawTree.orUnit (.fin bound) (.decoded ())
    | .seq item none => DrawTree.orUnit (.seq item none) (.decoded ())
    | .record key linear fields => DrawTree.orUnit (.record key linear fields) (.decoded ())
    | .variant key alternatives => DrawTree.orUnit (.variant key alternatives) (.decoded ())
    | .nominal key => DrawTree.orUnit (.nominal key) (.decoded ())
  def DrawPlans.of (unitTy : V.Ty) : (τs : Tys V.TypeKey) → DrawPlans V unitTy τs
    | .nil => .nil
    | .cons head rest => .cons (DrawPlan.of unitTy head) (DrawPlans.of unitTy rest)
end

mutual
  /-- **A tree with each of its decoders' places filled**, by a function that gives what goes
  at a place from what stands there; none where the function gives nothing for one. -/
  def DrawTree.fill {D E : V.Ty → Type} {unitTy : V.Ty} (at_ : (τ : V.Ty) → D τ → Option (E τ)) :
      {τ : V.Ty} → DrawTree V D unitTy τ → Option (DrawTree V E unitTy τ)
    | _, .decoded decoder => (at_ _ decoder).map .decoded
    | _, .unit => some .unit
    | _, .units count => some (.units count)
    | _, .bool index => (index.fill at_).map .bool
    | _, .empty item => some (.empty item)
    | _, .each item count one => (one.fill at_).map (.each item count)
    | _, .tuple items parts => (parts.fill at_).map (.tuple items)
  def DrawTrees.fill {D E : V.Ty → Type} {unitTy : V.Ty}
      (at_ : (τ : V.Ty) → D τ → Option (E τ)) :
      {τs : Tys V.TypeKey} → DrawTrees V D unitTy τs → Option (DrawTrees V E unitTy τs)
    | _, .nil => some .nil
    | _, .cons first others => do
        let head ← first.fill at_
        let rest ← others.fill at_
        pure (.cons head rest)
end

mutual
  /-- The types at which a tree reads a decoder, in its order. -/
  def DrawTree.decoderTypes {D : V.Ty → Type} {unitTy : V.Ty} :
      {τ : V.Ty} → DrawTree V D unitTy τ → List V.Ty
    | τ, .decoded _ => [τ]
    | _, .unit => []
    | _, .units _ => []
    | _, .bool index => index.decoderTypes
    | _, .empty _ => []
    | _, .each _ _ one => one.decoderTypes
    | _, .tuple _ parts => parts.decoderTypes
  def DrawTrees.decoderTypes {D : V.Ty → Type} {unitTy : V.Ty} :
      {τs : Tys V.TypeKey} → DrawTrees V D unitTy τs → List V.Ty
    | _, .nil => []
    | _, .cons first others => first.decoderTypes ++ others.decoderTypes
end

mutual
  /-- The counts of the draws whose units a tree takes as they are, in its order. -/
  def DrawTree.unitCounts {D : V.Ty → Type} {unitTy : V.Ty} :
      {τ : V.Ty} → DrawTree V D unitTy τ → List Nat
    | _, .decoded _ => []
    | _, .unit => [1]
    | _, .units count => [count]
    | _, .bool index => index.unitCounts
    | _, .empty _ => []
    | _, .each _ _ one => one.unitCounts
    | _, .tuple _ parts => parts.unitCounts
  def DrawTrees.unitCounts {D : V.Ty → Type} {unitTy : V.Ty} :
      {τs : Tys V.TypeKey} → DrawTrees V D unitTy τs → List Nat
    | _, .nil => []
    | _, .cons first others => first.unitCounts ++ others.unitCounts
end

mutual
  /-- The counts of units that the draws of a tree ask a source for. -/
  def Draw.counts {fns : List (FnHeader V)} {unitTy : V.Ty} :
      {τ : V.Ty} → Draw V fns unitTy τ → List Nat
    | _, .decoded decoder => [decoder.count]
    | _, .unit => [1]
    | _, .units count => [count]
    | _, .bool index => Draw.counts index
    | _, .empty _ => []
    | _, .each _ _ one => Draw.counts one
    | _, .tuple _ parts => Draws.counts parts
  def Draws.counts {fns : List (FnHeader V)} {unitTy : V.Ty} :
      {τs : Tys V.TypeKey} → Draws V fns unitTy τs → List Nat
    | _, .nil => []
    | _, .cons first others => Draw.counts first ++ Draws.counts others
end

end

section
variable {S : Sig} {H ρ U A : Type}

/-- **The loop of draws**: from a source of the units of one draw, a decoder and a bound, the
first value that the decoder gives and the state after its draw; at the bound, the stop
`exhausted`. A stop of the source or of the decoder is the loop's. -/
def drawWithin (source : ρ → Process S H (List U × ρ)) (decode : List U → Except H (Option A))
    (exhausted : H) : Nat → ρ → Process S H (A × ρ)
  | 0, _ => .halt exhausted
  | bound + 1, s =>
      (source s).bind fun out =>
        match decode out.1 with
        | .ok (some a) => .done (a, out.2)
        | .ok none => drawWithin source decode exhausted bound out.2
        | .error why => .halt why

/-- A number of values, drawn one after another. -/
def drawEach (one : ρ → Process S H (A × ρ)) : Nat → ρ → Process S H (List A × ρ)
  | 0, s => .done ([], s)
  | count + 1, s =>
      (one s).bind fun first =>
        (drawEach one count first.2).map fun rest => (first.1 :: rest.1, rest.2)

end

section
variable {S : Sig} {H ρ U A : Type} {permitted : ∀ op, S.Reply op → Prop} {here : S.Op → Prop}
  {onHalt : H → Prop}

/-- **What the loop of draws returns**: where the source, from a state in an invariant, gives
units that meet a condition and a state in the invariant, and the decoder on such units gives
a value that meets a condition, nothing, or a stop that the condition on stops takes, the
loop returns such a value and a state in the invariant. -/
theorem drawWithin_kept {source : ρ → Process S H (List U × ρ)}
    {decode : List U → Except H (Option A)} {exhausted : H} {inv : ρ → Prop}
    {units : List U → Prop} {value : A → Prop}
    (sourced : ∀ s, inv s → (source s).Each permitted here (fun out => units out.1 ∧ inv out.2)
      onHalt)
    (decoded : ∀ us, units us →
      match decode us with
      | .ok (some a) => value a
      | .ok none => True
      | .error why => onHalt why)
    (ended : onHalt exhausted) :
    ∀ (bound : Nat) (s : ρ), inv s →
      (drawWithin source decode exhausted bound s).Each permitted here
        (fun out => value out.1 ∧ inv out.2) onHalt
  | 0, _, _ => ended
  | bound + 1, s, holds => by
      unfold drawWithin
      refine Process.Each.bind (sourced s holds) fun out kept => ?_
      have given := decoded out.1 kept.1
      split
      · next a found => rw [found] at given; exact ⟨given, kept.2⟩
      · exact drawWithin_kept sourced decoded ended bound out.2 kept.2
      · next why failed => rw [failed] at given; exact given

/-- And values drawn one after another: each meets the condition, and they are as many as
were asked. -/
theorem drawEach_kept {one : ρ → Process S H (A × ρ)} {inv : ρ → Prop} {value : A → Prop}
    (each : ∀ s, inv s → (one s).Each permitted here (fun out => value out.1 ∧ inv out.2) onHalt) :
    ∀ (count : Nat) (s : ρ), inv s →
      (drawEach one count s).Each permitted here
        (fun out => ((∀ a ∈ out.1, value a) ∧ out.1.length = count) ∧ inv out.2) onHalt
  | 0, _, holds => ⟨⟨(fun _ inside => nomatch inside), rfl⟩, holds⟩
  | count + 1, s, holds => by
      unfold drawEach
      refine Process.Each.bind (each s holds) fun first kept => ?_
      refine Process.Each.map _ (Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok)
        (fun rest more => ?_) (fun _ stop => stop)
        (drawEach_kept each count first.2 kept.2))
      exact ⟨⟨fun a inside => by
        rcases List.mem_cons.mp inside with rfl | later
        · exact kept.1
        · exact more.1.1 a later, congrArg (· + 1) more.1.2⟩, more.2⟩

/-- **A condition on the effects and the stops of the loop of draws**, from the same of its
source, of its decoder's stops and of its last stop: `drawWithin_kept` with nothing asked of
what the source gives. -/
theorem drawWithin_each {source : ρ → Process S H (List U × ρ)}
    {decode : List U → Except H (Option A)} {exhausted : H}
    (sourced : ∀ s, (source s).Each permitted here (fun _ => True) onHalt)
    (decoded : ∀ units why, decode units = .error why → onHalt why) (ended : onHalt exhausted)
    (bound : Nat) (s : ρ) :
    (drawWithin source decode exhausted bound s).Each permitted here (fun _ => True) onHalt :=
  Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok) (fun _ _ => trivial) (fun _ stop => stop)
    (drawWithin_kept (inv := fun _ => True) (units := fun _ => True) (value := fun _ => True)
      (fun s _ => Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok)
        (fun _ _ => ⟨trivial, trivial⟩) (fun _ stop => stop) (sourced s))
      (fun us _ => by
        cases found : decode us with
        | ok value => cases value <;> trivial
        | error why => exact decoded us why found)
      ended bound s trivial)

/-- And of values drawn one after another. -/
theorem drawEach_each {one : ρ → Process S H (A × ρ)}
    (each : ∀ s, (one s).Each permitted here (fun _ => True) onHalt) (count : Nat) (s : ρ) :
    (drawEach one count s).Each permitted here (fun _ => True) onHalt :=
  Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok) (fun _ _ => trivial) (fun _ stop => stop)
    (drawEach_kept (inv := fun _ => True) (value := fun _ => True)
      (fun s _ => Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok)
        (fun _ _ => ⟨trivial, trivial⟩) (fun _ stop => stop) (each s))
      count s trivial)

end

section
variable {S : Sig} {H ρ U A Q : Type} {permitted : ∀ op, S.Reply op → Prop}
  {allowed : Q → S.Op → Prop} {next : Q → (op : S.Op) → S.Reply op → Q}
  {onHalt : Q → H → Prop} {R : Q → ρ → Prop}

/-- **The loop of draws follows an automaton with a state**, where the automaton's state and
the source's are related and each run of the source keeps the relation: the loop keeps it. The
case of an automaton with one state is a condition on each effect (`drawWithin_each`). -/
theorem drawWithin_follows {source : ρ → Process S H (List U × ρ)}
    {decode : List U → Except H (Option A)} {exhausted : H}
    (sourced : ∀ q s, R q s →
      Process.Follows permitted allowed next (fun q' out => R q' out.2) onHalt q (source s))
    (decoded : ∀ q units why, decode units = .error why → onHalt q why)
    (ended : ∀ q, onHalt q exhausted) :
    ∀ (bound : Nat) (q : Q) (s : ρ), R q s →
      Process.Follows permitted allowed next (fun q' out => R q' out.2) onHalt q
        (drawWithin source decode exhausted bound s)
  | 0, q, _, _ => ended q
  | bound + 1, q, s, holds => by
      unfold drawWithin
      refine Process.Follows.bind (sourced q s holds) fun q' out kept => ?_
      split
      · exact kept
      · exact drawWithin_follows sourced decoded ended bound q' out.2 kept
      · next why failed => exact decoded q' out.1 why failed

/-- And values drawn one after another. -/
theorem drawEach_follows {one : ρ → Process S H (A × ρ)}
    (each : ∀ q s, R q s →
      Process.Follows permitted allowed next (fun q' out => R q' out.2) onHalt q (one s)) :
    ∀ (count : Nat) (q : Q) (s : ρ), R q s →
      Process.Follows permitted allowed next (fun q' out => R q' out.2) onHalt q
        (drawEach one count s)
  | 0, _, _, holds => holds
  | count + 1, q, s, holds => by
      unfold drawEach
      refine Process.Follows.bind (each q s holds) fun q' first kept => ?_
      exact (Process.Follows.map_iff _ _ _).mpr (drawEach_follows each count q' first.2 kept)

end

section
variable {V : Vocabulary} (M : Model V) {fns : List (FnHeader V)} {unitTy : V.Ty}

/-- **A decoder at a model**: the value that it gives for the units of a draw, or nothing; a
stop of its function is the stop. -/
def Decoder.decodeAt (fnTable : FnTable M fns) {τ : V.Ty} (decoder : Decoder V fns unitTy τ)
    (units : List (M.Val unitTy)) : Except Stop (Option (M.Val τ)) :=
  match Local.result (decoder.decode.eval M fnTable
      (.cons (units : List (M.Val unitTy)) .nil)) with
  | .ok (.cons (.inl x) .nil) => .ok (some x)
  | .ok (.cons (.inr _) .nil) => .ok none
  | .error why => .error why

variable {S : Sig} {H ρ : Type} (fnTable : FnTable M fns)
  (source : ρ → Nat → Process S H (List (M.Val unitTy) × ρ)) (blame : Stop → H) (exhausted : H)

mutual
  /-- **The schedule of a draw**, at a model, over a source of units by the count of a draw:
  the value, and the state after its draws. A stop of a decoder's function is given by
  `blame`, and a decoder that gives nothing at its bound stops `exhausted`. -/
  def Draw.run : {τ : V.Ty} → Draw V fns unitTy τ → ρ → Process S H (M.Val τ × ρ)
    | _, .decoded decoder, s =>
        drawWithin (fun s => source s decoder.count)
          (fun units => (decoder.decodeAt M fnTable units).mapError blame)
          exhausted decoder.draws s
    | _, .unit, s =>
        (source s 1).bind fun out =>
          match out.1 with
          | [u] => .done (u, out.2)
          | _ => .halt (blame .undefined)
    | _, .units count, s => source s count
    | _, .bool index, s => (Draw.run index s).map fun out => (decide (out.1 = 1), out.2)
    | _, .empty _, s => .done ([], s)
    | _, .each _ count one, s => drawEach (fun s => Draw.run one s) count s
    | _, .tuple _ parts, s => Draws.run parts s
  def Draws.run : {τs : Tys V.TypeKey} → Draws V fns unitTy τs → ρ →
      Process S H (τs.Val M.toCarriers × ρ)
    | _, .nil, s => .done ((), s)
    | _, .cons first others, s =>
        (Draw.run first s).bind fun head =>
          (Draws.run others head.2).map fun rest => ((head.1, rest.1), rest.2)
end

variable {fnTable source blame exhausted}
  {permitted : ∀ op, S.Reply op → Prop} {here : S.Op → Prop} {onHalt : H → Prop}

section
variable {Q : Type} {allowed : Q → S.Op → Prop} {next : Q → (op : S.Op) → S.Reply op → Q}
  {onHalt : Q → H → Prop} {R : Q → ρ → Prop}

mutual
  /-- **A draw's schedule follows an automaton with a state**, where the automaton's state and
  the source's are related and each request of the source keeps the relation: the schedule
  keeps it. What a line's requests say of the state that the line has, at each draw of a coin,
  is read with this. -/
  theorem Draw.run_follows
      (sourced : ∀ q s count, R q s →
        Process.Follows permitted allowed next (fun q' out => R q' out.2) onHalt q
          (source s count))
      (decoded : ∀ q {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units why,
        decoder.decodeAt M fnTable units = .error why → onHalt q (blame why))
      (undefined : ∀ q, onHalt q (blame .undefined)) (ended : ∀ q, onHalt q exhausted) :
      ∀ {τ : V.Ty} (draw : Draw V fns unitTy τ) (q : Q) (s : ρ), R q s →
        Process.Follows permitted allowed next (fun q' out => R q' out.2) onHalt q
          (draw.run M fnTable source blame exhausted s)
    | _, .decoded decoder, q, s, holds => by
        unfold Draw.run
        refine drawWithin_follows (fun q s holds => sourced q s decoder.count holds)
          (fun q units why failed => ?_) ended decoder.draws q s holds
        cases found : decoder.decodeAt M fnTable units with
        | ok value => rw [found] at failed; cases failed
        | error stop =>
            rw [found] at failed
            cases failed
            exact decoded q decoder units stop found
    | _, .unit, q, s, holds => by
        unfold Draw.run
        refine Process.Follows.bind (sourced q s 1 holds) fun q' out kept => ?_
        split
        · exact kept
        · exact undefined q'
    | _, .units count, q, s, holds => by
        unfold Draw.run
        exact sourced q s count holds
    | _, .bool index, q, s, holds => by
        unfold Draw.run
        exact (Process.Follows.map_iff _ _ _).mpr
          (Draw.run_follows sourced decoded undefined ended index q s holds)
    | _, .empty _, _, _, holds => holds
    | _, .each _ count one, q, s, holds => by
        unfold Draw.run
        exact drawEach_follows
          (fun q s holds => Draw.run_follows sourced decoded undefined ended one q s holds)
          count q s holds
    | _, .tuple _ parts, q, s, holds => by
        unfold Draw.run
        exact Draws.run_follows sourced decoded undefined ended parts q s holds
  theorem Draws.run_follows
      (sourced : ∀ q s count, R q s →
        Process.Follows permitted allowed next (fun q' out => R q' out.2) onHalt q
          (source s count))
      (decoded : ∀ q {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units why,
        decoder.decodeAt M fnTable units = .error why → onHalt q (blame why))
      (undefined : ∀ q, onHalt q (blame .undefined)) (ended : ∀ q, onHalt q exhausted) :
      ∀ {τs : Tys V.TypeKey} (draws : Draws V fns unitTy τs) (q : Q) (s : ρ), R q s →
        Process.Follows permitted allowed next (fun q' out => R q' out.2) onHalt q
          (draws.run M fnTable source blame exhausted s)
    | _, .nil, _, _, holds => holds
    | _, .cons first others, q, s, holds => by
        unfold Draws.run
        exact Process.Follows.bind
          (Draw.run_follows sourced decoded undefined ended first q s holds)
          fun q' head kept => (Process.Follows.map_iff _ _ _).mpr
            (Draws.run_follows sourced decoded undefined ended others q' head.2 kept)
end

end

/-- **A condition on the effects and the stops of a draw's schedule**, from the same of its
source, of the stops of its decoders' functions, and of its two stops of its own: the case of
`Draw.run_follows` at an automaton of one state. -/
theorem Draw.run_each
    (sourced : ∀ s count, (source s count).Each permitted here (fun _ => True) onHalt)
    (decoded : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units why,
      decoder.decodeAt M fnTable units = .error why → onHalt (blame why))
    (undefined : onHalt (blame .undefined)) (ended : onHalt exhausted)
    {τ : V.Ty} (draw : Draw V fns unitTy τ) (s : ρ) :
    (draw.run M fnTable source blame exhausted s).Each permitted here (fun _ => True) onHalt :=
  Draw.run_follows M (Q := Unit) (R := fun _ _ => True) (fun _ s count _ => sourced s count)
    (fun _ _ decoder units why failed => decoded decoder units why failed) (fun _ => undefined)
    (fun _ => ended) draw () s trivial

/-- And of the schedules of a tuple's parts. -/
theorem Draws.run_each
    (sourced : ∀ s count, (source s count).Each permitted here (fun _ => True) onHalt)
    (decoded : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units why,
      decoder.decodeAt M fnTable units = .error why → onHalt (blame why))
    (undefined : onHalt (blame .undefined)) (ended : onHalt exhausted)
    {τs : Tys V.TypeKey} (draws : Draws V fns unitTy τs) (s : ρ) :
    (draws.run M fnTable source blame exhausted s).Each permitted here (fun _ => True)
      onHalt :=
  Draws.run_follows M (Q := Unit) (R := fun _ _ => True) (fun _ s count _ => sourced s count)
    (fun _ _ decoder units why failed => decoded decoder units why failed) (fun _ => undefined)
    (fun _ => ended) draws () s trivial


variable {inv : ρ → Prop}

/-- The units of one draw of a count: each valid, and as many as were asked. -/
def Draw.UnitsOf (unitTy : V.Ty) (count : Nat) (units : List (M.Val unitTy)) : Prop :=
  (∀ u ∈ units, M.Valid unitTy u) ∧ units.length = count

mutual
  /-- **What a draw's schedule returns**: over a source that, at each count that the draw
  reads and from a state in an invariant, gives the units of one draw of that count and a
  state in the invariant, with decoders that on such units give a valid value, nothing, or a
  stop that the condition on stops takes, the schedule returns a valid value of the draw's
  type and a state in the invariant, where it returns; it may stop as the condition on stops
  takes. `Draw.run_each` is the condition on its effects and its stops with nothing asked of
  what the source gives. -/
  theorem Draw.run_valid {asks : Nat → Prop}
      (sourced : ∀ s count, asks count → inv s →
        (source s count).Each permitted here (fun out => Draw.UnitsOf M unitTy count out.1 ∧ inv out.2)
          onHalt)
      (decoded : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units,
        Draw.UnitsOf M unitTy decoder.count units →
          match decoder.decodeAt M fnTable units with
          | .ok (some v) => M.Valid τ v
          | .ok none => True
          | .error why => onHalt (blame why))
      (ended : onHalt exhausted) :
      ∀ {τ : V.Ty} (draw : Draw V fns unitTy τ) (s : ρ),
        (∀ count ∈ Draw.counts draw, asks count) → inv s →
        (draw.run M fnTable source blame exhausted s).Each permitted here
          (fun out => M.Valid τ out.1 ∧ inv out.2) onHalt
    | _, .decoded decoder, s, asked, holds => by
        unfold Draw.run
        have here_ : asks decoder.count := asked decoder.count List.mem_cons_self
        refine drawWithin_kept (units := Draw.UnitsOf M unitTy decoder.count)
          (fun s holds => sourced s decoder.count here_ holds) (fun us ok => ?_) ended
          decoder.draws s holds
        have given := decoded decoder us ok
        cases found : decoder.decodeAt M fnTable us with
        | ok value =>
            rw [found] at given
            cases value with
            | some v => exact given
            | none => trivial
        | error stop => rw [found] at given; exact given
    | _, .unit, s, asked, holds => by
        unfold Draw.run
        refine Process.Each.bind (sourced s 1 (asked 1 List.mem_cons_self) holds) fun out kept => ?_
        obtain ⟨⟨valid, one⟩, again⟩ := kept
        split
        · next u same =>
            rw [same] at valid
            exact ⟨valid u List.mem_cons_self, again⟩
        · next other =>
            exfalso
            cases shape : out.1 with
            | nil => rw [shape] at one; cases one
            | cons u rest =>
                cases rest with
                | nil => exact other u shape
                | cons _ _ => rw [shape] at one; cases one
    | _, .units count, s, asked, holds => by
        unfold Draw.run
        exact Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok)
          (fun out kept => ⟨⟨kept.1.1, fun n same => by cases same; exact kept.1.2⟩, kept.2⟩)
          (fun _ stop => stop) (sourced s count (asked count List.mem_cons_self) holds)
    | _, .bool index, s, asked, holds => by
        unfold Draw.run
        exact Process.Each.map _ (Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok)
          (fun _ kept => ⟨trivial, kept.2⟩) (fun _ stop => stop)
          (Draw.run_valid sourced decoded ended index s asked holds))
    | _, .empty _, _, _, holds =>
        ⟨⟨(fun _ inside => nomatch inside), fun _ same => by cases same; rfl⟩, holds⟩
    | _, .each _ count one, s, asked, holds => by
        unfold Draw.run
        exact Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok)
          (fun out kept => ⟨⟨kept.1.1, fun n same => by cases same; exact kept.1.2⟩, kept.2⟩)
          (fun _ stop => stop)
          (drawEach_kept (fun s holds => Draw.run_valid sourced decoded ended one s asked holds)
            count s holds)
    | _, .tuple _ parts, s, asked, holds => by
        unfold Draw.run
        exact Draws.run_valid sourced decoded ended parts s asked holds
  theorem Draws.run_valid {asks : Nat → Prop}
      (sourced : ∀ s count, asks count → inv s →
        (source s count).Each permitted here (fun out => Draw.UnitsOf M unitTy count out.1 ∧ inv out.2)
          onHalt)
      (decoded : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units,
        Draw.UnitsOf M unitTy decoder.count units →
          match decoder.decodeAt M fnTable units with
          | .ok (some v) => M.Valid τ v
          | .ok none => True
          | .error why => onHalt (blame why))
      (ended : onHalt exhausted) :
      ∀ {τs : Tys V.TypeKey} (draws : Draws V fns unitTy τs) (s : ρ),
        (∀ count ∈ Draws.counts draws, asks count) → inv s →
        (draws.run M fnTable source blame exhausted s).Each permitted here
          (fun out => Tys.Valid M.toCarriers τs out.1 ∧ inv out.2) onHalt
    | _, .nil, _, _, holds => ⟨trivial, holds⟩
    | _, .cons first others, s, asked, holds => by
        unfold Draws.run
        refine Process.Each.bind
          (Draw.run_valid sourced decoded ended first s
            (fun count inside => asked count (List.mem_append_left _ inside)) holds)
          fun head kept => ?_
        exact Process.Each.map _ (Process.Each.mono (fun _ _ ok => ok) (fun _ ok => ok)
          (fun rest more => ⟨⟨kept.1, more.1⟩, more.2⟩) (fun _ stop => stop)
          (Draws.run_valid sourced decoded ended others head.2
            (fun count inside => asked count (List.mem_append_right _ inside)) kept.2))
end

end

end Zkc.Core
