module

public import Zkc.Core.Scheme.Refs
public import Zkc.Core.Process.Each

@[expose] public section

/-!
How a value of a law is drawn from units.

A suite gives a source of units, a draw at a time, and decoders: a decoder reads the units of
one draw and gives a value, or nothing, which asks for the next draw. A draw of a value is a
tree (`Draw`), which the resolution builds from the coin's law and type: a decoder; the units
as they are, where the type is the suite's unit or a sized collection of it; a Boolean as an
index below two; a sized collection element by element; a tuple component by component.

`Draw.run` is the schedule, once: over a source of units that is a process of any signature,
so a source that computes and a source that asks are two arguments of one definition. A
decoder is tried on one draw after another, up to its bound (`drawWithin`); at the bound the
schedule stops with the stop that it is given, which the telling line makes `exhausted` at the
coin's occurrence.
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
  /-- **How a value of a type is drawn** from units of the type `unitTy`. -/
  inductive Draw (V : Vocabulary) (fns : List (FnHeader V)) (unitTy : V.Ty) : V.Ty → Type where
    /-- By a decoder, one draw after another up to its bound. -/
    | decoded {τ : V.Ty} (decoder : Decoder V fns unitTy τ) : Draw V fns unitTy τ
    /-- One unit, as it is drawn. -/
    | unit : Draw V fns unitTy unitTy
    /-- The units of one draw, as they are drawn. -/
    | units (count : Nat) : Draw V fns unitTy (.seq unitTy (some count))
    /-- A Boolean, as an index below two. -/
    | bool (index : Draw V fns unitTy (.fin 2)) : Draw V fns unitTy .bool
    /-- A collection of no element. -/
    | empty (item : V.Ty) : Draw V fns unitTy (.seq item (some 0))
    /-- A sized collection, element by element. -/
    | each (item : V.Ty) (count : Nat) (one : Draw V fns unitTy item) :
        Draw V fns unitTy (.seq item (some count))
    /-- A tuple, component by component. -/
    | tuple (items : Tys V.TypeKey) (parts : Draws V fns unitTy items) :
        Draw V fns unitTy (.tuple items)
  inductive Draws (V : Vocabulary) (fns : List (FnHeader V)) (unitTy : V.Ty) :
      Tys V.TypeKey → Type where
    | nil : Draws V fns unitTy .nil
    | cons {head : V.Ty} {rest : Tys V.TypeKey} (first : Draw V fns unitTy head)
        (others : Draws V fns unitTy rest) : Draws V fns unitTy (.cons head rest)
end

mutual
  /-- The counts of units that the draws of a tree ask a source for. -/
  def Draw.counts {fns : List (FnHeader V)} {unitTy : V.Ty} :
      {τ : V.Ty} → Draw V fns unitTy τ → List Nat
    | _, .decoded decoder => [decoder.count]
    | _, .unit => [1]
    | _, .units count => [count]
    | _, .bool index => index.counts
    | _, .empty _ => []
    | _, .each _ _ one => one.counts
    | _, .tuple _ parts => parts.counts
  def Draws.counts {fns : List (FnHeader V)} {unitTy : V.Ty} :
      {τs : Tys V.TypeKey} → Draws V fns unitTy τs → List Nat
    | _, .nil => []
    | _, .cons first others => first.counts ++ others.counts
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

/-- **A condition on the effects and the stops of the loop of draws**, from the same of its
source, of its decoder's stops and of its last stop. -/
theorem drawWithin_each {source : ρ → Process S H (List U × ρ)}
    {decode : List U → Except H (Option A)} {exhausted : H}
    (sourced : ∀ s, (source s).Each permitted here (fun _ => True) onHalt)
    (decoded : ∀ units why, decode units = .error why → onHalt why) (ended : onHalt exhausted) :
    ∀ (bound : Nat) (s : ρ),
      (drawWithin source decode exhausted bound s).Each permitted here (fun _ => True) onHalt
  | 0, _ => ended
  | bound + 1, s => by
      unfold drawWithin
      refine Process.Each.bind (sourced s) fun out _ => ?_
      split
      · trivial
      · exact drawWithin_each sourced decoded ended bound out.2
      · next why failed => exact decoded _ why failed

/-- And of values drawn one after another. -/
theorem drawEach_each {one : ρ → Process S H (A × ρ)}
    (each : ∀ s, (one s).Each permitted here (fun _ => True) onHalt) :
    ∀ (count : Nat) (s : ρ),
      (drawEach one count s).Each permitted here (fun _ => True) onHalt
  | 0, _ => trivial
  | count + 1, s => by
      unfold drawEach
      exact Process.Each.bind (each s) fun first _ =>
        Process.Each.map _ (drawEach_each each count first.2)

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
    | _, .bool index, s => (index.run s).map fun out => (decide (out.1 = 1), out.2)
    | _, .empty _, s => .done ([], s)
    | _, .each _ count one, s => drawEach (fun s => one.run s) count s
    | _, .tuple _ parts, s => parts.run s
  def Draws.run : {τs : Tys V.TypeKey} → Draws V fns unitTy τs → ρ →
      Process S H (τs.Val M.toCarriers × ρ)
    | _, .nil, s => .done ((), s)
    | _, .cons first others, s =>
        (first.run s).bind fun head =>
          (others.run head.2).map fun rest => ((head.1, rest.1), rest.2)
end

variable {fnTable source blame exhausted}
  {permitted : ∀ op, S.Reply op → Prop} {here : S.Op → Prop} {onHalt : H → Prop}

mutual
  /-- **A condition on the effects and the stops of a draw's schedule**, from the same of its
  source, of the stops of its decoders' functions, and of its two stops of its own. -/
  theorem Draw.run_each
      (sourced : ∀ s count, (source s count).Each permitted here (fun _ => True) onHalt)
      (decoded : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units why,
        decoder.decodeAt M fnTable units = .error why → onHalt (blame why))
      (undefined : onHalt (blame .undefined)) (ended : onHalt exhausted) :
      ∀ {τ : V.Ty} (draw : Draw V fns unitTy τ) (s : ρ),
        (draw.run M fnTable source blame exhausted s).Each permitted here (fun _ => True) onHalt
    | _, .decoded decoder, s => by
        unfold Draw.run
        refine drawWithin_each (fun s => sourced s decoder.count)
          (fun units why failed => ?_) ended decoder.draws s
        cases found : decoder.decodeAt M fnTable units with
        | ok value => rw [found] at failed; cases failed
        | error stop =>
            rw [found] at failed
            cases failed
            exact decoded decoder units stop found
    | _, .unit, s => by
        unfold Draw.run
        refine Process.Each.bind (sourced s 1) fun out _ => ?_
        split
        · trivial
        · exact undefined
    | _, .units count, s => by
        unfold Draw.run
        exact sourced s count
    | _, .bool index, s => by
        unfold Draw.run
        exact Process.Each.map _ (Draw.run_each sourced decoded undefined ended index s)
    | _, .empty _, _ => trivial
    | _, .each _ count one, s => by
        unfold Draw.run
        exact drawEach_each
          (fun s => Draw.run_each sourced decoded undefined ended one s) count s
    | _, .tuple _ parts, s => by
        unfold Draw.run
        exact Draws.run_each sourced decoded undefined ended parts s
  theorem Draws.run_each
      (sourced : ∀ s count, (source s count).Each permitted here (fun _ => True) onHalt)
      (decoded : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units why,
        decoder.decodeAt M fnTable units = .error why → onHalt (blame why))
      (undefined : onHalt (blame .undefined)) (ended : onHalt exhausted) :
      ∀ {τs : Tys V.TypeKey} (draws : Draws V fns unitTy τs) (s : ρ),
        (draws.run M fnTable source blame exhausted s).Each permitted here (fun _ => True)
          onHalt
    | _, .nil, _ => trivial
    | _, .cons first others, s => by
        unfold Draws.run
        exact Process.Each.bind (Draw.run_each sourced decoded undefined ended first s)
          fun head _ =>
            Process.Each.map _ (Draws.run_each sourced decoded undefined ended others head.2)
end

end

end Zkc.Core
