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

A coin's units are asked once: `Draw.reach` is the most units that a draw reads, and
`Draw.readFrom` reads its value from a list of units, the units of its reach, with what is
left. A decoder is tried on the units of one draw after another, up to its bound
(`readWithin`); at the bound the reading stops with the stop that it is given, which the
telling line makes `exhausted` at the coin's occurrence. A list that runs short stops
`undefined`, which a list of the reach's units never does (`Draw.readFrom_took`: a reading
takes at most the reach). `Draw.readFrom_valid` is what a reading gives on valid units: a
valid value of the draw's type; `Draw.readFrom_stops` is a condition on its stops.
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
  /-- **The most units that a draw reads**: a decoder its count at each of the draws of its
  bound; a unit one; the units of a draw their count; a Boolean its index's; a collection the
  count times one element's; a tuple the sum of its parts'. -/
  def Draw.reach {fns : List (FnHeader V)} {unitTy : V.Ty} :
      {τ : V.Ty} → Draw V fns unitTy τ → Nat
    | _, .decoded decoder => decoder.count * decoder.draws
    | _, .unit => 1
    | _, .units count => count
    | _, .bool index => Draw.reach index
    | _, .empty _ => 0
    | _, .each _ count one => count * Draw.reach one
    | _, .tuple _ parts => Draws.reach parts
  /-- The sum of the parts' reaches. -/
  def Draws.reach {fns : List (FnHeader V)} {unitTy : V.Ty} :
      {τs : Tys V.TypeKey} → Draws V fns unitTy τs → Nat
    | _, .nil => 0
    | _, .cons first others => Draw.reach first + Draws.reach others
end

end

section
variable {U A : Type}

/-- **The units of one draw from a list**: the first `count`, and the rest; `undefined` where
fewer are left. -/
def unitsFrom (units : List U) (count : Nat) : Except Stop (List U × List U) :=
  if count ≤ units.length then .ok (units.take count, units.drop count) else .error .undefined

/-- **The loop of draws**: a decoder on the units of one draw of a count after another, up to
a bound: the first value that it gives, and the units left; at the bound, the stop given. -/
def readWithin (count : Nat) (decode : List U → Except Stop (Option A)) (exhausted : Stop) :
    Nat → List U → Except Stop (A × List U)
  | 0, _ => .error exhausted
  | bound + 1, units =>
      match unitsFrom units count with
      | .error why => .error why
      | .ok out =>
          match decode out.1 with
          | .ok (some a) => .ok (a, out.2)
          | .ok none => readWithin count decode exhausted bound out.2
          | .error why => .error why

/-- A number of values, read one after another. -/
def readEach (one : List U → Except Stop (A × List U)) :
    Nat → List U → Except Stop (List A × List U)
  | 0, units => .ok ([], units)
  | count + 1, units =>
      match one units with
      | .error why => .error why
      | .ok first =>
          match readEach one count first.2 with
          | .error why => .error why
          | .ok rest => .ok (first.1 :: rest.1, rest.2)

theorem unitsFrom_ok {units : List U} {count : Nat} {out : List U × List U}
    (took : unitsFrom units count = .ok out) :
    out.1.length = count ∧ units = out.1 ++ out.2 := by
  unfold unitsFrom at took
  split at took
  · next enough =>
      cases took
      exact ⟨List.length_take_of_le enough, (List.take_append_drop _ _).symm⟩
  · cases took

theorem unitsFrom_error {units : List U} {count : Nat} {why : Stop}
    (failed : unitsFrom units count = .error why) : why = .undefined ∧ units.length < count := by
  unfold unitsFrom at failed
  split at failed
  · cases failed
  · next short =>
      cases failed
      exact ⟨rfl, Nat.lt_of_not_le short⟩

variable {valid : U → Prop} {value : A → Prop} {count : Nat}
  {decode : List U → Except Stop (Option A)} {exhausted : Stop}

/-- **What the loop of draws gives**: on units of a kind, where the decoder gives on the units
of one draw of that kind a value of a kind, a value of that kind, and units of the kind. -/
theorem readWithin_valid
    (decoded : ∀ taken a, (∀ u ∈ taken, valid u) → taken.length = count →
      decode taken = .ok (some a) → value a) :
    ∀ (bound : Nat) (units : List U) (out : A × List U), (∀ u ∈ units, valid u) →
      readWithin count decode exhausted bound units = .ok out →
        value out.1 ∧ ∀ u ∈ out.2, valid u
  | 0, _, _, _, read => by cases read
  | bound + 1, units, out, ok, read => by
      unfold readWithin at read
      split at read
      · cases read
      · next taken took =>
          obtain ⟨len, whole⟩ := unitsFrom_ok took
          have first : ∀ u ∈ taken.1, valid u :=
            fun u inside => ok u (whole ▸ List.mem_append_left _ inside)
          have rest : ∀ u ∈ taken.2, valid u :=
            fun u inside => ok u (whole ▸ List.mem_append_right _ inside)
          split at read
          · next a found =>
              cases read
              exact ⟨decoded taken.1 a first len found, rest⟩
          · exact readWithin_valid decoded bound taken.2 out rest read
          · cases read

/-- The loop of draws takes units from the front, at most its count at each draw of its
bound. -/
theorem readWithin_took :
    ∀ (bound : Nat) (units : List U) (out : A × List U),
      readWithin count decode exhausted bound units = .ok out →
        ∃ taken, units = taken ++ out.2 ∧ taken.length ≤ count * bound
  | 0, _, _, read => by cases read
  | bound + 1, units, out, read => by
      unfold readWithin at read
      split at read
      · cases read
      · next taken took =>
          obtain ⟨len, whole⟩ := unitsFrom_ok took
          split at read
          · cases read
            exact ⟨taken.1, whole, by rw [len, Nat.mul_succ]; omega⟩
          · obtain ⟨more, rest, few⟩ := readWithin_took bound taken.2 out read
            refine ⟨taken.1 ++ more, by rw [whole, rest, List.append_assoc], ?_⟩
            rw [List.length_append, len, Nat.mul_succ]
            omega
          · cases read

/-- **The stops of the loop of draws**: the stop of its bound, a stop of the decoder on the
units of one draw, or `undefined` where the units are fewer than its count at each draw of its
bound. -/
theorem readWithin_stops {P : Stop → Prop} (ended : P exhausted)
    (decodes : ∀ taken why, (∀ u ∈ taken, valid u) → taken.length = count →
      decode taken = .error why → P why) :
    ∀ (bound : Nat) (units : List U) (why : Stop), (∀ u ∈ units, valid u) →
      (units.length < count * bound → P .undefined) →
        readWithin count decode exhausted bound units = .error why → P why
  | 0, _, _, _, _, read => by cases read; exact ended
  | bound + 1, units, why, ok, short, read => by
      unfold readWithin at read
      split at read
      · next failed =>
          cases read
          obtain ⟨rfl, few⟩ := unitsFrom_error failed
          exact short (by rw [Nat.mul_succ]; omega)
      · next taken took =>
          obtain ⟨len, whole⟩ := unitsFrom_ok took
          have total : units.length = count + taken.2.length := by
            rw [whole, List.length_append, len]
          have first : ∀ u ∈ taken.1, valid u :=
            fun u inside => ok u (whole ▸ List.mem_append_left _ inside)
          have rest : ∀ u ∈ taken.2, valid u :=
            fun u inside => ok u (whole ▸ List.mem_append_right _ inside)
          split at read
          · cases read
          · exact readWithin_stops ended decodes bound taken.2 why rest
              (fun few => short (by rw [Nat.mul_succ]; omega)) read
          · next failed =>
              cases read
              exact decodes taken.1 _ first len failed

variable {one : List U → Except Stop (A × List U)}

/-- **What a number of readings gives**: values of a kind, as many as were asked, and units
of the kind. -/
theorem readEach_valid
    (each : ∀ units out, (∀ u ∈ units, valid u) → one units = .ok out →
      value out.1 ∧ ∀ u ∈ out.2, valid u) :
    ∀ (count : Nat) (units : List U) (out : List A × List U), (∀ u ∈ units, valid u) →
      readEach one count units = .ok out →
        (∀ a ∈ out.1, value a) ∧ out.1.length = count ∧ ∀ u ∈ out.2, valid u
  | 0, units, out, ok, read => by
      cases read
      exact ⟨fun _ inside => (nomatch inside), rfl, ok⟩
  | count + 1, units, out, ok, read => by
      unfold readEach at read
      split at read
      · cases read
      · next first found =>
          have head := each units first ok found
          split at read
          · cases read
          · next rest more =>
              cases read
              have tail := readEach_valid each count first.2 rest head.2 more
              refine ⟨fun a inside => ?_, congrArg (· + 1) tail.2.1, tail.2.2⟩
              rcases List.mem_cons.mp inside with rfl | later
              · exact head.1
              · exact tail.1 a later

/-- A number of readings take units from the front, at most as many times what one takes. -/
theorem readEach_took {reach : Nat}
    (each : ∀ units out, one units = .ok out →
      ∃ taken, units = taken ++ out.2 ∧ taken.length ≤ reach) :
    ∀ (count : Nat) (units : List U) (out : List A × List U),
      readEach one count units = .ok out →
        ∃ taken, units = taken ++ out.2 ∧ taken.length ≤ count * reach
  | 0, units, out, read => by
      cases read
      exact ⟨[], rfl, Nat.zero_le _⟩
  | count + 1, units, out, read => by
      unfold readEach at read
      split at read
      · cases read
      · next first found =>
          obtain ⟨head, whole, few⟩ := each units first found
          split at read
          · cases read
          · next rest more =>
              cases read
              obtain ⟨tail, later, fewer⟩ := readEach_took each count first.2 rest more
              refine ⟨head ++ tail, by rw [whole, later, List.append_assoc], ?_⟩
              rw [List.length_append, Nat.succ_mul]
              omega

/-- **The stops of a number of readings**: a stop of one, where one's stop for too few units
is the stop for too few of them all. -/
theorem readEach_stops {P : Stop → Prop} {reach : Nat}
    (took : ∀ units out, one units = .ok out →
      ∃ taken, units = taken ++ out.2 ∧ taken.length ≤ reach)
    (each : ∀ units why, (∀ u ∈ units, valid u) → (units.length < reach → P .undefined) →
      one units = .error why → P why) :
    ∀ (count : Nat) (units : List U) (why : Stop), (∀ u ∈ units, valid u) →
      (units.length < count * reach → P .undefined) →
        readEach one count units = .error why → P why
  | 0, _, _, _, _, read => by cases read
  | count + 1, units, why, ok, short, read => by
      unfold readEach at read
      split at read
      · next failed =>
          cases read
          exact each units _ ok (fun few => short (by rw [Nat.succ_mul]; omega)) failed
      · next first found =>
          obtain ⟨head, whole, few⟩ := took units first found
          have total : units.length = head.length + first.2.length := by
            rw [whole, List.length_append]
          split at read
          · next failed =>
              cases read
              exact readEach_stops took each count first.2 _
                (fun u inside => ok u (whole ▸ List.mem_append_right _ inside))
                (fun fewer => short (by rw [Nat.succ_mul]; omega)) failed
          · cases read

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

variable (fnTable : FnTable M fns) (exhausted : Stop)

mutual
  /-- **The reading of a draw**, at a model, from a list of units: the value, and the units
  left. A decoder that gives nothing at its bound stops `exhausted`; a stop of a decoder's
  function is the stop; a list that runs short stops `undefined`. -/
  def Draw.readFrom : {τ : V.Ty} → Draw V fns unitTy τ → List (M.Val unitTy) →
      Except Stop (M.Val τ × List (M.Val unitTy))
    | _, .decoded decoder, units =>
        readWithin decoder.count (decoder.decodeAt M fnTable) exhausted decoder.draws units
    | _, .unit, units =>
        match units with
        | u :: rest => .ok (u, rest)
        | [] => .error .undefined
    | _, .units count, units => unitsFrom units count
    | _, .bool index, units =>
        match Draw.readFrom index units with
        | .ok out => .ok (decide (out.1 = 1), out.2)
        | .error why => .error why
    | _, .empty _, units => .ok ([], units)
    | _, .each _ count one, units => readEach (fun units => Draw.readFrom one units) count units
    | _, .tuple _ parts, units => Draws.readFrom parts units
  def Draws.readFrom : {τs : Tys V.TypeKey} → Draws V fns unitTy τs → List (M.Val unitTy) →
      Except Stop (τs.Val M.toCarriers × List (M.Val unitTy))
    | _, .nil, units => .ok ((), units)
    | _, .cons first others, units =>
        match Draw.readFrom first units with
        | .error why => .error why
        | .ok head =>
            match Draws.readFrom others head.2 with
            | .error why => .error why
            | .ok rest => .ok ((head.1, rest.1), rest.2)
end

/-- **A draw's value on the units of a coin**, or its stop. -/
def Draw.read {τ : V.Ty} (draw : Draw V fns unitTy τ) (units : List (M.Val unitTy)) :
    Except Stop (M.Val τ) :=
  match draw.readFrom M fnTable exhausted units with
  | .ok out => .ok out.1
  | .error why => .error why

variable {fnTable exhausted}

/-- The units of one draw of a count: each valid, and as many as were asked. -/
def Draw.UnitsOf (unitTy : V.Ty) (count : Nat) (units : List (M.Val unitTy)) : Prop :=
  (∀ u ∈ units, M.Valid unitTy u) ∧ units.length = count

mutual
  /-- **What a reading gives on valid units**: with decoders that on the valid units of one
  draw give a valid value, a valid value of the draw's type, and valid units left. -/
  theorem Draw.readFrom_valid
      (decoded : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units v,
        Draw.UnitsOf M unitTy decoder.count units →
          decoder.decodeAt M fnTable units = .ok (some v) → M.Valid τ v) :
      ∀ {τ : V.Ty} (draw : Draw V fns unitTy τ) (units : List (M.Val unitTy))
        (out : M.Val τ × List (M.Val unitTy)),
        (∀ u ∈ units, M.Valid unitTy u) → draw.readFrom M fnTable exhausted units = .ok out →
          M.Valid τ out.1 ∧ ∀ u ∈ out.2, M.Valid unitTy u
    | _, .decoded decoder, units, out, ok, read => by
        unfold Draw.readFrom at read
        exact readWithin_valid
          (fun taken a first len found => decoded decoder taken a ⟨first, len⟩ found)
          decoder.draws units out ok read
    | _, .unit, units, out, ok, read => by
        unfold Draw.readFrom at read
        cases units with
        | nil => cases read
        | cons u rest =>
            cases read
            exact ⟨ok u List.mem_cons_self, fun v inside => ok v (List.mem_cons_of_mem _ inside)⟩
    | _, .units count, units, out, ok, read => by
        unfold Draw.readFrom at read
        obtain ⟨len, whole⟩ := unitsFrom_ok read
        exact ⟨⟨fun u inside => ok u (whole ▸ List.mem_append_left _ inside),
          fun n same => by cases same; exact len⟩,
          fun u inside => ok u (whole ▸ List.mem_append_right _ inside)⟩
    | _, .bool index, units, out, ok, read => by
        unfold Draw.readFrom at read
        split at read
        · next inner found =>
            cases read
            exact ⟨trivial, (Draw.readFrom_valid decoded index units inner ok found).2⟩
        · cases read
    | _, .empty _, units, out, ok, read => by
        unfold Draw.readFrom at read
        cases read
        exact ⟨⟨fun _ inside => (nomatch inside), fun _ same => by cases same; rfl⟩, ok⟩
    | _, .each _ count one, units, out, ok, read => by
        unfold Draw.readFrom at read
        obtain ⟨each, len, rest⟩ := readEach_valid
          (fun units out ok found => Draw.readFrom_valid decoded one units out ok found)
          count units out ok read
        exact ⟨⟨each, fun n same => by cases same; exact len⟩, rest⟩
    | _, .tuple _ parts, units, out, ok, read => by
        unfold Draw.readFrom at read
        exact Draws.readFrom_valid decoded parts units out ok read
  theorem Draws.readFrom_valid
      (decoded : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units v,
        Draw.UnitsOf M unitTy decoder.count units →
          decoder.decodeAt M fnTable units = .ok (some v) → M.Valid τ v) :
      ∀ {τs : Tys V.TypeKey} (draws : Draws V fns unitTy τs) (units : List (M.Val unitTy))
        (out : τs.Val M.toCarriers × List (M.Val unitTy)),
        (∀ u ∈ units, M.Valid unitTy u) → draws.readFrom M fnTable exhausted units = .ok out →
          Tys.Valid M.toCarriers τs out.1 ∧ ∀ u ∈ out.2, M.Valid unitTy u
    | _, .nil, units, out, ok, read => by
        unfold Draws.readFrom at read
        cases read
        exact ⟨trivial, ok⟩
    | _, .cons first others, units, out, ok, read => by
        unfold Draws.readFrom at read
        split at read
        · cases read
        · next head found =>
            have here_ := Draw.readFrom_valid decoded first units head ok found
            split at read
            · cases read
            · next rest more =>
                cases read
                have later := Draws.readFrom_valid decoded others head.2 rest here_.2 more
                exact ⟨⟨here_.1, later.1⟩, later.2⟩
end

mutual
  /-- **A reading takes units from the front, at most its draw's reach.** -/
  theorem Draw.readFrom_took :
      ∀ {τ : V.Ty} (draw : Draw V fns unitTy τ) (units : List (M.Val unitTy))
        (out : M.Val τ × List (M.Val unitTy)),
        draw.readFrom M fnTable exhausted units = .ok out →
          ∃ taken, units = taken ++ out.2 ∧ taken.length ≤ Draw.reach draw
    | _, .decoded decoder, units, out, read => by
        unfold Draw.readFrom at read
        exact readWithin_took decoder.draws units out read
    | _, .unit, units, out, read => by
        unfold Draw.readFrom at read
        cases units with
        | nil => cases read
        | cons u rest => cases read; exact ⟨[u], rfl, Nat.le_refl _⟩
    | _, .units count, units, out, read => by
        unfold Draw.readFrom at read
        obtain ⟨len, whole⟩ := unitsFrom_ok read
        exact ⟨out.1, whole, Nat.le_of_eq len⟩
    | _, .bool index, units, out, read => by
        unfold Draw.readFrom at read
        split at read
        · next inner found =>
            cases read
            exact Draw.readFrom_took index units inner found
        · cases read
    | _, .empty _, units, out, read => by
        unfold Draw.readFrom at read
        cases read
        exact ⟨[], rfl, Nat.le_refl _⟩
    | _, .each _ count one, units, out, read => by
        unfold Draw.readFrom at read
        exact readEach_took (fun units out found => Draw.readFrom_took one units out found)
          count units out read
    | _, .tuple _ parts, units, out, read => by
        unfold Draw.readFrom at read
        exact Draws.readFrom_took parts units out read
  theorem Draws.readFrom_took :
      ∀ {τs : Tys V.TypeKey} (draws : Draws V fns unitTy τs) (units : List (M.Val unitTy))
        (out : τs.Val M.toCarriers × List (M.Val unitTy)),
        draws.readFrom M fnTable exhausted units = .ok out →
          ∃ taken, units = taken ++ out.2 ∧ taken.length ≤ Draws.reach draws
    | _, .nil, units, out, read => by
        unfold Draws.readFrom at read
        cases read
        exact ⟨[], rfl, Nat.le_refl _⟩
    | _, .cons first others, units, out, read => by
        unfold Draws.readFrom at read
        split at read
        · cases read
        · next head found =>
            obtain ⟨front, whole, few⟩ := Draw.readFrom_took first units head found
            split at read
            · cases read
            · next rest more =>
                cases read
                obtain ⟨back, later, fewer⟩ := Draws.readFrom_took others head.2 rest more
                refine ⟨front ++ back, by rw [whole, later, List.append_assoc], ?_⟩
                show (front ++ back).length ≤ Draw.reach first + Draws.reach others
                rw [List.length_append]
                omega
end

variable {valid : M.Val unitTy → Prop}

mutual
  /-- **The stops of a reading**, on units of a kind: `exhausted`, a stop of a decoder's
  function on the units of one draw of that kind, or `undefined` where the units are fewer
  than the draw's reach. -/
  theorem Draw.readFrom_stops {P : Stop → Prop} (ended : P exhausted)
      (decoders : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units why,
        (∀ u ∈ units, valid u) → units.length = decoder.count →
          decoder.decodeAt M fnTable units = .error why → P why) :
      ∀ {τ : V.Ty} (draw : Draw V fns unitTy τ) (units : List (M.Val unitTy)) (why : Stop),
        (∀ u ∈ units, valid u) → (units.length < Draw.reach draw → P .undefined) →
          draw.readFrom M fnTable exhausted units = .error why → P why
    | _, .decoded decoder, units, why, ok, short, read => by
        unfold Draw.readFrom at read
        exact readWithin_stops ended
          (fun taken why first len failed => decoders decoder taken why first len failed)
          decoder.draws units why ok short read
    | _, .unit, units, why, ok, short, read => by
        unfold Draw.readFrom at read
        cases units with
        | nil => cases read; exact short Nat.zero_lt_one
        | cons u rest => cases read
    | _, .units count, units, why, ok, short, read => by
        unfold Draw.readFrom at read
        obtain ⟨rfl, few⟩ := unitsFrom_error read
        exact short few
    | _, .bool index, units, why, ok, short, read => by
        unfold Draw.readFrom at read
        split at read
        · cases read
        · next failed =>
            cases read
            exact Draw.readFrom_stops ended decoders index units _ ok short failed
    | _, .empty _, units, why, ok, short, read => by
        unfold Draw.readFrom at read
        cases read
    | _, .each _ count one, units, why, ok, short, read => by
        unfold Draw.readFrom at read
        exact readEach_stops
          (fun units out found => Draw.readFrom_took M one units out found)
          (fun units why ok few failed =>
            Draw.readFrom_stops ended decoders one units why ok few failed)
          count units why ok short read
    | _, .tuple _ parts, units, why, ok, short, read => by
        unfold Draw.readFrom at read
        exact Draws.readFrom_stops ended decoders parts units why ok short read
  theorem Draws.readFrom_stops {P : Stop → Prop} (ended : P exhausted)
      (decoders : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units why,
        (∀ u ∈ units, valid u) → units.length = decoder.count →
          decoder.decodeAt M fnTable units = .error why → P why) :
      ∀ {τs : Tys V.TypeKey} (draws : Draws V fns unitTy τs) (units : List (M.Val unitTy))
        (why : Stop), (∀ u ∈ units, valid u) →
          (units.length < Draws.reach draws → P .undefined) →
            draws.readFrom M fnTable exhausted units = .error why → P why
    | _, .nil, units, why, ok, short, read => by
        unfold Draws.readFrom at read
        cases read
    | _, .cons first others, units, why, ok, short, read => by
        unfold Draws.readFrom at read
        have reach : Draws.reach (.cons first others) =
            Draw.reach first + Draws.reach others := rfl
        split at read
        · next failed =>
            cases read
            exact Draw.readFrom_stops ended decoders first units _ ok
              (fun few => short (by omega)) failed
        · next head found =>
            obtain ⟨front, whole, few⟩ := Draw.readFrom_took M first units head found
            have total : units.length = front.length + head.2.length := by
              rw [whole, List.length_append]
            split at read
            · next failed =>
                cases read
                exact Draws.readFrom_stops ended decoders others head.2 _
                  (fun u inside => ok u (whole ▸ List.mem_append_right _ inside))
                  (fun fewer => short (by omega)) failed
            · cases read
end

/-- What a draw's value is on valid units. -/
theorem Draw.read_valid
    (decoded : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units v,
      Draw.UnitsOf M unitTy decoder.count units →
        decoder.decodeAt M fnTable units = .ok (some v) → M.Valid τ v)
    {τ : V.Ty} (draw : Draw V fns unitTy τ) {units : List (M.Val unitTy)} {v : M.Val τ}
    (ok : ∀ u ∈ units, M.Valid unitTy u) (read : draw.read M fnTable exhausted units = .ok v) :
    M.Valid τ v := by
  unfold Draw.read at read
  split at read
  · next out found =>
      cases read
      exact (Draw.readFrom_valid M decoded draw units out ok found).1
  · cases read

/-- **The stops of a draw's value**, on units of a kind: `exhausted`, a stop of a decoder's
function on the units of one draw of that kind, or `undefined` where the units are fewer than
the draw's reach. -/
theorem Draw.read_stops {P : Stop → Prop} (ended : P exhausted)
    (decoders : ∀ {τ : V.Ty} (decoder : Decoder V fns unitTy τ) units why,
      (∀ u ∈ units, valid u) → units.length = decoder.count →
        decoder.decodeAt M fnTable units = .error why → P why)
    {τ : V.Ty} (draw : Draw V fns unitTy τ) {units : List (M.Val unitTy)} {why : Stop}
    (ok : ∀ u ∈ units, valid u) (short : units.length < Draw.reach draw → P .undefined)
    (read : draw.read M fnTable exhausted units = .error why) : P why := by
  unfold Draw.read at read
  split at read
  · cases read
  · next failed =>
      cases read
      exact Draw.readFrom_stops M ended decoders draw units _ ok short failed

end

end Zkc.Core
