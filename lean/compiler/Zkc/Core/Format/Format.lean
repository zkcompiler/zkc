module

public import Zkc.Core.Program.Vocabulary

@[expose] public section

/-!
Formats: how a value is written as units and read back.

A format of a type has a writer and a reader over a type of units, and each may refuse: a
writer where a value has no encoding (a natural that does not fit) or where a member that it
calls stops, a reader where the units are no encoding. Its law has two directions, stated
apart because each follows from the same direction of its parts: *reads back* (what the writer
wrote, followed by any units, is read as the value and those units), and *only what was
written* (what the reader accepts is a value of the domain and the units that the writer gives
for it). The ways of building a format here (a number below a bound, a Boolean, a pair, a
collection of a size and one behind its length) keep both, and they keep a condition on the
units that are written. `Writes` is the writer's half of *reads back* with that condition: a
value of the domain is written, with units that meet it; the ways of building keep it too.
-/

namespace Zkc.Core

/-- A format of a type over units `U`, with refusals `E`: a writer and a reader, which gives
the value at the front of the units and the units after it. -/
structure Format (E U A : Type) where
  write : A → Except E (List U)
  read : List U → Except E (A × List U)

namespace Format

variable {E U A B : Type}

/-- **Reads back**: for a value of the domain the writer gives units, and the reader on those
units followed by any others gives the value and the others. -/
def ReadsBack (valid : A → Prop) (f : Format E U A) : Prop :=
  ∀ a, valid a → ∃ units, f.write a = .ok units ∧ ∀ rest, f.read (units ++ rest) = .ok (a, rest)

/-- **Only what was written**: when the reader gives a value and the units after it, the value
is of the domain and the units taken are what the writer gives for it. -/
def OnlyWritten (valid : A → Prop) (f : Format E U A) : Prop :=
  ∀ units a rest, f.read units = .ok (a, rest) →
    valid a ∧ ∃ written, f.write a = .ok written ∧ units = written ++ rest

/-- Every unit that the writer gives for a value of the domain meets a condition (for a format
of bytes: it is below `256`). -/
def WritesUnits (unit : U → Prop) (valid : A → Prop) (f : Format E U A) : Prop :=
  ∀ a units, valid a → f.write a = .ok units → ∀ u, u ∈ units → unit u

/-- **Writes**: for a value of the domain the writer gives units, each of which meets a
condition. What `ReadsBack` says of the writer, with what `WritesUnits` says of its units. -/
def Writes (unit : U → Prop) (valid : A → Prop) (f : Format E U A) : Prop :=
  ∀ a, valid a → ∃ units, f.write a = .ok units ∧ ∀ u, u ∈ units → unit u

/-- Every refusal of the writer and of the reader meets a condition. -/
def Refuses (ok : E → Prop) (f : Format E U A) : Prop :=
  (∀ a e, f.write a = .error e → ok e) ∧ ∀ units e, f.read units = .error e → ok e

/-- The two directions of a format's law on a domain. -/
structure Lawful (valid : A → Prop) (f : Format E U A) : Prop where
  readsBack : f.ReadsBack valid
  onlyWritten : f.OnlyWritten valid

/-! ## A number below a bound -/

/-- A leaf of naturals, at a bound: the writer refuses a number that is not below the bound
with `unfit`, and the reader refuses one with `refuse`, whatever the leaf does there. -/
def bounded (leaf : Format E U Nat) (bound : Nat) (unfit refuse : E) : Format E U Nat where
  write n := if n < bound then leaf.write n else .error unfit
  read units :=
    match leaf.read units with
    | .ok (n, rest) => if n < bound then .ok (n, rest) else .error refuse
    | .error e => .error e

theorem bounded_readsBack {leaf : Format E U Nat} {bound : Nat} {unfit refuse : E}
    (h : leaf.ReadsBack (· < bound)) : (bounded leaf bound unfit refuse).ReadsBack (· < bound) := by
  intro n below
  obtain ⟨units, wrote, reads⟩ := h n below
  refine ⟨units, ?_, fun rest => ?_⟩
  · simp only [bounded, ite_eq_left below, wrote]
  · simp only [bounded, reads rest, ite_eq_left below]

theorem bounded_onlyWritten {leaf : Format E U Nat} {bound : Nat} {unfit refuse : E}
    {valid : Nat → Prop} (h : leaf.OnlyWritten valid) :
    (bounded leaf bound unfit refuse).OnlyWritten (· < bound) := by
  intro units n rest got
  simp only [bounded] at got
  cases given : leaf.read units with
  | error e => rw [given] at got; cases got
  | ok p =>
      obtain ⟨m, after⟩ := p
      rw [given] at got
      dsimp only at got
      by_cases below : m < bound
      · rw [ite_eq_left below] at got
        cases got
        obtain ⟨_, written, wrote, same⟩ := h units n rest given
        exact ⟨below, written, by simp only [bounded, ite_eq_left below, wrote], same⟩
      · rw [ite_eq_right below] at got
        cases got

theorem bounded_writesUnits {leaf : Format E U Nat} {bound : Nat} {unfit refuse : E}
    {unit : U → Prop} (h : leaf.WritesUnits unit (· < bound)) :
    (bounded leaf bound unfit refuse).WritesUnits unit (· < bound) := by
  intro n units below wrote
  simp only [bounded, ite_eq_left below] at wrote
  exact h n units below wrote

/-! ## A Boolean, as a number below two -/

/-- A Boolean as the number `0` or `1` of a format of naturals; another number is refused. -/
def bool (nat : Format E U Nat) (refuse : E) : Format E U Bool where
  write b := nat.write (if b then 1 else 0)
  read units :=
    match nat.read units with
    | .ok (n, rest) => if n = 0 then .ok (false, rest) else if n = 1 then .ok (true, rest)
        else .error refuse
    | .error e => .error e

theorem bool_readsBack {nat : Format E U Nat} {refuse : E} (h : nat.ReadsBack (· < 2)) :
    (bool nat refuse).ReadsBack (fun _ => True) := by
  intro b _
  cases b with
  | false =>
      obtain ⟨units, wrote, reads⟩ := h 0 (by decide)
      exact ⟨units, wrote, fun rest => by simp only [bool, reads rest, ite_eq_left]⟩
  | true =>
      obtain ⟨units, wrote, reads⟩ := h 1 (by decide)
      refine ⟨units, wrote, fun rest => ?_⟩
      simp only [bool, reads rest]
      rfl

theorem bool_onlyWritten {nat : Format E U Nat} {refuse : E} {valid : Nat → Prop}
    (h : nat.OnlyWritten valid) : (bool nat refuse).OnlyWritten (fun _ => True) := by
  intro units b rest got
  simp only [bool] at got
  cases given : nat.read units with
  | error e => rw [given] at got; cases got
  | ok p =>
      obtain ⟨n, after⟩ := p
      rw [given] at got
      dsimp only at got
      obtain ⟨_, written, wrote, same⟩ := h units n after given
      by_cases zero : n = 0
      · rw [ite_eq_left zero] at got
        cases got
        exact ⟨trivial, written, by subst zero; exact wrote, same⟩
      · rw [ite_eq_right zero] at got
        by_cases one : n = 1
        · rw [ite_eq_left one] at got
          cases got
          exact ⟨trivial, written, by subst one; exact wrote, same⟩
        · rw [ite_eq_right one] at got
          cases got

theorem bool_writesUnits {nat : Format E U Nat} {refuse : E} {unit : U → Prop}
    (h : nat.WritesUnits unit (· < 2)) : (bool nat refuse).WritesUnits unit (fun _ => True) := by
  intro b units _ wrote
  cases b with
  | false => exact h 0 units (by decide) wrote
  | true => exact h 1 units (by decide) wrote

/-! ## Nothing, and a pair -/

/-- The format of the one value of `Unit`: no unit. -/
def unit : Format E U Unit where
  write _ := .ok []
  read units := .ok ((), units)

theorem unit_readsBack : (unit : Format E U Unit).ReadsBack (fun _ => True) :=
  fun _ _ => ⟨[], rfl, fun _ => rfl⟩

theorem unit_onlyWritten : (unit : Format E U Unit).OnlyWritten (fun _ => True) := by
  intro units a rest got
  cases got
  exact ⟨trivial, [], rfl, rfl⟩

theorem unit_writesUnits {unitOk : U → Prop} :
    (unit : Format E U Unit).WritesUnits unitOk (fun _ => True) := by
  intro _ units _ wrote
  cases wrote
  exact fun _ inside => nomatch inside

/-- A pair: its first component, then its second. -/
def pair (fa : Format E U A) (fb : Format E U B) : Format E U (A × B) where
  write p :=
    match fa.write p.1 with
    | .error e => .error e
    | .ok first =>
        match fb.write p.2 with
        | .error e => .error e
        | .ok second => .ok (first ++ second)
  read units :=
    match fa.read units with
    | .error e => .error e
    | .ok (a, mid) =>
        match fb.read mid with
        | .error e => .error e
        | .ok (b, rest) => .ok ((a, b), rest)

theorem pair_readsBack {fa : Format E U A} {fb : Format E U B} {va : A → Prop} {vb : B → Prop}
    (ha : fa.ReadsBack va) (hb : fb.ReadsBack vb) :
    (pair fa fb).ReadsBack (fun p => va p.1 ∧ vb p.2) := by
  intro p valid
  obtain ⟨first, wroteA, readsA⟩ := ha p.1 valid.1
  obtain ⟨second, wroteB, readsB⟩ := hb p.2 valid.2
  refine ⟨first ++ second, by simp only [pair, wroteA, wroteB], fun rest => ?_⟩
  simp only [pair, List.append_assoc, readsA (second ++ rest), readsB rest]

theorem pair_onlyWritten {fa : Format E U A} {fb : Format E U B} {va : A → Prop}
    {vb : B → Prop} (ha : fa.OnlyWritten va) (hb : fb.OnlyWritten vb) :
    (pair fa fb).OnlyWritten (fun p => va p.1 ∧ vb p.2) := by
  intro units p rest got
  simp only [pair] at got
  cases givenA : fa.read units with
  | error e => rw [givenA] at got; cases got
  | ok pa =>
      obtain ⟨a, mid⟩ := pa
      rw [givenA] at got
      dsimp only at got
      cases givenB : fb.read mid with
      | error e => rw [givenB] at got; cases got
      | ok pb =>
          obtain ⟨b, after⟩ := pb
          rw [givenB] at got
          cases got
          obtain ⟨validA, first, wroteA, sameA⟩ := ha units a mid givenA
          obtain ⟨validB, second, wroteB, sameB⟩ := hb mid b rest givenB
          exact ⟨⟨validA, validB⟩, first ++ second, by simp only [pair, wroteA, wroteB],
            by rw [sameA, sameB, List.append_assoc]⟩

theorem pair_writesUnits {fa : Format E U A} {fb : Format E U B} {va : A → Prop}
    {vb : B → Prop} {unitOk : U → Prop} (ha : fa.WritesUnits unitOk va)
    (hb : fb.WritesUnits unitOk vb) :
    (pair fa fb).WritesUnits unitOk (fun p => va p.1 ∧ vb p.2) := by
  intro p units valid wrote
  simp only [pair] at wrote
  cases wroteA : fa.write p.1 with
  | error e => rw [wroteA] at wrote; cases wrote
  | ok first =>
      rw [wroteA] at wrote
      dsimp only at wrote
      cases wroteB : fb.write p.2 with
      | error e => rw [wroteB] at wrote; cases wrote
      | ok second =>
          rw [wroteB] at wrote
          cases wrote
          intro u inside
          rcases List.mem_append.mp inside with inFirst | inSecond
          · exact ha p.1 first valid.1 wroteA u inFirst
          · exact hb p.2 second valid.2 wroteB u inSecond

/-! ## Collections -/

/-- The elements of a list written one after another. -/
def writeAll (f : Format E U A) : List A → Except E (List U)
  | [] => .ok []
  | a :: rest =>
      match f.write a with
      | .error e => .error e
      | .ok first =>
          match writeAll f rest with
          | .error e => .error e
          | .ok others => .ok (first ++ others)

/-- A given number of elements read one after another. -/
def readMany (f : Format E U A) : Nat → List U → Except E (List A × List U)
  | 0, units => .ok ([], units)
  | count + 1, units =>
      match f.read units with
      | .error e => .error e
      | .ok (a, mid) =>
          match readMany f count mid with
          | .error e => .error e
          | .ok (others, rest) => .ok (a :: others, rest)

theorem readMany_writeAll {f : Format E U A} {valid : A → Prop} (h : f.ReadsBack valid) :
    ∀ xs : List A, (∀ x, x ∈ xs → valid x) →
      ∃ units, writeAll f xs = .ok units ∧
        ∀ rest, readMany f xs.length (units ++ rest) = .ok (xs, rest)
  | [], _ => ⟨[], rfl, fun _ => rfl⟩
  | x :: xs, all => by
      obtain ⟨first, wrote, reads⟩ := h x (all x List.mem_cons_self)
      obtain ⟨others, wroteRest, readsRest⟩ :=
        readMany_writeAll h xs fun y inside => all y (List.mem_cons_of_mem _ inside)
      refine ⟨first ++ others, by simp only [writeAll, wrote, wroteRest], fun rest => ?_⟩
      simp only [List.length_cons, readMany, List.append_assoc, reads (others ++ rest),
        readsRest rest]

theorem readMany_written {f : Format E U A} {valid : A → Prop} (h : f.OnlyWritten valid) :
    ∀ (count : Nat) (units : List U) (xs : List A) (rest : List U),
      readMany f count units = .ok (xs, rest) →
      (∀ x, x ∈ xs → valid x) ∧ xs.length = count ∧
        ∃ written, writeAll f xs = .ok written ∧ units = written ++ rest
  | 0, units, xs, rest, got => by
      cases got
      exact ⟨(fun _ inside => nomatch inside), rfl, [], rfl, rfl⟩
  | count + 1, units, xs, rest, got => by
      simp only [readMany] at got
      cases given : f.read units with
      | error e => rw [given] at got; cases got
      | ok p =>
          obtain ⟨a, mid⟩ := p
          rw [given] at got
          dsimp only at got
          cases later : readMany f count mid with
          | error e => rw [later] at got; cases got
          | ok q =>
              obtain ⟨others, after⟩ := q
              rw [later] at got
              cases got
              obtain ⟨validA, first, wrote, same⟩ := h units a mid given
              obtain ⟨validRest, length, written, wroteRest, sameRest⟩ :=
                readMany_written h count mid others rest later
              refine ⟨?_, by rw [List.length_cons, length], first ++ written,
                by simp only [writeAll, wrote, wroteRest], by rw [same, sameRest, List.append_assoc]⟩
              intro x inside
              rcases List.mem_cons.mp inside with rfl | inOthers
              · exact validA
              · exact validRest x inOthers

theorem writeAll_units {f : Format E U A} {valid : A → Prop} {unitOk : U → Prop}
    (h : f.WritesUnits unitOk valid) :
    ∀ (xs : List A) (units : List U), (∀ x, x ∈ xs → valid x) → writeAll f xs = .ok units →
      ∀ u, u ∈ units → unitOk u
  | [], units, _, wrote => by
      cases wrote
      exact fun _ inside => nomatch inside
  | x :: xs, units, all, wrote => by
      simp only [writeAll] at wrote
      cases wroteX : f.write x with
      | error e => rw [wroteX] at wrote; cases wrote
      | ok first =>
          rw [wroteX] at wrote
          dsimp only at wrote
          cases wroteRest : writeAll f xs with
          | error e => rw [wroteRest] at wrote; cases wrote
          | ok others =>
              rw [wroteRest] at wrote
              cases wrote
              intro u inside
              rcases List.mem_append.mp inside with inFirst | inOthers
              · exact h x first (all x List.mem_cons_self) wroteX u inFirst
              · exact writeAll_units h xs others
                  (fun y inY => all y (List.mem_cons_of_mem _ inY)) wroteRest u inOthers

/-- A collection of a given size: its elements, one after another, and no unit where the size
is zero. -/
def many (f : Format E U A) (count : Nat) : Format E U (List A) where
  write := writeAll f
  read := readMany f count

theorem many_readsBack {f : Format E U A} {valid : A → Prop} {count : Nat}
    (h : f.ReadsBack valid) :
    (many f count).ReadsBack (fun xs => (∀ x, x ∈ xs → valid x) ∧ xs.length = count) := by
  intro xs ⟨all, length⟩
  obtain ⟨units, wrote, reads⟩ := readMany_writeAll h xs all
  exact ⟨units, wrote, fun rest => by subst length; exact reads rest⟩

theorem many_onlyWritten {f : Format E U A} {valid : A → Prop} {count : Nat}
    (h : f.OnlyWritten valid) :
    (many f count).OnlyWritten (fun xs => (∀ x, x ∈ xs → valid x) ∧ xs.length = count) := by
  intro units xs rest got
  obtain ⟨all, length, written⟩ := readMany_written h count units xs rest got
  exact ⟨⟨all, length⟩, written⟩

theorem many_writesUnits {f : Format E U A} {valid : A → Prop} {count : Nat}
    {unitOk : U → Prop} (h : f.WritesUnits unitOk valid) :
    (many f count).WritesUnits unitOk
      (fun xs => (∀ x, x ∈ xs → valid x) ∧ xs.length = count) :=
  fun xs units valid wrote => writeAll_units h xs units valid.1 wrote

/-- A collection with no size: its length, by a format of naturals, then its elements. -/
def counted (length : Format E U Nat) (f : Format E U A) : Format E U (List A) where
  write xs :=
    match length.write xs.length with
    | .error e => .error e
    | .ok first =>
        match writeAll f xs with
        | .error e => .error e
        | .ok others => .ok (first ++ others)
  read units :=
    match length.read units with
    | .error e => .error e
    | .ok (count, mid) => readMany f count mid

theorem counted_readsBack {length : Format E U Nat} {f : Format E U A} {valid : A → Prop}
    {fits : Nat → Prop} (hl : length.ReadsBack fits) (h : f.ReadsBack valid) :
    (counted length f).ReadsBack (fun xs => (∀ x, x ∈ xs → valid x) ∧ fits xs.length) := by
  intro xs ⟨all, fit⟩
  obtain ⟨first, wroteLength, readsLength⟩ := hl xs.length fit
  obtain ⟨others, wrote, reads⟩ := readMany_writeAll h xs all
  refine ⟨first ++ others, by simp only [counted, wroteLength, wrote], fun rest => ?_⟩
  simp only [counted, List.append_assoc, readsLength (others ++ rest), reads rest]

theorem counted_onlyWritten {length : Format E U Nat} {f : Format E U A} {valid : A → Prop}
    {fits : Nat → Prop} (hl : length.OnlyWritten fits) (h : f.OnlyWritten valid) :
    (counted length f).OnlyWritten (fun xs => (∀ x, x ∈ xs → valid x) ∧ fits xs.length) := by
  intro units xs rest got
  simp only [counted] at got
  cases given : length.read units with
  | error e => rw [given] at got; cases got
  | ok p =>
      obtain ⟨count, mid⟩ := p
      rw [given] at got
      dsimp only at got
      obtain ⟨fit, first, wroteLength, same⟩ := hl units count mid given
      obtain ⟨all, size, written, wrote, sameRest⟩ := readMany_written h count mid xs rest got
      subst size
      exact ⟨⟨all, fit⟩, first ++ written, by simp only [counted, wroteLength, wrote],
        by rw [same, sameRest, List.append_assoc]⟩

theorem counted_writesUnits {length : Format E U Nat} {f : Format E U A} {valid : A → Prop}
    {fits : Nat → Prop} {unitOk : U → Prop} (hl : length.WritesUnits unitOk fits)
    (h : f.WritesUnits unitOk valid) :
    (counted length f).WritesUnits unitOk
      (fun xs => (∀ x, x ∈ xs → valid x) ∧ fits xs.length) := by
  intro xs units valid wrote
  simp only [counted] at wrote
  cases wroteLength : length.write xs.length with
  | error e => rw [wroteLength] at wrote; cases wrote
  | ok first =>
      rw [wroteLength] at wrote
      dsimp only at wrote
      cases wroteAll : writeAll f xs with
      | error e => rw [wroteAll] at wrote; cases wrote
      | ok others =>
          rw [wroteAll] at wrote
          cases wrote
          intro u inside
          rcases List.mem_append.mp inside with inFirst | inOthers
          · exact hl xs.length first valid.2 wroteLength u inFirst
          · exact writeAll_units h xs others valid.1 wroteAll u inOthers

/-! ## What a format writes -/

theorem bounded_writes {leaf : Format E U Nat} {bound : Nat} {unfit refuse : E}
    {unit : U → Prop} (h : leaf.Writes unit (· < bound)) :
    (bounded leaf bound unfit refuse).Writes unit (· < bound) := by
  intro n below
  obtain ⟨units, wrote, ok⟩ := h n below
  exact ⟨units, by simp only [bounded, ite_eq_left below, wrote], ok⟩

theorem bool_writes {nat : Format E U Nat} {refuse : E} {unit : U → Prop}
    (h : nat.Writes unit (· < 2)) : (bool nat refuse).Writes unit (fun _ => True) := by
  intro b _
  cases b with
  | false => exact h 0 (by decide)
  | true => exact h 1 (by decide)

theorem unit_writes {unitOk : U → Prop} :
    (unit : Format E U Unit).Writes unitOk (fun _ => True) :=
  fun _ _ => ⟨[], rfl, fun _ inside => nomatch inside⟩

theorem pair_writes {fa : Format E U A} {fb : Format E U B} {va : A → Prop}
    {vb : B → Prop} {unitOk : U → Prop} (ha : fa.Writes unitOk va) (hb : fb.Writes unitOk vb) :
    (pair fa fb).Writes unitOk (fun p => va p.1 ∧ vb p.2) := by
  intro p valid
  obtain ⟨first, wroteA, okA⟩ := ha p.1 valid.1
  obtain ⟨second, wroteB, okB⟩ := hb p.2 valid.2
  refine ⟨first ++ second, by simp only [pair, wroteA, wroteB], fun u inside => ?_⟩
  rcases List.mem_append.mp inside with inFirst | inSecond
  · exact okA u inFirst
  · exact okB u inSecond

theorem writeAll_writes {f : Format E U A} {valid : A → Prop} {unitOk : U → Prop}
    (h : f.Writes unitOk valid) :
    ∀ (xs : List A), (∀ x, x ∈ xs → valid x) →
      ∃ units, writeAll f xs = .ok units ∧ ∀ u, u ∈ units → unitOk u
  | [], _ => ⟨[], rfl, fun _ inside => nomatch inside⟩
  | x :: xs, all => by
      obtain ⟨first, wroteX, okX⟩ := h x (all x List.mem_cons_self)
      obtain ⟨others, wroteRest, okRest⟩ :=
        writeAll_writes h xs fun y inY => all y (List.mem_cons_of_mem _ inY)
      refine ⟨first ++ others, by simp only [writeAll, wroteX, wroteRest], fun u inside => ?_⟩
      rcases List.mem_append.mp inside with inFirst | inOthers
      · exact okX u inFirst
      · exact okRest u inOthers

theorem many_writes {f : Format E U A} {valid : A → Prop} {count : Nat} {unitOk : U → Prop}
    (h : f.Writes unitOk valid) :
    (many f count).Writes unitOk (fun xs => (∀ x, x ∈ xs → valid x) ∧ xs.length = count) :=
  fun xs valid => writeAll_writes h xs valid.1

theorem counted_writes {length : Format E U Nat} {f : Format E U A} {valid : A → Prop}
    {fits : Nat → Prop} {unitOk : U → Prop} (hl : length.Writes unitOk fits)
    (h : f.Writes unitOk valid) :
    (counted length f).Writes unitOk (fun xs => (∀ x, x ∈ xs → valid x) ∧ fits xs.length) := by
  intro xs valid
  obtain ⟨first, wroteLength, okLength⟩ := hl xs.length valid.2
  obtain ⟨others, wroteAll, okAll⟩ := writeAll_writes h xs valid.1
  refine ⟨first ++ others, by simp only [counted, wroteLength, wroteAll], fun u inside => ?_⟩
  rcases List.mem_append.mp inside with inFirst | inOthers
  · exact okLength u inFirst
  · exact okAll u inOthers

/-! ## What a format refuses with -/

theorem bounded_refuses {leaf : Format E U Nat} {bound : Nat} {unfit refuse : E}
    {ok : E → Prop} (h : leaf.Refuses ok) (okUnfit : ok unfit) (okRefuse : ok refuse) :
    (bounded leaf bound unfit refuse).Refuses ok := by
  constructor
  · intro n e failed
    simp only [bounded] at failed
    by_cases below : n < bound
    · rw [ite_eq_left below] at failed
      exact h.1 n e failed
    · rw [ite_eq_right below] at failed
      cases failed
      exact okUnfit
  · intro units e failed
    simp only [bounded] at failed
    cases given : leaf.read units with
    | error e' =>
        rw [given] at failed
        cases failed
        exact h.2 units e given
    | ok p =>
        obtain ⟨m, after⟩ := p
        rw [given] at failed
        dsimp only at failed
        by_cases below : m < bound
        · rw [ite_eq_left below] at failed
          cases failed
        · rw [ite_eq_right below] at failed
          cases failed
          exact okRefuse

theorem bool_refuses {nat : Format E U Nat} {refuse : E} {ok : E → Prop}
    (h : nat.Refuses ok) (okRefuse : ok refuse) : (bool nat refuse).Refuses ok := by
  constructor
  · intro b e failed
    exact h.1 _ e failed
  · intro units e failed
    simp only [bool] at failed
    cases given : nat.read units with
    | error e' =>
        rw [given] at failed
        cases failed
        exact h.2 units e given
    | ok p =>
        obtain ⟨n, after⟩ := p
        rw [given] at failed
        dsimp only at failed
        by_cases zero : n = 0
        · rw [ite_eq_left zero] at failed
          cases failed
        · rw [ite_eq_right zero] at failed
          by_cases one : n = 1
          · rw [ite_eq_left one] at failed
            cases failed
          · rw [ite_eq_right one] at failed
            cases failed
            exact okRefuse

theorem unit_refuses {ok : E → Prop} : (unit : Format E U Unit).Refuses ok :=
  ⟨(fun _ _ failed => nomatch failed), fun _ _ failed => nomatch failed⟩

theorem pair_refuses {fa : Format E U A} {fb : Format E U B} {ok : E → Prop}
    (ha : fa.Refuses ok) (hb : fb.Refuses ok) : (pair fa fb).Refuses ok := by
  constructor
  · intro p e failed
    simp only [pair] at failed
    cases wroteA : fa.write p.1 with
    | error e' =>
        rw [wroteA] at failed
        cases failed
        exact ha.1 p.1 e wroteA
    | ok first =>
        rw [wroteA] at failed
        dsimp only at failed
        cases wroteB : fb.write p.2 with
        | error e' =>
            rw [wroteB] at failed
            cases failed
            exact hb.1 p.2 e wroteB
        | ok second => rw [wroteB] at failed; cases failed
  · intro units e failed
    simp only [pair] at failed
    cases givenA : fa.read units with
    | error e' =>
        rw [givenA] at failed
        cases failed
        exact ha.2 units e givenA
    | ok pa =>
        obtain ⟨a, mid⟩ := pa
        rw [givenA] at failed
        dsimp only at failed
        cases givenB : fb.read mid with
        | error e' =>
            rw [givenB] at failed
            cases failed
            exact hb.2 mid e givenB
        | ok pb => rw [givenB] at failed; cases failed

theorem writeAll_refuses {f : Format E U A} {ok : E → Prop} (h : f.Refuses ok) :
    ∀ (xs : List A) (e : E), writeAll f xs = .error e → ok e
  | [], _, failed => nomatch failed
  | x :: xs, e, failed => by
      simp only [writeAll] at failed
      cases wroteX : f.write x with
      | error e' =>
          rw [wroteX] at failed
          cases failed
          exact h.1 x e wroteX
      | ok first =>
          rw [wroteX] at failed
          dsimp only at failed
          cases wroteRest : writeAll f xs with
          | error e' =>
              rw [wroteRest] at failed
              cases failed
              exact writeAll_refuses h xs e wroteRest
          | ok others => rw [wroteRest] at failed; cases failed

theorem readMany_refuses {f : Format E U A} {ok : E → Prop} (h : f.Refuses ok) :
    ∀ (count : Nat) (units : List U) (e : E), readMany f count units = .error e → ok e
  | 0, _, _, failed => nomatch failed
  | count + 1, units, e, failed => by
      simp only [readMany] at failed
      cases given : f.read units with
      | error e' =>
          rw [given] at failed
          cases failed
          exact h.2 units e given
      | ok p =>
          obtain ⟨a, mid⟩ := p
          rw [given] at failed
          dsimp only at failed
          cases later : readMany f count mid with
          | error e' =>
              rw [later] at failed
              cases failed
              exact readMany_refuses h count mid e later
          | ok q => rw [later] at failed; cases failed

theorem many_refuses {f : Format E U A} {count : Nat} {ok : E → Prop} (h : f.Refuses ok) :
    (many f count).Refuses ok :=
  ⟨(fun xs e failed => writeAll_refuses h xs e failed),
    fun units e failed => readMany_refuses h count units e failed⟩

theorem counted_refuses {length : Format E U Nat} {f : Format E U A} {ok : E → Prop}
    (hl : length.Refuses ok) (h : f.Refuses ok) : (counted length f).Refuses ok := by
  constructor
  · intro xs e failed
    simp only [counted] at failed
    cases wroteLength : length.write xs.length with
    | error e' =>
        rw [wroteLength] at failed
        cases failed
        exact hl.1 _ e wroteLength
    | ok first =>
        rw [wroteLength] at failed
        dsimp only at failed
        cases wroteAll : writeAll f xs with
        | error e' =>
            rw [wroteAll] at failed
            cases failed
            exact writeAll_refuses h xs e wroteAll
        | ok others => rw [wroteAll] at failed; cases failed
  · intro units e failed
    simp only [counted] at failed
    cases given : length.read units with
    | error e' =>
        rw [given] at failed
        cases failed
        exact hl.2 units e given
    | ok p =>
        obtain ⟨count, mid⟩ := p
        rw [given] at failed
        exact readMany_refuses h count mid e failed

end Format

end Zkc.Core
