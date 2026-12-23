module

public import Demonstrandum.Semantics.Checked.Reads
public import Demonstrandum.Semantics.Value
public import Demonstrandum.Semantics.Signature
public import Demonstrandum.Semantics.Spec.Kind

/-!
# Handle occurrences in values

A predicate on labels and positions is preserved by decomposing and
reconstructing values. This includes handles nested inside collections.
-/

namespace Demonstrandum.Provenance

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/- An arbitrary value that decodes is exactly its encoding. -/
section

variable {c : Carriers} {n : Nat}

theorem collected {β : Fin n → Type} {one : (j : Fin n) → Option (β j)}
    {a : (j : Fin n) → β j} (ok : collect n one = some a) (j : Fin n) :
    one j = some (a j) := by
  have found := (collect_isSome one).mp (by simp [ok])
  let b := fun j => (one j).get (found j)
  have point : ∀ j, one j = some (b j) := fun j => (Option.some_get (found j)).symm
  have r : a = b := Option.some.inj <| ok.symm.trans <|
    (congrArg (collect n) (funext point)).trans (collect_pure (m := Option) b)
  rw [r, point]

theorem fromArray {ks : Fin n → GroundTy} {arr : Array (Val c)}
    {a : (i : Fin n) → El c (ks i)}
    (ih : ∀ j y b, decode c (ks j) y = some b → encode c (ks j) b = y)
    (ok : decode c (.sequence n ks) (.sequence arr) = some a) :
    encode c (.sequence n ks) a = .sequence arr := by
  change (if size : arr.size = n then
    collect n (fun j => decode c (ks j) (arr[j.val]'(by omega)))
    else none) = some a at ok
  split at ok
  · rename_i size
    apply congrArg Val.sequence
    refine Array.ext (by rw [Array.size_ofFn, size]) ?_
    intro j le lt
    rw [Array.getElem_ofFn]
    exact ih ⟨j, by omega⟩ _ _ (collected (β := fun i => El c (ks i)) ok ⟨j, by omega⟩)
  · contradiction

mutual
theorem reencode (k : GroundTy) (x : Val c) (a : El c k)
    (ok : decode c k x = some a) : encode c k a = x := by
  cases k <;> cases x
  case bool.bool => cases ok; rfl
  case nat.nat => cases ok; rfl
  case bytes.bytes => cases ok; rfl
  case bounded.nat b m =>
    change (if h : m < b then some (⟨m, h⟩ : Fin b) else none) = some a at ok
    split at ok <;> try contradiction
    cases ok; rfl
  case primitive.primitive k j y =>
    change (if h : j = k then some (h ▸ y : c k) else none) = some a at ok
    split at ok <;> try contradiction
    rename_i h
    subst h
    cases ok; rfl
  case sequence.sequence n ks arr =>
    exact fromArray (fun j => reencode (ks j)) ok
  case tuple.tuple types items =>
    exact congrArg Val.tuple (reencodeAll types items a ok)
  case variant.inject types p item =>
    simp only [encode, reencodeAny types p item a ok]
  case handle.handle k ns ts j ms us m =>
    change (if j = k ∧ ms = ns ∧ GroundTy.sameAll us ts = true
      then some (⟨m⟩ : Handle k ns ts) else none) = some a at ok
    split at ok <;> try contradiction
    rename_i h
    obtain ⟨rfl, rfl, ht⟩ := h
    cases GroundTy.eq_of_sameAll _ _ ht
    cases ok; rfl
  all_goals change none = some a at ok; contradiction
termination_by structural k

theorem reencodeAll (ks : List GroundTy) (xs : List (Val c)) (as : ElAll c ks)
    (ok : decodeAll c ks xs = some as) : encodeAll c ks as = xs := by
  cases ks <;> cases xs <;> simp only [decodeAll] at ok
  · cases ok; rfl
  · contradiction
  · contradiction
  · rename_i k ks x xs
    split at ok <;> try contradiction
    rename_i fst rest h h'
    cases ok
    simp only [encodeAll, reencode k x fst h, reencodeAll ks xs rest h']
termination_by structural ks

theorem reencodeAny (ks : List GroundTy) (i : Nat) (x : Val c) (a : ElAny c ks)
    (ok : decodeAny c ks i x = some a) : encodeAny c ks a = (i, x) := by
  cases ks with
  | nil => simp [decodeAny] at ok
  | cons k ks =>
    cases i
    · change (decode c k x).map Sum.inl = some a at ok
      obtain ⟨v, h, rfl⟩ := Option.map_eq_some_iff.mp ok
      simp [encodeAny, reencode k x v h]
    · rename_i j
      change (decodeAny c ks j x).map Sum.inr = some a at ok
      obtain ⟨v, h, rfl⟩ := Option.map_eq_some_iff.mp ok
      simp [encodeAny, reencodeAny ks j x v h]
termination_by structural ks
end

end

/- Predicates on names persist through values and their components. -/
section

variable {c : Carriers} {k : GroundTy} {x : Val c} {xs : List (Val c)} {i n : Nat}
variable {P : OracleLabel → Nat → Prop} {ys : List (Val c)}

mutual
def Known (P : OracleLabel → Nat → Prop) : Val c → Prop
  | .handle k ns ts i => P ⟨k, ns, ts⟩ i
  | .sequence ⟨xs⟩ | .tuple xs => Knows P xs
  | .inject _ x => Known P x
  | .bool _ | .nat _ | .bytes _ | .primitive _ _ => True
termination_by structural x => x

def Knows (P : OracleLabel → Nat → Prop) : List (Val c) → Prop
  | [] => True
  | x :: xs => Known P x ∧ Knows P xs
termination_by structural xs => xs
end

mutual
theorem plain (P : OracleLabel → Nat → Prop) :
    (x : Val c) → x.holdsHandle = false → Known P x
  | .handle .., h => by contradiction
  | .sequence ⟨xs⟩, h | .tuple xs, h => plainList P xs h
  | .inject _ x, h => plain P x h
  | .bool _, _ | .nat _, _ | .bytes _, _ | .primitive _ _, _ => trivial
termination_by structural x => x

theorem plainList (P : OracleLabel → Nat → Prop) :
    (xs : List (Val c)) → Val.anyHoldsHandle xs = false → Knows P xs
  | [], _ => trivial
  | x :: xs, h => by
    simp only [Val.anyHoldsHandle, Bool.or_eq_false_iff] at h
    exact ⟨plain P x h.1, plainList P xs h.2⟩
termination_by structural xs => xs
end

theorem data (P : OracleLabel → Nat → Prop) (h : GroundTy.isData k = true)
    (a : El c k) : Known P (encode c k a) :=
  plain P _ (holdsHandle_encode c _ h a)

/-- A handle read at a type is permitted where its name is permitted at every label: only a
type of handles reads a handle, and what it reads keeps the name. -/
theorem decoded (P : OracleLabel → Nat → Prop) (type : GroundTy) {key : Key}
    {sizes : List Nat} {held : List GroundTy} {name : Nat} {reply : El c type}
    (found : decode c type (.handle key sizes held name) = some reply)
    (permitted : ∀ label, P label name) : Known P (encode c type reply) := by
  cases type with
  | handle kind naturals types =>
    change (if key = kind ∧ sizes = naturals ∧ GroundTy.sameAll held types = true
      then some (⟨name⟩ : Handle kind naturals types) else none) = some reply at found
    split at found
    · cases found
      exact permitted _
    · cases found
  | bool | nat | bounded | bytes | primitive | sequence | tuple | variant => cases found

theorem allKnown : Knows P xs ↔ ∀ y ∈ xs, Known P y := by
  induction xs <;> simp [Knows, *]

theorem Knows.member (ok : Knows P xs) (h : x ∈ xs) : Known P x :=
  allKnown.mp ok _ h

theorem Knows.part (ok : Knows P xs) (h : xs[i]? = some x) : Known P x :=
  ok.member (List.mem_of_getElem? h)

theorem Knows.both (ok : Knows P xs) (hs : Knows P ys) : Knows P (xs ++ ys) := by
  simp [allKnown] at *
  exact fun x h => h.elim (ok x) (hs x)

theorem arrayKnown {a : Array (Val c)} : Known P (.sequence a) ↔
    ∀ (j : Nat) (h : j < a.size), Known P a[j] := by
  cases a
  simp [Known, allKnown, List.mem_iff_getElem]
  exact ⟨fun h j e => h _ j e rfl, fun h _ j e he => he ▸ h j e⟩

theorem Knows.atPositions {args : List Nat} (ok : Knows P xs)
    (found : valuesAt xs args = some ys) : Knows P ys := by
  induction args generalizing ys with
  | nil => cases found; trivial
  | cons i args ih =>
    simp only [valuesAt] at found
    split at found <;> try contradiction
    rename_i a as h h'
    cases found
    exact ⟨ok.part h, ih h'⟩

theorem Knows.items (ok : Knows P xs) (hit : itemsAt xs i = some ys) : Knows P ys := by
  induction xs generalizing ys with
  | nil => cases hit; trivial
  | cons head xs ih =>
    cases head <;> simp only [itemsAt, List.mapM_cons, Option.pure_def] at hit
    all_goals simp at hit
    rename_i a
    cases h : a[i]? <;> simp [h] at hit
    cases hys : itemsAt xs i with
    | none =>
      unfold itemsAt at hys
      simp [hys] at hit
    | some tail =>
      have htail := ih ok.2 hys
      unfold itemsAt at hys
      simp [hys] at hit
      cases hit
      obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp h
      exact ⟨eq ▸ (arrayKnown.mp ok.1 i lt), htail⟩

theorem Knows.mirror (ok : Knows P xs) : Knows P xs.reverse := by
  simpa only [allKnown, List.mem_reverse] using (show Knows P xs from ok)

theorem knownOfFn {a : Fin n → Val c} :
    Known P (.sequence (Array.ofFn a)) ↔ ∀ j, Known P (a j) := by
  rw [arrayKnown]
  simp [Fin.forall_iff]

end

section

variable {c : Carriers} {P Q R : OracleLabel → Nat → Prop}

mutual

/-- Names that are permitted twice over are permitted by what follows from both. -/
theorem Known.combine (both : ∀ label name, P label name → Q label name → R label name) :
    (value : Val c) → Known P value → Known Q value → Known R value
  | .handle .., first, second => both _ _ first second
  | .sequence ⟨items⟩, first, second | .tuple items, first, second =>
    Knows.combine both items first second
  | .inject _ payload, first, second => Known.combine both payload first second
  | .bool _, _, _ | .nat _, _, _ | .bytes _, _, _ | .primitive _ _, _, _ => trivial
termination_by structural value => value

/-- `Known.combine`, of a list of values. -/
theorem Knows.combine (both : ∀ label name, P label name → Q label name → R label name) :
    (values : List (Val c)) → Knows P values → Knows Q values → Knows R values
  | [], _, _ => trivial
  | value :: rest, first, second =>
    ⟨Known.combine both value first.1 second.1, Knows.combine both rest first.2 second.2⟩
termination_by structural values => values

end

/-- Names that are permitted are permitted by a wider predicate. -/
theorem Known.wider {value : Val c} (held : Known P value)
    (more : ∀ label name, P label name → Q label name) : Known Q value :=
  Known.combine (fun label name first _ => more label name first) value held held

/-- `Known.wider`, of a list of values. -/
theorem Knows.wider {values : List (Val c)} (held : Knows P values)
    (more : ∀ label name, P label name → Q label name) : Knows Q values :=
  Knows.combine (fun label name first _ => more label name first) values held held

mutual

/-- Every value holds permitted names only where every name is permitted. -/
theorem known_all (all : ∀ label name, P label name) : (value : Val c) → Known P value
  | .handle .. => all _ _
  | .sequence ⟨items⟩ | .tuple items => knows_all all items
  | .inject _ payload => known_all all payload
  | .bool _ | .nat _ | .bytes _ | .primitive _ _ => trivial
termination_by structural value => value

/-- `known_all`, of a list of values. -/
theorem knows_all (all : ∀ label name, P label name) : (values : List (Val c)) → Knows P values
  | [] => trivial
  | value :: rest => ⟨known_all all value, knows_all all rest⟩
termination_by structural values => values

end

end

end

end Demonstrandum.Provenance
