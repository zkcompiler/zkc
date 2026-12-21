module

public import Demonstrandum.Semantics.Checked.HandleValues
public import Demonstrandum.Semantics.Function
public import Demonstrandum.Semantics.Types.Facts
public import Demonstrandum.Semantics.Checked.Operation

/-!
# Handle provenance through functions

Declared functions return data. Core functions that can return handles
can only select them from arguments. The static checker ensures that
instantiation respects the data restriction on polymorphic families.
-/

namespace Demonstrandum.Provenance

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/- Static restriction preserves a data bound on declared families, at any arity. -/
section

variable {v : Vocabulary} {d : FunctionDecl} {s : Statics} {sig : StaticSignature}

def requiresData (fs : List FamilySignature) (i : Nat) :=
  (fs[i]?.map (·.bound.isData)).getD false

def Supplied (fs : List FamilySignature) (gs : List (List Nat → GroundTy)) : Prop :=
  ∀ i, requiresData fs i = true → ∀ args : List Nat,
    GroundTy.isData (gs.getD i (fun _ => .tuple []) args) = true

def dataOnly (d : FunctionDecl) : Bool :=
  Ty.isDataAll (requiresData d.statics.families) (d.result :: d.parameters)

theorem checkedFunction (checked : v.check = .ok ()) (h : d ∈ v.functions) :
    dataOnly d = true := by
  have rule := holds_of_firstRefused _ checked (v.functions.all dataOnly, .type "function")
    (List.mem_append_right _ (List.mem_append_left _ (by simp [Vocabulary.unitRules]; rfl)))
  exact List.all_eq_true.mp rule _ h

theorem extPreserves {a : Nat} {f : TypeFamily a}
    (ok : ∀ xs h, GroundTy.isData (f xs h) = true) (ys : List Nat) :
    GroundTy.isData (TypeFamily.extend _ f ys) = true := by
  cases a
  · exact ok [] rfl
  · simp only [TypeFamily.extend]
    split
    · exact ok _ _
    · rfl

theorem restricted (h : Supplied sig.families s.families) (fits : s.fits sig = true) :
    Supplied sig.families (s.declared sig fits).values.families := by
  intro i need args
  have bound : i < sig.families.length := by
    by_contra outside
    simp [requiresData, List.getElem?_eq_none (Nat.le_of_not_lt outside)] at need
  simp only [DeclaredStatics.values, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left bound, Option.getD_some]
  apply extPreserves
  intro xs _
  have inside : i < s.families.length := by rw [(Statics.counts fits).2]; exact bound
  exact (by simpa only [Statics.declared, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside,
    Option.getD_some] using h i need xs)

theorem resultsAreData (dir : dataOnly d = true)
    (h : Supplied d.statics.families s.families) (fits : s.fits d.statics = true) :
    GroundTy.isData ((s.declared _ fits).values.ground d.result) = true := by
  simp only [dataOnly, Ty.isDataAll, Bool.and_eq_true] at dir
  exact isData_eval _ _ _ (restricted h fits) d.result [] dir.1

end

/- Every function either returns data or reads an actual item of an argument. -/
section

variable {c : Carriers} {k : GroundTy} {n : Nat} {P : OracleLabel → Nat → Prop}
variable {d : FunctionDecl}

def Retains (m : FunctionMeaning c d) : Prop :=
  ∀ (P : OracleLabel → Nat → Prop) (s : Statics) (fits : s.fits d.statics = true),
    Supplied d.statics.families s.families →
    let inst := s.declared _ fits
    ∀ args value, Knows P (encodeAll c _ args) → m.run inst args = some value →
      Known P (encode c _ value)

theorem harmless (dir : dataOnly d = true) (m : FunctionMeaning c d) : Retains m := by
  intro P s fits h inst args value _ _
  exact data P (resultsAreData dir h fits) value

theorem selected {families : Fin n → GroundTy} {values : (j : Fin n) → El c (families j)}
    (h : Known P (encode c (.sequence n families) values)) (j : Fin n) :
    Known P (encode c (families j) (values j)) :=
  knownOfFn.mp h j

theorem readItem (c : Carriers) : Retains (sequenceItem c) := by
  intro P s fits _ inst args value ok run
  have same := Option.some.inj run
  subst value
  simp only [Core.sequenceItem, Ty.evalAll, Ty.eval] at ok
  exact selected ok.1 args.2.1

/-- An update keeps each item of the sequence or puts the fresh item: each is an argument's. -/
theorem updateItem (c : Carriers) : Retains (sequenceUpdate c) := by
  intro P s fits _ inst args value ok run
  have same := Option.some.inj run
  subst value
  simp only [Core.sequenceUpdate, Ty.evalAll, Ty.eval] at ok
  have either : ∀ {k : GroundTy} {here : Prop} [Decidable here] {fresh old : El c k},
      Known P (encode c k fresh) → Known P (encode c k old) →
        Known P (encode c k (if here then fresh else old)) := by
    intro _ _ _ _ _ _ _
    split <;> assumption
  exact knownOfFn.mpr fun j => either ok.2.2.1 (selected ok.1 j)

/-- Each item of two sequences as one is an item of one of the two. -/
theorem appendItems (c : Carriers) : Retains (sequenceAppend c) := by
  intro P s fits _ inst args value ok run
  have same := Option.some.inj run
  subst value
  simp only [Core.sequenceAppend, Ty.evalAll, Ty.eval] at ok
  refine knownOfFn.mpr fun j => ?_
  by_cases first : j.val < (Size.parameter 0).eval inst.values.naturals []
  · simp only [first, ↓reduceDIte]
    exact selected ok.1 _
  · simp only [first, ↓reduceDIte]
    exact selected ok.2.1 _

/-- Each item of a row of a sequence is an item of the sequence. -/
theorem chunkItems (c : Carriers) : Retains (sequenceChunks c) := by
  intro P s fits _ inst args value ok run
  have same := Option.some.inj run
  subst value
  simp only [Core.sequenceChunks, Ty.evalAll, Ty.eval] at ok
  exact knownOfFn.mpr fun row => knownOfFn.mpr fun place => selected ok.1 _

theorem transported {k k' : GroundTy} (h : k = k') (a : El c k) :
    encode c k' (cast (congrArg (El c) h) a) = encode c k a := by cases h; rfl

theorem readGet (c : Carriers) : Retains (sequenceGet c) := by
  intro P s fits _ inst args value ok run
  have same := Option.some.inj run
  subst value
  simp only [List.map, Core.sequenceGet, Ty.evalAll, Ty.eval] at ok
  let j := (⟨inst.naturals.getD 0 0, sequenceGet_below inst.naturals⟩ :
    Fin ((((Size.parameter 0).add (.parameter 1)).add (.literal 1)).eval inst.naturals []))
  have pick := selected ok.1 j
  have eq := transported (c := c) (sequenceGet_item inst.values) (args.1 j)
  exact (congrArg (Known P) eq).mpr pick

end

/- The interpretation selects from core meanings or unit meanings. -/
section

variable {c : Carriers} {x : Val c} {xs : List (Val c)} {P : OracleLabel → Nat → Prop}
variable {v : Vocabulary} {I : Interpretation v} {d : FunctionDecl} {m : FunctionMeaning c d}
variable {s : Statics} {idk : Key}

def RetainAll : (ds : List FunctionDecl) → FunctionMeanings c ds → Prop
  | [], _ => True
  | _ :: rest, (first, others) => Retains first ∧ RetainAll rest others

theorem fromCore (c : Carriers) (equal : (key : Key) → DecidableEq (c key)) (fm : Formats c) :
    RetainAll typedCore (typedCoreMeanings c equal fm) := by
  refine ⟨harmless (d := Core.natLt) ?_ _, harmless (d := Core.boolOr) ?_ _,
    harmless (d := Core.dataEq) ?_ _, harmless (d := Core.natAdd) ?_ _,
    harmless (d := Core.natMul) ?_ _, harmless (d := Core.boolAnd) ?_ _,
    harmless (d := Core.boolNot) ?_ _, harmless (d := Core.boundedIs) ?_ _,
    harmless (d := Core.boundedOf) ?_ _, harmless (d := Core.boundedAdd) ?_ _,
    harmless (d := Core.coinDecode) ?_ _, harmless (d := Core.formatRead) ?_ _,
    harmless (d := Core.boundedBits) ?_ _, harmless (d := Core.boundedLeft) ?_ _,
    harmless (d := Core.boundedPair) ?_ _, harmless (d := Core.bytesConcat) ?_ _,
    harmless (d := Core.formatWrite) ?_ _, readGet c, harmless (d := Core.boundedSplit) ?_ _,
    readItem c, harmless (d := Core.boundedNatural) ?_ _,
    harmless (d := Core.boundedReverse) ?_ _, appendItems c, chunkItems c, updateItem c,
    trivial⟩ <;> decide +kernel

theorem fromOwn (ds : List FunctionDecl) (ms : FunctionMeanings c ds)
    (bound : ∀ e ∈ ds, dataOnly e = true) : RetainAll ds ms := by
  induction ds with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨m, ms⟩ := ms
    exact ⟨harmless (bound d (by simp)) m, ih ms (fun e he => bound e (by simp [he]))⟩

theorem lookup (ds : List FunctionDecl) (ms : FunctionMeanings c ds)
    (ok : RetainAll ds ms)
    (found : FunctionMeanings.find ds ms idk = some ⟨d, m⟩) : Retains m := by
  induction ds with
  | nil => contradiction
  | cons e ds ih =>
    obtain ⟨em, ms⟩ := ms
    simp only [FunctionMeanings.find] at found
    split at found
    · cases found; exact ok.1
    · exact ih ms ok.2 found

theorem choose {m : FunctionMeaning I.carrier d}
    (found : I.typed? idk = some ⟨d, m⟩) : Retains m := by
  unfold Interpretation.typed? Interpretation.function? at found
  cases h : FunctionMeanings.find typedCore (typedCoreMeanings I.carrier I.equal I.formats) idk with
  | none =>
    rw [h] at found
    exact lookup _ I.functions (fromOwn _ _ (fun _ => checkedFunction I.checked))
      (idk := idk) found
  | some res =>
    rw [h] at found
    have same : res = ⟨d, m⟩ := Option.some.inj found
    rw [same] at h
    exact lookup _ _ (fromCore _ _ _) h

theorem Retains.called (good : Retains m) (bound : Supplied d.statics.families s.families)
    (ok : Knows P xs) (run : m.call s xs = .ok x) : Known P x := by
  unfold FunctionMeaning.call at run
  split at run
  next fits =>
    let inst := s.declared _ fits
    let ks := Ty.evalAll inst.values.naturals inst.values.families [] d.parameters
    change (inScope (decodeAll c ks xs)).bind (m.finish inst) = .ok x at run
    cases read : decodeAll c ks xs with
    | none => rw [read] at run; contradiction
    | some args =>
      rw [read] at run
      change m.finish inst args = .ok x at run
      have h : Knows P (encodeAll c ks args) := by rwa [reencodeAll _ _ _ read]
      unfold FunctionMeaning.finish at run
      cases res : m.run inst args with
      | none => rw [res] at run; contradiction
      | some value =>
        rw [res] at run
        cases run
        exact good P s fits bound args value h res
  next => contradiction

theorem applied (found : v.functionInScope? idk = some d)
    (bound : Supplied d.statics.families s.families)
    {xs : List (Val I.carrier)} {x : Val I.carrier}
    (ok : Knows P xs) (run : I.apply idk s xs = .ok x) : Known P x := by
  obtain ⟨meaning, typed⟩ := I.typed?_of_functionInScope? found
  rw [Interpretation.apply, typed] at run
  exact (choose typed).called bound ok run

end

/- Family classes at a call site, without hypotheses on the shapes or count of values. -/
section

variable {c : Carriers} {k : GroundTy} {xs : List (Val c)} {P : OracleLabel → Nat → Prop}
variable {ys : List (Val c)} {v : Vocabulary} {I : Interpretation v} {whereAt : Place}
variable {env : Environment I} {args : List Nat}

structure WellBound (whereAt : Place) (env : Environment I) : Prop where
  holds : v.holds whereAt.vocabulary = true
  count : env.families.length = whereAt.families.length
  classes : ∀ i sig, whereAt.families[i]? = some sig → ∀ args : List Nat,
    ofClass v.coinType sig.bound (env.families.getD i (fun _ => .tuple []) args) = true

theorem boundData {b : TypeClass} {coin : Key → Bool}
    (h : b.isData = true) (checked : ofClass coin b k = true) : GroundTy.isData k = true := by
  simp only [ofClass, Bool.and_eq_true] at checked
  cases b
  · contradiction
  · exact checked.2
  · exact isData_of_isCoin _ _ checked.2

theorem WellBound.family (ok : WellBound whereAt env) (ns : List Nat) (args : List Nat)
    {b : TypeClass} {type : Ty}
    (rule : b.admitsWritten whereAt.vocabulary.coinType whereAt.classes type = true)
    (isData : b.isData = true) :
    GroundTy.isData (type.eval ns env.families args) = true := by
  apply boundData isData
  refine ofClass_eval v.coinType whereAt.classes b type ns env.families args
    (admitsWritten_of_holds ok.holds _ _ _ rule) ?_
  intro i t h js
  simp only [Place.classes, Option.map_eq_some_iff] at h
  obtain ⟨sig, found, rfl⟩ := h
  exact ok.classes i sig found js

theorem WellBound.supplies (ok : WellBound whereAt env)
    (n : Nat) (ns is : List Nat) (ds : List FamilySignature) (fs : List Ty)
    (size : fs.length = ds.length)
    (checked : (ds.zip fs).all (fun e => whereAt.scopes (n + e.1.arity) e.2 &&
      e.1.bound.admitsWritten whereAt.vocabulary.coinType whereAt.classes e.2) = true) :
    Supplied ds (fs.map (Ty.family ns env.families is)) := by
  intro i said args
  unfold requiresData at said
  cases found : ds[i]? with
  | none => simp [found] at said
  | some sig =>
    simp only [found, Option.map_some, Option.getD_some] at said
    have lt : i < fs.length := by rw [size]; exact (List.getElem?_eq_some_iff.mp found).1
    have mem : (sig, fs[i]) ∈ ds.zip fs :=
      List.mem_iff_getElem.mpr ⟨i, by simpa [List.length_zip, size] using lt, by
        rw [List.getElem_zip, (List.getElem?_eq_some_iff.mp found).choose_spec]⟩
    have rule := List.all_eq_true.mp checked _ mem
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
    exact ok.family ns _ (Bool.and_eq_true_iff.mp rule).2 said

theorem Knows.atPositions (ok : Knows P xs)
    (found : valuesAt xs args = some ys) : Knows P ys := by
  induction args generalizing ys with
  | nil => cases found; trivial
  | cons i args ih =>
    simp only [valuesAt] at found
    split at found <;> try contradiction
    rename_i a as h h'
    cases found
    exact ⟨ok.part h, ih h'⟩

end

end

end Demonstrandum.Provenance
