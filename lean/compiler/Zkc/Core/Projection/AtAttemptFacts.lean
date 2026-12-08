module

public import Zkc.Core.Projection.AtAttempt
public import Zkc.Core.Meaning.ShapeEvents
public import Zkc.Core.Meaning.Occurrences

public section

/-!
The facts of a protocol's meaning, at a numbering of its attempts.

A numbering answers the beginnings of an owner's attempts at a site and puts the owner's
private coins of a body under the frame of the attempt's number (`Marked.atAttempts`). What
holds of a process with its marks for every reply to a beginning holds of the process at a
numbering: its events are events of a shape (`Marked.atAttemptsFrom_matchesShape`), in the
shape's order where that holds (`Marked.atAttemptsFrom_followsEvents`), since a numbering
moves no event to another site; and no occurrence is asked twice
(`Marked.atAttemptsFrom_uniqueOccs`), since what a numbering moves is under the frame of an
attempt, which no occurrence of a program is. An automaton over events that a value given by
the world leaves where it is, wherever the value's occurrence is, is followed at a numbering
where it is followed with the marks (`Marked.atAttemptsFrom_follows`): what a line shows of a
protocol is read so at every number. For a typed protocol these are
`protocolMarked_atAttempts_matchesShape`, `protocolMarked_atAttempts_followsEvents` and
`protocolMarked_atAttempts_uniqueOccs`: the facts of the protocol as written, at every number
of an attempt.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V} {site : Site} {owner : Role} {ν : Occurrence → Nat}
  {A : Type}

/-! ## Where a numbering puts an occurrence -/

/-- A numbering moves no effect to another site. -/
theorem Numbering.occurrence_site (inside : Option Nat) (kind : GivenKind V)
    (hearers : List Role) (at_ : Occurrence) :
    (Numbering.occurrence site inside kind hearers at_).site = at_.site := by
  cases inside with
  | none => rfl
  | some i =>
      show (kind.occurrenceUnder (.attempt site.key i) hearers at_).site = at_.site
      cases kind with
      | coin law =>
          cases hearers with
          | nil => exact Occurrence.site_under rfl at_
          | cons _ _ => rfl
      | request _ => rfl

/-- A numbering leaves an occurrence where it was or puts it under the frame of an attempt at
the site. -/
theorem Numbering.occurrence_moved (inside : Option Nat) (kind : GivenKind V)
    (hearers : List Role) (at_ : Occurrence) :
    Numbering.occurrence site inside kind hearers at_ = at_ ∨
      ∃ i, Numbering.occurrence site inside kind hearers at_ = at_.under (.attempt site.key i) := by
  cases inside with
  | none => exact .inl rfl
  | some i =>
      show kind.occurrenceUnder (.attempt site.key i) hearers at_ = at_ ∨
        ∃ j, kind.occurrenceUnder (.attempt site.key i) hearers at_ =
          at_.under (.attempt site.key j)
      cases kind with
      | coin law =>
          cases hearers with
          | nil => exact .inr ⟨i, rfl⟩
          | cons _ _ => exact .inl rfl
      | request _ => exact .inl rfl

/-- Two occurrences of a program that a numbering moved are apart where they were. -/
theorem Numbering.moved_ne {a b a' b' : Occurrence} (programA : a.OfProgram)
    (programB : b.OfProgram) (apart : b ≠ a)
    (movedA : a' = a ∨ ∃ i, a' = a.under (.attempt site.key i))
    (movedB : b' = b ∨ ∃ j, b' = b.under (.attempt site.key j)) : b' ≠ a' := by
  rcases movedA with rfl | ⟨i, rfl⟩ <;> rcases movedB with rfl | ⟨j, rfl⟩
  · exact apart
  · exact Occurrence.under_ne_ofProgram rfl b programA
  · exact fun same => Occurrence.under_ne_ofProgram rfl a programB same.symm
  · exact fun same => apart (Occurrence.under_inj same).2

/-! ## An automaton over events -/

/-- **At a numbering, a process follows an automaton over events that it follows with its
marks**, where a value that the world gives is allowed wherever its occurrence is and moves
nothing: a numbering answers marks and moves occurrences of what the owner is given, and
leaves every flow as it is. -/
theorem Marked.atAttemptsFrom_follows {Q : Type} {allowed : Q → GOp M → Prop}
    {next : Q → (op : GOp M) → (GSig M).Reply op → Q} {onDone : Q → A → Prop}
    {onHalt : Q → List Role × Stop → Prop}
    (quiet : ∀ q kind o hearers at_ ins payload τ,
      allowed q (.given kind o hearers at_ ins payload τ) ∧
        ∀ v, next q (.given kind o hearers at_ ins payload τ) v = q) :
    ∀ (p : Marked M A) (inside : Option Nat) (q : Q),
      Process.Follows (fun _ _ => True) (MarkedOp.allowedBy allowed) (MarkedOp.nextBy next)
        onDone onHalt q p →
      Process.Follows (fun _ _ => True) allowed next onDone onHalt q
        (Marked.atAttemptsFrom M site owner ν inside p)
  | .done _, _, _, result => result
  | .halt _, _, _, stopped => stopped
  | .call (.event (.flow kind giver getters at_ τ x)) k, inside, q, follows => by
      rw [Marked.atAttemptsFrom_flow]
      exact ⟨follows.1, fun u _ =>
        Marked.atAttemptsFrom_follows quiet (k u) inside _ (follows.2 u trivial)⟩
  | .call (.event (.given kind o hearers at_ ins payload τ)) k, inside, q, follows => by
      rw [Marked.atAttemptsFrom_given]
      refine ⟨(quiet q kind o hearers _ ins payload τ).1, fun v _ => ?_⟩
      rw [(quiet q kind o hearers _ ins payload τ).2 v]
      have later := follows.2 v trivial
      have same :
          MarkedOp.nextBy next q (.event (.given kind o hearers at_ ins payload τ)) v = q :=
        (quiet q kind o hearers at_ ins payload τ).2 v
      rw [same] at later
      exact Marked.atAttemptsFrom_follows quiet (k v) inside q later
  | .call (.begin o at_) k, inside, q, follows => by
      by_cases numbered : inside.isNone ∧ o = owner ∧ at_.site = site
      · obtain ⟨outside, rest⟩ := numbered
        cases inside with
        | some _ => cases outside
        | none =>
            rw [Marked.atAttemptsFrom_begin k rest]
            exact Marked.atAttemptsFrom_follows quiet (k (ν at_)) _ q (follows.2 _ trivial)
      · rw [Marked.atAttemptsFrom_begin_passes k numbered]
        exact Marked.atAttemptsFrom_follows quiet (k 0) inside q (follows.2 0 trivial)
  | .call (.settle o at_) k, inside, q, follows => by
      by_cases closes : inside.isSome ∧ o = owner ∧ at_.site = site
      · obtain ⟨within, rest⟩ := closes
        cases inside with
        | none => cases within
        | some i =>
            rw [Marked.atAttemptsFrom_settle k rest]
            exact Marked.atAttemptsFrom_follows quiet (k ()) _ q (follows.2 () trivial)
      · rw [Marked.atAttemptsFrom_settle_passes k closes]
        exact Marked.atAttemptsFrom_follows quiet (k ()) inside q (follows.2 () trivial)

/-! ## The events of a shape -/

/-- **At a numbering, the events are still events of the shape.** -/
theorem Marked.atAttemptsFrom_matchesShape {events : List (ShapeEvent V)} :
    ∀ (p : Marked M A) (inside : Option Nat), Marked.MatchesShape M events p →
      Protocol.MatchesShape M events (Marked.atAttemptsFrom M site owner ν inside p)
  | .done _, _, _ => trivial
  | .halt _, _, _ => trivial
  | .call (.event (.flow ..)) k, inside, ⟨here, later⟩ => by
      rw [Marked.atAttemptsFrom_flow]
      exact ⟨here, fun u => Marked.atAttemptsFrom_matchesShape (k u) inside (later u trivial)⟩
  | .call (.event (.given kind o hearers at_ ins payload τ)) k, inside,
      ⟨⟨e, among, atSite, ofType, ofOperands, ofClass⟩, later⟩ => by
      rw [Marked.atAttemptsFrom_given]
      refine ⟨⟨e, among, ?_, ofType, ofOperands, ofClass⟩,
        fun v => Marked.atAttemptsFrom_matchesShape (k v) inside (later v trivial)⟩
      split
      · rw [Numbering.occurrence_site]; exact atSite
      · exact atSite
  | .call (.begin o at_) k, inside, ⟨_, later⟩ => by
      by_cases numbered : inside.isNone ∧ o = owner ∧ at_.site = site
      · cases inside with
        | none =>
            rw [Marked.atAttemptsFrom_begin k numbered.2]
            exact Marked.atAttemptsFrom_matchesShape (k (ν at_)) _ (later _ trivial)
        | some _ => exact nomatch numbered.1
      · rw [Marked.atAttemptsFrom_begin_passes k numbered]
        exact Marked.atAttemptsFrom_matchesShape (k 0) inside (later 0 trivial)
  | .call (.settle o at_) k, inside, ⟨_, later⟩ => by
      by_cases closes : inside.isSome ∧ o = owner ∧ at_.site = site
      · cases inside with
        | none => exact nomatch closes.1
        | some _ =>
            rw [Marked.atAttemptsFrom_settle k closes.2]
            exact Marked.atAttemptsFrom_matchesShape (k ()) _ (later () trivial)
      · rw [Marked.atAttemptsFrom_settle_passes k closes]
        exact Marked.atAttemptsFrom_matchesShape (k ()) inside (later () trivial)

/-- **At a numbering, the events are still the shape's in order.** -/
theorem Marked.atAttemptsFrom_followsEvents :
    ∀ (p : Marked M A) (es : List (ShapeEvent V)) (inside : Option Nat),
      Marked.FollowsEvents M es p →
      Protocol.FollowsEvents M es (Marked.atAttemptsFrom M site owner ν inside p)
  | .done _, [], _, _ => trivial
  | .done _, _ :: _, _, h => nomatch h
  | .halt _, [], _, _ => trivial
  | .halt _, _ :: _, _, _ => trivial
  | .call (.event (.flow ..)) k, _ :: rest, inside, ⟨h1, h2, h2', h3, later⟩ => by
      rw [Marked.atAttemptsFrom_flow]
      exact ⟨h1, h2, h2', h3, Marked.atAttemptsFrom_followsEvents (k ()) rest inside later⟩
  | .call (.event (.given kind o hearers at_ ins payload τ)) k, _ :: rest, inside,
      ⟨h1, h2, h2', h3, later⟩ => by
      rw [Marked.atAttemptsFrom_given]
      refine ⟨?_, h2, h2', h3,
        fun v => Marked.atAttemptsFrom_followsEvents (k v) rest inside (later v)⟩
      split
      · rw [Numbering.occurrence_site]; exact h1
      · exact h1
  | .call (.event (.flow ..)) _, [], _, h => nomatch h
  | .call (.event (.given ..)) _, [], _, h => nomatch h
  | .call (.begin o at_) k, es, inside, h => by
      by_cases numbered : inside.isNone ∧ o = owner ∧ at_.site = site
      · cases inside with
        | none =>
            rw [Marked.atAttemptsFrom_begin k numbered.2]
            exact Marked.atAttemptsFrom_followsEvents (k (ν at_)) es _ (h _)
        | some _ => exact nomatch numbered.1
      · rw [Marked.atAttemptsFrom_begin_passes k numbered]
        exact Marked.atAttemptsFrom_followsEvents (k 0) es inside (h 0)
  | .call (.settle o at_) k, es, inside, h => by
      by_cases closes : inside.isSome ∧ o = owner ∧ at_.site = site
      · cases inside with
        | none => exact nomatch closes.1
        | some _ =>
            rw [Marked.atAttemptsFrom_settle k closes.2]
            exact Marked.atAttemptsFrom_followsEvents (k ()) es _ h
      · rw [Marked.atAttemptsFrom_settle_passes k closes]
        exact Marked.atAttemptsFrom_followsEvents (k ()) es inside h

/-! ## No occurrence twice -/

/-- At a numbering, every occurrence is one of the process with its marks, where it was or
under the frame of an attempt at the site. -/
theorem Marked.atAttemptsFrom_occsIn {P : Occurrence → Prop} :
    ∀ (p : Marked M A) (inside : Option Nat), p.OccsAll (MarkedOp.occurrence M) P →
      Protocol.OccsIn M
        (fun at' => ∃ at_, P at_ ∧ (at' = at_ ∨ ∃ i, at' = at_.under (.attempt site.key i)))
        (Marked.atAttemptsFrom M site owner ν inside p)
  | .done _, _, _ => trivial
  | .halt _, _, _ => trivial
  | .call (.event (.flow kind giver getters at_ τ x)) k, inside, ⟨here, later⟩ => by
      rw [Marked.atAttemptsFrom_flow]
      exact ⟨⟨at_, here _ rfl, .inl rfl⟩,
        fun u => Marked.atAttemptsFrom_occsIn (k u) inside (later u)⟩
  | .call (.event (.given kind o hearers at_ ins payload τ)) k, inside, ⟨here, later⟩ => by
      rw [Marked.atAttemptsFrom_given]
      refine ⟨⟨at_, here _ rfl, ?_⟩,
        fun v => Marked.atAttemptsFrom_occsIn (k v) inside (later v)⟩
      split
      · exact Numbering.occurrence_moved inside kind hearers at_
      · exact .inl rfl
  | .call (.begin o at_) k, inside, ⟨_, later⟩ => by
      by_cases numbered : inside.isNone ∧ o = owner ∧ at_.site = site
      · cases inside with
        | none =>
            rw [Marked.atAttemptsFrom_begin k numbered.2]
            exact Marked.atAttemptsFrom_occsIn (k (ν at_)) _ (later _)
        | some _ => exact nomatch numbered.1
      · rw [Marked.atAttemptsFrom_begin_passes k numbered]
        exact Marked.atAttemptsFrom_occsIn (k 0) inside (later 0)
  | .call (.settle o at_) k, inside, ⟨_, later⟩ => by
      by_cases closes : inside.isSome ∧ o = owner ∧ at_.site = site
      · cases inside with
        | none => exact nomatch closes.1
        | some _ =>
            rw [Marked.atAttemptsFrom_settle k closes.2]
            exact Marked.atAttemptsFrom_occsIn (k ()) _ (later ())
      · rw [Marked.atAttemptsFrom_settle_passes k closes]
        exact Marked.atAttemptsFrom_occsIn (k ()) inside (later ())

/-- **At a numbering, no occurrence is asked twice**, where the occurrences of the process
with its marks are a program's and none of them is asked twice. -/
theorem Marked.atAttemptsFrom_uniqueOccs :
    ∀ (p : Marked M A) (inside : Option Nat),
      p.OccsAll (MarkedOp.occurrence M) Occurrence.OfProgram →
      p.OccsOnce (MarkedOp.occurrence M) →
      Protocol.UniqueOccs M (Marked.atAttemptsFrom M site owner ν inside p)
  | .done _, _, _, _ => trivial
  | .halt _, _, _, _ => trivial
  | .call (.event (.flow kind giver getters at_ τ x)) k, inside, ⟨here, later⟩, once => by
      rw [Marked.atAttemptsFrom_flow]
      exact fun u =>
        ⟨Protocol.occsIn_mono M
            (fun _ ⟨b, ⟨programB, apart⟩, movedB⟩ =>
              Numbering.moved_ne (here _ rfl) programB apart (.inl rfl) movedB)
            (Marked.atAttemptsFrom_occsIn (k u) inside
              (Process.OccsAll.and (later u) ((once u).1 _ rfl))),
          Marked.atAttemptsFrom_uniqueOccs (k u) inside (later u) (once u).2⟩
  | .call (.event (.given kind o hearers at_ ins payload τ)) k, inside, ⟨here, later⟩, once => by
      rw [Marked.atAttemptsFrom_given]
      have moved : (if o = owner then Numbering.occurrence site inside kind hearers at_
          else at_) = at_ ∨
          ∃ i, (if o = owner then Numbering.occurrence site inside kind hearers at_ else at_) =
            at_.under (.attempt site.key i) := by
        split
        · exact Numbering.occurrence_moved inside kind hearers at_
        · exact .inl rfl
      exact fun v =>
        ⟨Protocol.occsIn_mono M
            (fun _ ⟨b, ⟨programB, apart⟩, movedB⟩ =>
              Numbering.moved_ne (here _ rfl) programB apart moved movedB)
            (Marked.atAttemptsFrom_occsIn (k v) inside
              (Process.OccsAll.and (later v) ((once v).1 _ rfl))),
          Marked.atAttemptsFrom_uniqueOccs (k v) inside (later v) (once v).2⟩
  | .call (.begin o at_) k, inside, ⟨_, later⟩, once => by
      by_cases numbered : inside.isNone ∧ o = owner ∧ at_.site = site
      · cases inside with
        | none =>
            rw [Marked.atAttemptsFrom_begin k numbered.2]
            exact Marked.atAttemptsFrom_uniqueOccs (k (ν at_)) _ (later _) (once _).2
        | some _ => exact nomatch numbered.1
      · rw [Marked.atAttemptsFrom_begin_passes k numbered]
        exact Marked.atAttemptsFrom_uniqueOccs (k 0) inside (later 0) (once 0).2
  | .call (.settle o at_) k, inside, ⟨_, later⟩, once => by
      by_cases closes : inside.isSome ∧ o = owner ∧ at_.site = site
      · cases inside with
        | none => exact nomatch closes.1
        | some _ =>
            rw [Marked.atAttemptsFrom_settle k closes.2]
            exact Marked.atAttemptsFrom_uniqueOccs (k ()) _ (later ()) (once ()).2
      · rw [Marked.atAttemptsFrom_settle_passes k closes]
        exact Marked.atAttemptsFrom_uniqueOccs (k ()) inside (later ()) (once ()).2

end

/-! ## A typed protocol at a numbering of its attempts -/

section
variable {V : Vocabulary} (M : Model V)

/-- **At every numbering of its attempts, the events of a typed protocol are events of its
shape.** -/
theorem protocolMarked_atAttempts_matchesShape (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (args : HList (LVal M) hdr.ins) (site : Site) (owner : Role) (ν : Occurrence → Nat) :
    Protocol.MatchesShape M (hdr.shape.events (Frame.applications path) id)
      (Marked.atAttempts M site owner ν (protocolMarked M p callee path args)) :=
  Marked.atAttemptsFrom_matchesShape _ none (protocolMarked_matchesShape M p callee path args)

/-- **At every numbering of its attempts, the events of a typed protocol with a straight shape
are the shape's, in order.** -/
theorem protocolMarked_atAttempts_followsEvents (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (args : HList (LVal M) hdr.ins) (straight : hdr.shape.isStraightLine = true) (site : Site)
    (owner : Role) (ν : Occurrence → Nat) :
    Protocol.FollowsEvents M (hdr.shape.events (Frame.applications path) id)
      (Marked.atAttempts M site owner ν (protocolMarked M p callee path args)) :=
  Marked.atAttemptsFrom_followsEvents _ _ none
    (protocolMarked_followsEvents M p callee path args straight)

/-- **At every numbering of its attempts, no occurrence of a typed protocol is asked twice**,
from a path of frames of a program. -/
theorem protocolMarked_atAttempts_uniqueOccs (p : Typed V) {hdr : ProtocolHeader V}
    (callee : Member p.headers.protocols hdr) (path : List Frame)
    (root : Frame.AllOfProgram path) (args : HList (LVal M) hdr.ins) (site : Site)
    (owner : Role) (ν : Occurrence → Nat) :
    Protocol.UniqueOccs M
      (Marked.atAttempts M site owner ν (protocolMarked M p callee path args)) :=
  Marked.atAttemptsFrom_uniqueOccs _ none (protocolMarked_occsOfProgram M p callee path root args)
    (protocolMarked_occsOnce M p callee path args)

end

end Zkc.Core
