module

public import Demonstrandum.Source.Round.Record
public import Demonstrandum.Source.Follows.Fixed

/-!
# What a caller asks of a round

A description that calls another one takes four things of its code at a claim
(`Exported.CallableAt`): how its hearing starts, that the output claim it accepts is the one in
its packet, that its decision asks nothing that is not kept, and that its packet has three parts.
Where the code of a description is its round (`Round.Code`) they follow, at every keeping
(`Round.Code.callableAt`). Three of them hold at every claim. That the decision asks nothing which
is not kept does not: a claim may hold a handle that names no message which is kept. So the four are
asked at a claim. At a keeping of the run that a reader of the round has, the last is that the
decision of the round asks nothing that what stands behind its handles does not answer
(`Round.Code.callableAt_keeping`). A round that commits to nothing asks nothing, so it has the four
at every claim (`Demonstrandum.Source.Round.Plain`).

With answers given beforehand the interaction of the code at values agrees with the round
(`Round.Code.agree_fixed`), and an author's part is an export of it (`Round.Argument.detailed`),
which is what the code of a caller composes.
-/

namespace Demonstrandum.Source

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {Message Inner Kept : Type}

/-! ## What a caller asks -/

/-- **How the hearing of a round starts**, by its first steps: with a value or a commitment heard,
with a coin of its type, with a coin where a row has a round, or at its end where nothing is on the
wire. A computation before the first entry may end the run there. -/
def Round.Opens {α : Type} (scale : Round.Scale) :
    List Local → Hearing Message (CoinTypeOf v) (CoinOf I) α → Prop
  | [], hearing => ∃ ended, hearing = .done ended
  | .hear _ :: _, hearing | .hearHandle _ _ :: _, hearing => ∃ next, hearing = .hear next
  | .given type :: _, hearing => ∃ coin next, hearing = .coin ⟨scale.type [] type, coin⟩ next
  | .loop count _ _ _ :: rest, hearing =>
    (scale.size count = 0 ∧ Round.Opens scale rest hearing) ∨ hearing.atCoin = true
  | .shared _ :: rest, hearing => hearing = .reject ∨ Round.Opens scale rest hearing
  | .check _ _ _ :: rest, hearing => Round.Opens scale rest hearing
  | _ :: _, _ => False

variable (I) in
/-- **What a caller asks of an export that it calls**, at a claim: how its hearing starts; that
the output claim it accepts is the one in its packet; that its decision asks nothing that is not
kept; and that its packet has three parts, the last as many results as it has public verifiers. The
last three are what the rule of a linked call takes (`Demonstrandum.Source.FollowsAt.linked`), and
the first is what the error of a loop of calls reads. -/
structure Exported.CallableAt (read : Reader I Inner) (keeping : Keeping I Inner Message Kept)
    (exported : Exported v) (sizes : List Nat) (claim : Val I.carrier × Kept) : Prop where
  starts : Round.Opens (I := I) (Round.scaleOf exported.description sizes)
    (Round.publicView exported.description).body.steps
    ((exported.detailedAt I read keeping sizes).hearing claim)
  selects : Selecting (exported.detailedAt I read keeping sizes)
    (fun packet => (outputOf packet.1, packet.2)) claim
  settled : exported.SettledAt I read keeping sizes claim
  shaped : ∀ path packet,
    ((exported.detailedAt I read keeping sizes).hearing claim).advance path =
        some (.done packet) →
      ∃ fields returned kept, packet.1 = .tuple [fields, returned, .tuple kept] ∧
        kept.length = exported.description.source.signature.verifiers.length

end

public section

variable {v : Vocabulary} {I : Interpretation v} {Message Inner Kept : Type}

/-- What a program ends with where a keeping hears it. -/
theorem Keeping.advance_hearing (keeping : Keeping I Inner Message Kept) {View : Type}
    (hearing : Hearing Inner (CoinTypeOf v) (CoinOf I) View) (kept : Kept)
    (path : Path Message (CoinTypeOf v) (CoinOf I)) {ended : View × Kept}
    (found : (keeping.hearing kept hearing).advance path = some (.done ended)) :
    ∃ inner, hearing.advance inner = some (.done ended.1) := by
  change (hearing.keeping keeping.hears keeping.after kept).advance path = _ at found
  induction hearing generalizing kept path with
  | done view =>
    rcases path with _ | ⟨_ | _, _⟩ <;> simp only [Hearing.keeping, Hearing.advance] at found
    · cases found
      exact ⟨[], rfl⟩
    · cases found
    · cases found
  | reject => rcases path with _ | ⟨_ | _, _⟩ <;> cases found
  | hear next inner =>
    rcases path with _ | ⟨message | ⟨type, value⟩, path⟩
    · cases found
    · obtain ⟨before, reached⟩ := inner _ _ path found
      exact ⟨.heard (keeping.hears kept message) :: before, reached⟩
    · cases found
  | coin type next inner =>
    rcases path with _ | ⟨message | ⟨said, value⟩, path⟩
    · cases found
    · cases found
    · by_cases same : said = type
      · subst same
        simp only [Hearing.keeping, Hearing.advance, ↓reduceDIte] at found
        obtain ⟨before, reached⟩ := inner _ _ path found
        exact ⟨.coin said value :: before, by simpa [Hearing.advance] using reached⟩
      · simp [Hearing.keeping, Hearing.advance, same] at found

/-- How a round starts, at a hearing in step, with what is kept. -/
theorem Round.Opens.keeping {View Later : Type} (keeping : Keeping I Inner Message Kept)
    {related : View → Later → Prop} {scale : Round.Scale} {kept : Kept}
    {hearing : Hearing Inner (CoinTypeOf v) (CoinOf I) View}
    {other : Hearing Inner (CoinTypeOf v) (CoinOf I) Later}
    (inStep : Hearing.InStep related hearing other) :
    (steps : List Local) → Round.Opens scale steps other →
      Round.Opens scale steps (keeping.hearing kept hearing)
  | [], ⟨_, same⟩ => by subst same; cases inStep; exact ⟨_, rfl⟩
  | .hear _ :: _, ⟨_, same⟩ | .hearHandle _ _ :: _, ⟨_, same⟩ => by
    subst same; cases inStep; exact ⟨_, rfl⟩
  | .given _ :: _, ⟨_, _, same⟩ => by subst same; cases inStep; exact ⟨_, _, rfl⟩
  | .loop _ _ _ _ :: rest, .inl ⟨empty, opens⟩ =>
    .inl ⟨empty, Round.Opens.keeping keeping inStep rest opens⟩
  | .loop _ _ _ _ :: _, .inr atCoin => .inr (by
    cases inStep with
    | coin => rfl
    | done | reject | hear => cases atCoin)
  | .shared _ :: rest, .inl same => by subst same; cases inStep; exact .inl rfl
  | .shared _ :: rest, .inr opens => .inr (Round.Opens.keeping keeping inStep rest opens)
  | .check _ _ _ :: rest, opens => Round.Opens.keeping keeping inStep rest opens

/-- How a round starts, with its transcript through a function. -/
theorem Round.Opens.map {View Later : Type} {scale : Round.Scale} (change : View → Later)
    {hearing : Hearing Message (CoinTypeOf v) (CoinOf I) View} :
    (steps : List Local) → Round.Opens scale steps hearing →
      Round.Opens scale steps (hearing.map change)
  | [], ⟨_, same⟩ => by subst same; exact ⟨_, rfl⟩
  | .hear _ :: _, ⟨_, same⟩ | .hearHandle _ _ :: _, ⟨_, same⟩ => by subst same; exact ⟨_, rfl⟩
  | .given _ :: _, ⟨_, _, same⟩ => by subst same; exact ⟨_, _, rfl⟩
  | .loop _ _ _ _ :: rest, .inl ⟨empty, opens⟩ => .inl ⟨empty, Round.Opens.map change rest opens⟩
  | .loop _ _ _ _ :: _, .inr atCoin => .inr ((Hearing.atCoin_map hearing change).trans atCoin)
  | .shared _ :: rest, .inl same => by subst same; exact .inl rfl
  | .shared _ :: rest, .inr opens => .inr (Round.Opens.map change rest opens)
  | .check _ _ _ :: rest, opens => Round.Opens.map change rest opens

/-- A row opens a hearing with a coin where it has a round, and with what follows it where it has
none. -/
theorem Round.opens_row {Later : Type} {scale : Round.Scale} :
    (count : Nat) → (types : Fin count → List GroundTy) →
    (∀ round, ∀ type ∈ types round, GroundTy.isCoin v.coinType type = true) →
    (∀ round, types round ≠ []) →
    (next : ((round : Fin count) → ElAll I.carrier (types round)) →
      Hearing Message (CoinTypeOf v) (CoinOf I) Later) →
    (steps : List Local) → (∀ values, Round.Opens scale steps (next values)) →
    (count = 0 ∧ Round.Opens scale steps ((Round.challengeRow I count types).bind next)) ∨
      ((Round.challengeRow I count types).bind next).atCoin = true
  | 0, _, _, _, _, _, each => .inl ⟨rfl, each _⟩
  | _ + 1, types, coins, nonempty, next, _, _ =>
    .inr (Round.atCoin_challengeRow _ types coins ⟨0, nonempty 0⟩ next)

/-- **How the steps of a round open its hearing**, where its challenges are of coin types. -/
theorem Round.opens_hears {At : OracleLabel → Type} {reading : Round.Reading I Message At}
    {name : Round.Naming At} {bench : Bench I} {scale : Round.Scale} (steps : List Local)
    (inClass : steps.all Round.isStep = true)
    (coins : ∀ type, .given type ∈ steps → GroundTy.isCoin v.coinType (scale.type [] type) = true)
    (rows : ∀ count body, .loop count [] [] (.mk body []) ∈ steps →
      ∀ round, ∀ type ∈ Round.rowTypes scale count body round,
        GroundTy.isCoin v.coinType type = true)
    (before : Handles OracleLabel At) (held : List (Val I.carrier)) :
    Round.Opens scale steps (Round.hears reading name bench scale steps before held) := by
  induction steps generalizing before held with
  | nil => exact ⟨_, rfl⟩
  | cons step rest inner =>
    obtain ⟨here, later⟩ := Bool.and_eq_true_iff.mp inClass
    have opens := inner later (fun type member => coins type (.tail _ member))
      fun count body member => rows count body (.tail _ member)
    rcases Round.step_cases here with ⟨type, rfl⟩ | ⟨type, rfl⟩ | ⟨action, rfl⟩ | ⟨_, _, _, rfl⟩ |
      ⟨_, _, rfl⟩ | row
    · exact ⟨_, rfl⟩
    · exact ⟨coins type (.head _), _, Round.challenge_bind (coins type (.head _)) _⟩
    · rw [Round.hears_shared]
      cases Round.valueOf I (Round.nothingKnown I) (actionMeaning bench [] held action) with
      | none => exact .inl rfl
      | some value => exact .inr (opens _ _)
    · exact opens before held
    · exact ⟨_, rfl⟩
    · obtain ⟨count, type, others, rfl, -⟩ := Round.eq_row row
      exact Round.opens_row _ _ (rows count _ (.head _)) (fun _ => List.cons_ne_nil _ _) _ rest
        fun _ => (opens before _).map _ rest

/-! ## What a caller asks, of the code that is a round -/

namespace Round.Code

variable {exported : Exported v} {sizes : List Nat}

/-- **What the code of a round ends with**, at every keeping: the entries of the wire, the output
claim, which is the round's wherever the round gives one, and a result of each public verifier. -/
theorem ends (code : Round.Code I exported sizes) (read : Reader I Inner)
    (keeping : Keeping I Inner Message Kept) {claim : Val I.carrier × Kept}
    {path : Path Message (CoinTypeOf v) (CoinOf I)} {packet : Val I.carrier × Kept}
    (reached : ((exported.detailedAt I read keeping sizes).hearing claim).advance path =
      some (.done packet)) :
    ∃ (values : Round.Values I (Name OracleLabel) (Round.wire exported.description sizes))
      (output : Val I.carrier) (kept : List (Val I.carrier)),
      packet.1 = .tuple [.tuple (Round.fields Round.byName _ [] values), output, .tuple kept] ∧
      kept.length = exported.description.source.signature.verifiers.length ∧
      ∀ known result, Round.outputAt I known exported.description sizes claim.1
        (Round.fields Round.byName _ [] values) = pure result → output = result := by
  obtain ⟨inner, found⟩ := keeping.advance_hearing _ _ path reached
  obtain ⟨values, -, output, kept, held⟩ := (code.runs read claim.1).swap.endAt inner found
  exact ⟨values, output, kept, held⟩

/-- Where the decision of the round asks nothing without an answer, that of the code does so. -/
theorem settledAt (code : Round.Code I exported sizes) (read : Reader I Inner)
    (keeping : Keeping I Inner Message Kept) {claim : Val I.carrier × Kept}
    (settles : ∀ (known : Known I)
      (values : Round.Values I (Name OracleLabel) (Round.wire exported.description sizes)),
      Settled (Round.outputAt I known exported.description sizes claim.1
        (Round.fields Round.byName _ [] values))) :
    exported.SettledAt I read keeping sizes claim := by
  intro path packet reached
  obtain ⟨values, output, kept, shape, -, -⟩ := code.ends read keeping reached
  rw [shape]
  change Settled (judgedBy I _ (linkedDecision I exported.description sizes claim.1
    (.tuple (Round.fields Round.byName _ [] values))))
  rw [code.decides]
  exact settles _ values

/-- **What a caller asks of a description it has at a claim, where its code is a round**, at every
reading and everything kept: where the round starts as its steps say, and its decision asks nothing
that is not kept. -/
theorem callableAt (code : Round.Code I exported sizes) (read : Reader I Inner)
    (keeping : Keeping I Inner Message Kept) {claim : Val I.carrier × Kept}
    (opens : Round.Opens (Round.scaleOf exported.description sizes)
      (Round.publicView exported.description).body.steps
      (Round.hears (Round.Reading.names read) Round.byName (benchOf I exported.description sizes)
        (Round.scaleOf exported.description sizes)
        (Round.publicView exported.description).body.steps [] [claim.1]))
    (settled : exported.SettledAt I read keeping sizes claim) :
    exported.CallableAt I read keeping sizes claim where
  starts := Round.Opens.keeping keeping (code.runs read claim.1) _ opens
  selects := by
    rintro path packet ⟨result, after⟩ reached ⟨accepted, rfl⟩
    obtain ⟨values, output, kept, shape, -, same⟩ := code.ends read keeping reached
    rw [shape] at accepted
    change judgedBy I _ (linkedDecision I exported.description sizes claim.1
      (.tuple (Round.fields Round.byName _ [] values))) = _ at accepted
    rw [code.decides] at accepted
    refine Prod.ext ?_ rfl
    change outputOf packet.1 = result
    rw [shape]
    exact same _ _ accepted
  settled := settled
  shaped := by
    intro path packet reached
    obtain ⟨values, output, kept, shape, count, -⟩ := code.ends read keeping reached
    exact ⟨_, output, kept, shape, count⟩

/-- **Where the decision of the round asks nothing that what stands behind its handles does not
answer, the decision of the code asks nothing that is not kept**, at every keeping of the run that
a reader of the round has. -/
theorem settledAt_keeping {At : OracleLabel → Type} (code : Round.Code I exported sizes)
    (sized : sizes.length = naturalsOf exported.description) {read : Reader I Inner}
    {keeping : Keeping I Inner Message Kept} {reading : Round.Reading I Message At}
    {behind : Round.Behind I At} {stands : Kept → Handles OracleLabel At → Prop}
    (keeps : Round.Keeps read keeping reading behind stands) {claim : Val I.carrier × Kept}
    {before : Handles OracleLabel At} (stood : stands claim.2 before)
    (settles : ∀ values : Round.Values I At (Round.wire exported.description sizes),
      Settled (Round.outputAt I (behind.answers (Round.committed _ before values))
        exported.description sizes claim.1 (Round.fields behind.name _ before values))) :
    exported.SettledAt I read keeping sizes claim := by
  intro path packet reached
  obtain ⟨values, -, _, _, -, -, judged, -⟩ :=
    (code.inStep sized keeps stood).swap.endAt path reached
  rw [judged]
  exact settles values

/-- **What a caller asks of a description it has at a claim, where its code is a round**, at every
keeping of the run that a reader of the round has: where the round starts as its steps say, and
its decision asks nothing that what stands behind its handles does not answer. -/
theorem callableAt_keeping {At : OracleLabel → Type} (code : Round.Code I exported sizes)
    (sized : sizes.length = naturalsOf exported.description) {read : Reader I Inner}
    {keeping : Keeping I Inner Message Kept} {reading : Round.Reading I Message At}
    {behind : Round.Behind I At} {stands : Kept → Handles OracleLabel At → Prop}
    (keeps : Round.Keeps read keeping reading behind stands) {claim : Val I.carrier × Kept}
    {before : Handles OracleLabel At} (stood : stands claim.2 before)
    (opens : Round.Opens (Round.scaleOf exported.description sizes)
      (Round.publicView exported.description).body.steps
      (Round.hears (Round.Reading.names read) Round.byName (benchOf I exported.description sizes)
        (Round.scaleOf exported.description sizes)
        (Round.publicView exported.description).body.steps [] [claim.1]))
    (settles : ∀ values : Round.Values I At (Round.wire exported.description sizes),
      Settled (Round.outputAt I (behind.answers (Round.committed _ before values))
        exported.description sizes claim.1 (Round.fields behind.name _ before values))) :
    exported.CallableAt I read keeping sizes claim :=
  code.callableAt read keeping opens (code.settledAt_keeping sized keeps stood settles)

end Round.Code

/-- **A challenge of a checked description is of a coin type**, at every size. -/
theorem Round.isCoin_of_given (I : Interpretation v) (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description) {type : Ty}
    (member : .given type ∈ (Round.publicView exported.description).body.steps) :
    GroundTy.isCoin v.coinType ((Round.scaleOf exported.description sizes).type [] type) =
      true := by
  unfold Round.publicView at member
  cases viewed : exported.description.source.view [] with
  | error _ => rw [viewed] at member; cases member
  | ok view =>
    rw [viewed] at member
    obtain ⟨admitted, -⟩ :=
      (steps_stand (I := I) exported.supported.1 viewed sized).2 type (.inr member)
    rw [Round.scaleOf_type (I := I)]
    exact isCoin_coinOf Core.coin _ _ rfl admitted

/-- **The challenges of a row of a checked description are of coin types**, at every size and in
every round. -/
theorem Round.isCoin_of_row (I : Interpretation v) (exported : Exported v) {sizes : List Nat}
    (sized : sizes.length = naturalsOf exported.description) {count : Size}
    {held : List (Ty × Nat)} {read : List Nat} {body : List Local} {yields : List Nat}
    (member : .loop count held read (.mk body yields) ∈
      (Round.publicView exported.description).body.steps) :
    ∀ round, ∀ type ∈ Round.rowTypes (Round.scaleOf exported.description sizes) count body round,
      GroundTy.isCoin v.coinType type = true := by
  unfold Round.publicView at member
  cases viewed : exported.description.source.view [] with
  | error _ => rw [viewed] at member; cases member
  | ok view =>
    rw [viewed] at member
    intro round type inside
    obtain ⟨written, given, rfl⟩ := Round.mem_challengeTypes inside
    have admitted := (loops_stand (I := I) exported.supported.1 viewed sized member).2 written given
      round.val ((Round.scaleOf exported.description sizes).size count - round.val - 1)
    rw [Round.scaleOf_type (I := I)]
    exact isCoin_coinOf Core.coin _ _ rfl admitted

/-! ## With answers given beforehand -/

namespace Round

/-- What stands behind the handles of a run whose answers are given beforehand: their names. -/
abbrev Behind.fixed (answers : QueryImpl (Asks I) Id) : Behind I (Name OracleLabel) :=
  .names ⟨fun asked => some (answers asked)⟩

/-- **The round of a description with answers given beforehand.** -/
abbrev fixed (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
    (root : ResolvedDescription) (sizes : List Nat) :
    Interaction Message (CoinTypeOf v) (CoinOf I) (Val I.carrier)
      (Values I (Name OracleLabel) (wire root sizes)) (Val I.carrier) :=
  interaction (Reading.names read) (.fixed answers) [] root sizes

variable {exported : Exported v} {sizes : List Nat} (read : Reader I Message)
  (answers : QueryImpl (Asks I) Id)

/-- **With answers given beforehand the code is its round, at values**: the hearings are in step,
and the two accept the same. -/
theorem Code.agree_fixed (code : Code I exported sizes)
    (sized : sizes.length = naturalsOf exported.description) :
    (exported.detailed I read answers sizes).Agree
      (fixed read answers exported.description sizes) := by
  refine (Exported.agree_fixed read answers exported sizes).trans
    (Interaction.agree_of_agreeAt fun claim => ?_)
  have inStep := code.inStep sized (keeps_names read answers) (claim := (claim, ())) (before := [])
    trivial
  refine ⟨inStep.weaken ?_, inStep.swap.weaken ?_⟩
  · rintro packet values ⟨_, _, _, _, judged, -⟩ _ ⟨output, ⟨accepted, -⟩, rfl⟩
    exact judged.symm.trans accepted
  · rintro values packet ⟨_, _, _, _, judged, -⟩ output accepted
    exact ⟨(output, packet.2), ⟨judged.trans accepted, rfl⟩, rfl⟩

/-- **An author's part is an export of the code at values**, which is what the code of a caller
composes. -/
@[expose]
noncomputable def Argument.detailed [∀ type, SampleableType (CoinOf I type)]
    {valid : El I.carrier (claimType exported.description sizes) → Prop}
    {holds : El I.carrier (outputType exported.description sizes) → Prop}
    (argument : Argument (.fixed answers) exported.description sizes valid holds)
    (code : Code I exported sizes) (sized : sizes.length = naturalsOf exported.description) :
    Export (exported.detailed I read answers sizes) (reads I _ valid) (reads I _ holds) :=
  (argument.export code (Reading.names read)).ofInside (code.agree_fixed read answers sized).1

/-- The same of the interaction of an export. -/
@[expose]
noncomputable def Argument.interaction [∀ type, SampleableType (CoinOf I type)]
    {valid : El I.carrier (claimType exported.description sizes) → Prop}
    {holds : El I.carrier (outputType exported.description sizes) → Prop}
    (argument : Argument (.fixed answers) exported.description sizes valid holds)
    (code : Code I exported sizes) (sized : sizes.length = naturalsOf exported.description) :
    Export (exported.interaction I read answers sizes) (reads I _ valid) (reads I _ holds) :=
  (argument.detailed read answers code sized).ofInside
    (Exported.interaction_agree_detailed read answers exported sizes).1

/-- The errors of the interaction of an export are the author's. -/
theorem Argument.interaction_error [∀ type, SampleableType (CoinOf I type)]
    {valid : El I.carrier (claimType exported.description sizes) → Prop}
    {holds : El I.carrier (outputType exported.description sizes) → Prop}
    (argument : Argument (.fixed answers) exported.description sizes valid holds)
    (code : Code I exported sizes) (sized : sizes.length = naturalsOf exported.description)
    (claim : Val I.carrier) (path : Path Message (CoinTypeOf v) (CoinOf I)) :
    (argument.interaction read answers code sized).error claim path =
      argument.errors.at (Path.messages path).length :=
  argument.export_error code (Reading.names read) claim path

/-- The errors of the export of the code at values are at most a bound of the author's. -/
theorem Argument.detailed_error_le [∀ type, SampleableType (CoinOf I type)]
    {valid : El I.carrier (claimType exported.description sizes) → Prop}
    {holds : El I.carrier (outputType exported.description sizes) → Prop}
    (argument : Argument (.fixed answers) exported.description sizes valid holds)
    (code : Code I exported sizes) (sized : sizes.length = naturalsOf exported.description)
    {largest : ENNReal} (within : argument.errors.Within largest) (claim : Val I.carrier)
    (path : Path Message (CoinTypeOf v) (CoinOf I)) :
    (argument.detailed read answers code sized).error claim path ≤ largest :=
  argument.export_error_le code (Reading.names read) within claim path

end Round

end

end Demonstrandum.Source
