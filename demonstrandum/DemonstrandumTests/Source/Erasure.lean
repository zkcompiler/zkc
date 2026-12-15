module

public import Demonstrandum.Source.Erasure
public import DemonstrandumTests.Source.Blocks
public import DemonstrandumTests.Source.TwoCalls
import DemonstrandumTests.Support.KernelRfl

/-!
The blocks of a description from its projections, on descriptions and frames written by hand.

The erasure of a step is one step of the hearer where the step reads an entry; a coin of
another role reads one and has no erasure. The erasure of two parts is the erasure of each, the
second at the renaming after the first: at the renaming before it, a branch on a value heard in
the first part has none. A node's view reads, step by step, what its step gives the group; a
value that the verifier says is no entry for it but one for the view of no role, and has no
erasure. The body of the description with two calls splits where the erasure splits its
hearer.

A frame is coherent at a renaming where each value of the decision that the renaming sends to
the hearer is held by both. The frame of a claim is coherent at the renaming of the claim, not
at the erasure's first renaming where the verifier holds a witness. Each step keeps a frame
coherent at the renaming after it, not at the renaming before it.
-/

namespace DemonstrandumTests.Source.Erasure

open Demonstrandum Demonstrandum.Source Quod.Datum DemonstrandumTests.Sources
  DemonstrandumTests.Source.Blocks

@[expose] public section

/-! ## The length of an erasure -/

-- `Local.eraseStep_length`: a heard value is one step of the hearer.
example : ([.hear .bool] : List Hears).length = Local.entriesRead (.hear .bool) :=
  Local.eraseStep_length (protocols := []) (names := []) (after := [some 0]) rfl

/-- **Control of `Local.eraseStep_length`**: a coin of another role reads an entry, and has no
erasure. -/
theorem given_not_erased : Local.entriesRead (.given .bool) = 1 ∧
    (Local.eraseStep [] [] (.given .bool)).toOption = none :=
  ⟨rfl, rfl⟩

/-- Steps of the decision: a heard value, a shared computation and a told check. -/
def heardThenChecked : List Local :=
  [.hear .bool, .shared (.compute unit (.tuple [])), .check 0 [] [0]]

-- `Local.eraseFrom_length`: three steps, one entry read, one step of the hearer.
example : ([.hear .bool] : List Hears).length = Local.reads heardThenChecked :=
  Local.eraseFrom_length (protocols := []) (names := [some 0]) (by kernel_rfl)

/-- **Control of `Local.eraseFrom_length`**: the erasure has as many steps as entries read, not
as many as steps. -/
theorem heardThenChecked_length : heardThenChecked.length ≠ Local.reads heardThenChecked := by
  decide

/-- A branch on the value at position one. -/
def branchOnOne : Local := .branch .boolean 1 true [] [.mk [] [], .mk [] []]

-- `Local.eraseFrom_append`: a heard value, then a branch on the value before it.
example : ∃ middle hearsFirst hearsSecond,
    Local.eraseFrom [] [some 0] [.hear .bool] = .ok hearsFirst ∧
      Local.eraseFrom [] middle [branchOnOne] = .ok hearsSecond ∧
        [.hear .bool, .branch .boolean 1 [[], []]] = hearsFirst ++ hearsSecond :=
  Local.eraseFrom_append (first := [.hear .bool]) (second := [branchOnOne]) (by kernel_rfl)

/-- **Control of `Local.eraseFrom_append`**: the second part is erased at the renaming after
the first; at the renaming before it, the branch's subject is not held. -/
theorem branch_before_not_erased :
    (Local.eraseFrom [] [some 0] [branchOnOne]).toOption = none := by
  kernel_rfl

/-! ## The views read the same entries -/

/-- A send of the prover, of the value at position zero. -/
def proverSends : Step := .send 0 .bool 0

/-- A send of the verifier. -/
def verifierSends : Step := .send 1 .bool 0

/-- The place of the claim alone, which every role holds. -/
def claimLevels : GroupLevels := ⟨[some 0], 1⟩

/-- Whether a role is the verifier. -/
def isVerifier (role : Nat) : Bool := role == 1

-- `LayoutNode.view_entries`: the view of no role hears what the prover says.
example : ([Local.hear .bool] : List Local).map Local.entriesRead =
    Step.entriesAt (fun _ => false) proverSends :=
  LayoutNode.view_entries (names := claimLevels) (binds := []) (wire := []) (blocks := [])
    (after := claimLevels) rfl

/-- **Control of `LayoutNode.view_entries`**: what the view reads turns on the group: the
prover's own view says the value and reads no entry. -/
theorem prover_view_reads_none : Step.entriesAt (· == 0) proverSends ≠
    Step.entriesAt (fun _ => false) proverSends := by
  decide

-- `LayoutNode.view_erased_entries`: the verifier hears what the prover says, as the view of no
-- role does.
example : Step.entriesAt isVerifier proverSends = Step.entriesAt (fun _ => false) proverSends :=
  LayoutNode.view_erased_entries (names := claimLevels) (binds := []) (wire := []) (blocks := [])
    (after := claimLevels) (steps := [.hear .bool]) rfl
    (protocols := []) (start := [some 0]) (hears := [.hear .bool]) rfl

/-- **Control of `LayoutNode.view_erased_entries`**: where the verifier says the value, its view
reads no entry while the view of no role reads one, and its view has no erasure. -/
theorem verifier_says_not_erased :
    (LayoutNode.node verifierSends [] [] []).view isVerifier claimLevels =
        .ok ([.say .bool 0], claimLevels) ∧
      Step.entriesAt isVerifier verifierSends ≠ Step.entriesAt (fun _ => false) verifierSends ∧
      (Local.eraseFrom [] [some 0] [.say .bool 0]).toOption = none :=
  ⟨rfl, by decide, rfl⟩

-- `LayoutNode.views_entries`: over nodes, the view of no role and the verifier's read alike.
example : ([Local.hear .bool] : List Local).map Local.entriesRead =
    ([Local.hear .bool] : List Local).map Local.entriesRead :=
  LayoutNode.views_entries (hasPublic := fun _ => false) (hasVerifier := isVerifier)
    (fun _ => rfl) (protocols := []) (nodes := [.node proverSends [] [] []])
    (namesPublic := claimLevels) (namesVerifier := claimLevels) (afterPublic := claimLevels)
    (afterVerifier := claimLevels) (start := [some 0]) (hears := [.hear .bool]) rfl rfl rfl

/-- **Control of `LayoutNode.views_entries`**: where the verifier says a value, the two views
read differently. -/
theorem views_differ_where_verifier_says :
    LayoutNode.views (fun _ => false) [.node verifierSends [] [] []] claimLevels =
        .ok ([.hear .bool], claimLevels) ∧
      LayoutNode.views isVerifier [.node verifierSends [] [] []] claimLevels =
        .ok ([.say .bool 0], claimLevels) ∧
      ([Local.hear .bool] : List Local).map Local.entriesRead ≠
        ([Local.say .bool 0] : List Local).map Local.entriesRead :=
  ⟨rfl, rfl, by decide⟩

/-- A layout of the claim alone and the prover's send of it. -/
def sendsClaim : Layout :=
  ⟨[⟨.everyone, .bool⟩], .mk [.node proverSends [⟨.everyone, .bool⟩] [] []] [0]⟩

-- `Layout.view_steps`: the view of no role of the layout is the view of its node.
example : ∃ names after, LayoutNode.views ([] : List Nat).contains
    [.node proverSends [⟨.everyone, .bool⟩] [] []] names = .ok ([.hear .bool], after) :=
  Layout.view_steps (layout := sendsClaim) (view := ⟨[.bool], .mk [.hear .bool] [0]⟩)
    (by kernel_rfl)

/-- **Control of `Layout.view_steps`**: the steps of a view are the group's: the prover's view
of the same layout says the claim. -/
theorem sendsClaim_prover_view :
    (sendsClaim.view [0]).map (·.body.steps) = .ok [.say .bool 0] := by
  kernel_rfl

/-! ## The body of a description, split -/

/-- The view of no role of the description with two calls. -/
theorem parentViewed : ∃ start,
    (TwoCalls.parentAt 5).view [] = .ok ⟨start, .mk TwoCalls.parentDecides [0]⟩ := by
  have body := TwoCalls.parentView
  cases found : (TwoCalls.parentAt 5).view [] with
  | error refusal =>
    rw [found] at body
    cases body
  | ok view =>
    rcases view with ⟨start, viewBody⟩
    rw [found] at body
    simp only [Except.map, Except.ok.injEq] at body
    subst body
    exact ⟨start, rfl⟩

-- `Description.view_entries`: the parent's view reads what the steps erased to its hearer read.
example : ∃ (steps : List Local) (start : Renaming),
    Local.eraseFrom (TwoCalls.parentAt 5).protocols start steps = .ok TwoCalls.parentHears ∧
      TwoCalls.parentDecides.map Local.entriesRead = steps.map Local.entriesRead := by
  obtain ⟨_, viewed⟩ := parentViewed
  exact Description.view_entries TwoCalls.parentHearer viewed

-- `Description.split_aligned`: split after the shared computation, the hearer splits after the
-- heard bit.
example : ∃ hearsFirst hearsSecond, TwoCalls.parentHears = hearsFirst ++ hearsSecond ∧
    Local.reads (TwoCalls.parentDecides.take 2) = hearsFirst.length := by
  obtain ⟨_, viewed⟩ := parentViewed
  exact Description.split_aligned TwoCalls.parentHearer viewed 2

/-- **Control of `Description.split_aligned`**: the hearer split elsewhere is not aligned: the
first two steps of the view read one entry. -/
theorem parent_split_elsewhere :
    Local.reads (TwoCalls.parentDecides.take 2) ≠ ([] : List Hears).length := by
  decide

-- `Description.split_agree`: the block of the parent's body is the sequence of its two parts.
example : ∃ hearsFirst hearsSecond, TwoCalls.parentHears = hearsFirst ++ hearsSecond ∧
    (blockOf ⟨TwoCalls.parentHears, TwoCalls.parentDecides⟩).Agree
      ((blockOf ⟨hearsFirst, TwoCalls.parentDecides.take 2⟩).seq
        (afterOf ⟨hearsFirst, TwoCalls.parentDecides.take 2⟩)
        (blockOf ⟨hearsSecond, TwoCalls.parentDecides.drop 2⟩)) := by
  obtain ⟨_, viewed⟩ := parentViewed
  exact Description.split_agree place bench answers [] TwoCalls.parentHearer viewed 2

-- Control of `Description.split_agree`: a split that the erasure does not give does not agree
-- (`Block.append_not_agree`).
example : ¬ (blockOf (readsAhead.append hearsOnly)).Agree
    ((blockOf readsAhead).seq (afterOf readsAhead) (blockOf hearsOnly)) :=
  Block.append_not_agree

/-! ## Coherent frames -/

-- `Frame.ofClaim_coherent`.
example : (Frame.ofClaim (.bool true : V)).Coherent [some 0] := Frame.ofClaim_coherent _

/-- **Control of `Frame.ofClaim_coherent`**: the frame of a claim is not coherent at the
erasure's first renaming where the verifier holds a witness, which the decision does not
hold. -/
theorem ofClaim_not_coherent_witness :
    ¬ (Frame.ofClaim (.bool true : V)).Coherent [none, some 0] := by
  intro coherentThere
  obtain ⟨_, decided, _⟩ := coherentThere 1 0 rfl
  cases decided

/-- The coherent frame of the call: the hearer's latest value is the decision's second. -/
theorem coherent_coherent : coherent.Coherent [none, some 0] := by
  intro position held named
  rcases position with _ | _ | position
  · cases named
  · cases named
    exact ⟨.bool true, rfl, rfl⟩
  · simp at named

/-- **Control of `Frame.Coherent.claim`**: the incoherent frame of the call is not coherent at
the same renaming. -/
theorem incoherent_not_coherent : ¬ incoherent.Coherent [none, some 0] := by
  intro coherentThere
  obtain ⟨_, decided, held⟩ := coherentThere 1 0 rfl
  cases decided
  cases held

-- `Frame.Coherent.claim`: at the coherent frame the hearer and the decision hold the same bit.
example : ∃ value, coherent.hearer[0]? = some value ∧ coherent.decision[1]? = some value :=
  coherent_coherent.claim (claim := 1) rfl

-- `Block.call_agreeAt_coherent`: the call as the erasure writes it, at the coherent frame.
example : (blockOf callBlock).AgreeAt coherent checkInFrame :=
  Block.call_agreeAt_coherent read answers [] [] (child := checkerExport) (names := [none, some 0])
    (claim := 1) rfl rfl rfl rfl coherent coherent_coherent

-- Control of `Block.call_agreeAt_coherent`: at the incoherent frame the two do not agree
-- (`Block.call_not_agreeAt`), and the frame is not coherent (`incoherent_not_coherent`).
example : ¬ (blockOf callBlock).AgreeAt incoherent checkInFrame := Block.call_not_agreeAt

/-! ## Each step keeps a frame coherent at the renaming after it -/

/-- A frame after a shared computation from the frame of a claim. -/
abbrev computedOnce : Frame I.carrier := ⟨[.bool true], [.tuple [], .bool true]⟩

-- `Frame.Coherent.computed`.
example : computedOnce.Coherent (Renaming.computed [some 0]) :=
  (Frame.ofClaim_coherent (.bool true)).computed (.tuple [])

/-- **Control of `Frame.Coherent.computed`**: at the renaming before the computation the frame
is not coherent. -/
theorem computedOnce_not_coherent_before : ¬ computedOnce.Coherent [some 0] := by
  intro coherentThere
  obtain ⟨_, decided, held⟩ := coherentThere 0 0 rfl
  cases decided
  cases held

-- `Frame.Coherent.hear`.
example : (Frame.mk (.bool false :: computedOnce.hearer)
    (.bool false :: computedOnce.decision)).Coherent (Renaming.held [none, some 0]) :=
  ((Frame.ofClaim_coherent (.bool true)).computed (.tuple [])).hear (.bool false)

/-- **Control of `Frame.Coherent.hear`**: at the renaming before the heard value the frame is not
coherent. -/
theorem heard_not_coherent_before :
    ¬ (Frame.mk (.bool false :: computedOnce.hearer)
      (.bool false :: computedOnce.decision)).Coherent [none, some 0] := by
  intro coherentThere
  obtain ⟨_, decided, held⟩ := coherentThere 1 0 rfl
  cases decided
  cases held

-- `Frame.Coherent.afterCall`.
example : ((Frame.ofClaim (.bool true : V)).afterCall (.tuple []) (.bool false)).Coherent
    (Renaming.computed (Renaming.held [some 0])) :=
  (Frame.ofClaim_coherent (.bool true)).afterCall (.tuple []) (.bool false)

/-- **Control of `Frame.Coherent.afterCall`**: at the renaming after a heard value, which does
not leave room for the output, the frame after a call is not coherent. -/
theorem afterCall_not_coherent_held :
    ¬ ((Frame.ofClaim (.bool true : V)).afterCall (.tuple []) (.bool false)).Coherent
      (Renaming.held [some 0]) := by
  intro coherentThere
  obtain ⟨_, decided, held⟩ := coherentThere 0 0 rfl
  cases decided
  cases held

/-! ## The frames after accepted blocks of one step -/

/-- A block that hears a bit and runs a shared computation. -/
def heardShared : Block := ⟨[.hear .bool], [.shared (.compute unit (.tuple []))]⟩

/-- A block that hears a bit and checks the latest value. -/
def heardCheck : Block := ⟨[.hear .bool], [.check 0 [] [0]]⟩

-- `Block.hear_accepts` and `Frame.Coherent.afterHear`.
example : (⟨[.bool true], [.bool true]⟩ : Frame I.carrier) =
    ⟨.bool true :: empty.hearer, .bool true :: empty.decision⟩ :=
  Block.hear_accepts place bench answers [] (hears := [.hear .bool]) (type := .bool)
    ⟨rfl, by kernel_rfl⟩

example : (⟨[.bool true, .bool true], [.bool true, .bool true]⟩ : Frame I.carrier).Coherent
    (Renaming.held [some 0]) :=
  (Frame.ofClaim_coherent (.bool true)).afterHear place bench answers [] (hears := [.hear .bool])
    (type := .bool) (entry := .bool true) ⟨rfl, by kernel_rfl⟩

/-- **Control of `Block.hear_accepts`**: with two entries the block accepts a frame whose hearer
holds both, which is no frame of one entry. -/
theorem hear_accepts_two :
    (blockOf hearBool).accepts empty [.bool true, .bool false]
        ⟨[.bool false, .bool true], [.bool true]⟩ ∧
      ∀ entry : V, (⟨[.bool false, .bool true], [.bool true]⟩ : Frame I.carrier) ≠
        ⟨entry :: empty.hearer, entry :: empty.decision⟩ := by
  refine ⟨⟨rfl, by kernel_rfl⟩, fun entry same => ?_⟩
  simp only [Frame.mk.injEq, List.cons.injEq, reduceCtorEq, and_false, false_and] at same

-- `Block.shared_accepts` and `Frame.Coherent.afterShared`.
example : ([] : List V) = empty.hearer ∧
    ∃ value, ([.tuple []] : List V) = value :: empty.decision :=
  Block.shared_accepts place bench answers [] (hears := []) (action := .compute unit (.tuple []))
    (after := ⟨[], [.tuple []]⟩) ⟨rfl, by kernel_rfl⟩

example : computedOnce.Coherent (Renaming.computed [some 0]) :=
  (Frame.ofClaim_coherent (.bool true)).afterShared place bench answers [] (hears := [])
    (action := .compute unit (.tuple [])) ⟨rfl, by kernel_rfl⟩

/-- **Control of `Block.shared_accepts`**: where the block also hears an entry, the hearer's
values after are not the hearer's values before. -/
theorem shared_heard_moves :
    (blockOf heardShared).accepts empty [.bool true] ⟨[.bool true], [.tuple []]⟩ ∧
      ([.bool true] : List V) ≠ empty.hearer :=
  ⟨⟨rfl, by kernel_rfl⟩, by simp⟩

-- `Block.check_accepts` and `Frame.Coherent.afterCheck`.
example : (Frame.ofClaim (.bool true : V)) = Frame.ofClaim (.bool true) :=
  Block.check_accepts place bench answers [] (hears := []) (slot := 0) (naturals := [])
    (arguments := [0]) ⟨rfl, by kernel_rfl⟩

example : (Frame.ofClaim (.bool true : V)).Coherent [some 0] :=
  (Frame.ofClaim_coherent (.bool true)).afterCheck place bench answers [] (hears := [])
    (slot := 0) (naturals := []) (arguments := [0]) (after := Frame.ofClaim (.bool true))
    ⟨rfl, by kernel_rfl⟩

/-- **Control of `Block.check_accepts`**: where the block also hears an entry, the frame after
is not the frame before. -/
theorem check_heard_moves :
    (blockOf heardCheck).accepts (Frame.ofClaim (.bool true))
        [.bool true] ⟨[.bool true, .bool true], [.bool true]⟩ ∧
      (⟨[.bool true, .bool true], [.bool true]⟩ : Frame I.carrier) ≠
        Frame.ofClaim (.bool true) := by
  refine ⟨⟨rfl, by kernel_rfl⟩, fun same => ?_⟩
  simp only [Frame.ofClaim, Frame.mk.injEq, List.cons.injEq, reduceCtorEq, and_false,
    false_and] at same

-- `Block.invoke_accepts` and `Frame.Coherent.afterInvoke`.
example : ∃ output, coherent.afterCall (.tuple []) (.bool true) =
    coherent.afterCall (.tuple []) output :=
  Block.invoke_accepts place bench answers []
    (show (blockOf callBlock).accepts coherent [.tuple []]
      (coherent.afterCall (.tuple []) (.bool true)) from ⟨rfl, by kernel_rfl⟩)

example : (coherent.afterCall (.tuple []) (.bool true)).Coherent
    (Renaming.computed (Renaming.held [none, some 0])) :=
  coherent_coherent.afterInvoke place bench answers []
    (show (blockOf callBlock).accepts coherent [.tuple []]
      (coherent.afterCall (.tuple []) (.bool true)) from ⟨rfl, by kernel_rfl⟩)

/-- **Control of `Block.invoke_accepts`**: with two entries the block accepts a frame whose
hearer holds both, which no frame after a call of one transcript is. -/
theorem invoke_accepts_two :
    (blockOf callBlock).accepts coherent [.tuple [], .tuple []]
        ⟨[.tuple [], .tuple [], .bool true], [.bool true, .tuple [], .tuple [], .bool true]⟩ ∧
      ∀ entry output : V,
        (⟨[.tuple [], .tuple [], .bool true], [.bool true, .tuple [], .tuple [], .bool true]⟩ :
          Frame I.carrier) ≠ coherent.afterCall entry output := by
  refine ⟨⟨rfl, by kernel_rfl⟩, fun entry output same => ?_⟩
  simp only [Frame.afterCall, Frame.mk.injEq, List.cons.injEq, reduceCtorEq, and_false,
    false_and] at same

end

end DemonstrandumTests.Source.Erasure
