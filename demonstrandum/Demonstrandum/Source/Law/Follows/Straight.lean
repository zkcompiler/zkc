module

public import Demonstrandum.Source.Law.Follows.Nodes
import Demonstrandum.Source.Law.Follows.Coin
import Demonstrandum.Source.Law.Follows.Tell

/-!
# One check for all straight nodes

`straight` is a check of one node for a group, which is computed, and `follows_straight` is the one
rule for every node that it accepts: the views of the group and of the reader follow the node's
joint meaning. `follows_straight_all` is the same of a body of such nodes.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-- **A straight node as a group meets it only by hearing**: a step of a role outside the group,
a message of a role outside it, a coin of a role in it, a told check, a shared computation of a
value. Each binds what typing gives it. -/
def straight (has : Nat → Bool) : LayoutNode → Bool
  | .node (.own role _) [⟨.roles [holder], _⟩] _ _ => role == holder && !has role
  | .node (.perform role _ _ _ _) [⟨.roles [holder], _⟩] _ _ => role == holder && !has role
  | .node (.send sender _ _) [⟨.everyone, _⟩] _ _ => !has sender
  | .node (.coin verifier _) [⟨.everyone, _⟩] _ _ => has verifier
  | .node (.tell _ _ _) [] _ _ => true
  | .node (.shared (.compute _ _)) [⟨.everyone, _⟩] _ _ => true
  | _ => false

/-- A coin of a public verifier, whether or not an operation stands for it. -/
theorem follows_coin_always (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (verifier : Nat) (type bound : Ty) (wire : List Ty)
    (blocks : List LayoutBlock) (indices : List Nat)
    (names reader after readerAfter : GroupLevels) (steps readerSteps : List Local)
    (mine : (LayoutNode.node (.coin verifier type) [⟨.everyone, bound⟩] wire blocks).view has
      names = .ok (steps, after))
    (theirs : (LayoutNode.node (.coin verifier type) [⟨.everyone, bound⟩] wire blocks).view
      (fun _ => false) reader = .ok (readerSteps, readerAfter))
    (draws : has verifier = true) (scope : Scope I Kept) (fits : Fits names reader scope) :
    Follows { site with indices := indices } names.levels reader.levels after.levels
        readerAfter.levels steps readerSteps
        (meaning site children (.node (.coin verifier type) [⟨.everyone, bound⟩] wire blocks)
          indices) scope ∧
      ∀ path told,
        (meaning site children (.node (.coin verifier type) [⟨.everyone, bound⟩] wire blocks)
          indices scope).advance path = some (.done told) → Fits after readerAfter told.scope := by
  cases stands : nodeAt (I := I) site.place.environment.families site.place.naturals indices
      Core.coin.key ⟨[], [type]⟩ with
  | some operation =>
    exact follows_coin site children has verifier type bound wire blocks indices names reader
      after readerAfter steps readerSteps mine theirs draws operation stands scope fits
  | none =>
    have means : meaning site children (.node (.coin verifier type) [⟨.everyone, bound⟩] wire
        blocks) indices = fun _ => .reject := by
      simp only [meaning, stands]
    simp only [LayoutNode.view, draws, ↓reduceIte, Bool.false_eq_true, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at mine theirs
    obtain ⟨rfl, rfl⟩ := mine
    obtain ⟨rfl, rfl⟩ := theirs
    rw [means]
    refine ⟨?_, fun path told reached => by cases path <;> simp [Hearing.advance] at reached⟩
    unfold Follows FollowsAt
    simp only [Local.runs, Local.run, LocalPlace.operation, map_eq_bind_pure_comp, bind_assoc,
      hearing_node, stands, Whole.part]
    exact .reject

/-- **Every straight node is followed**, at a site whose place and bench have one environment
and the same naturals and whose keeping settles every reading. -/
theorem follows_straight (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (indices : List Nat)
    (environment : site.place.environment = site.bench.environment)
    (naturals : site.place.naturals = site.bench.naturals)
    (settles : ∀ (kept : Kept) (process : Process I Unit),
      Settled (judgedBy I (site.keeping.answers kept) process))
    (node : LayoutNode) (covered : straight has node = true) (scope : Scope I Kept) :
    NodeFollows site children has indices node scope := by
  intro names reader after readerAfter steps readerSteps mine theirs fits
  unfold straight at covered
  split at covered
  next role action holder bound wire blocks =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at covered
    obtain ⟨rfl, outside⟩ := covered
    exact follows_own site children has role action bound wire blocks indices names reader after
      readerAfter steps readerSteps mine theirs outside scope fits
  next role type key statics arguments holder bound wire blocks =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at covered
    obtain ⟨rfl, outside⟩ := covered
    exact follows_perform site children has role type key statics arguments bound wire blocks
      indices names reader after readerAfter steps readerSteps mine theirs outside scope fits
  next sender type value bound wire blocks =>
    simp only [Bool.not_eq_true'] at covered
    exact follows_send_always site children has sender type bound value wire blocks indices names
      reader after readerAfter steps readerSteps mine theirs covered scope fits
  next verifier type bound wire blocks =>
    exact follows_coin_always site children has verifier type bound wire blocks indices names
      reader after readerAfter steps readerSteps mine theirs covered scope fits
  next check sizes arguments wire blocks =>
    exact follows_tell site children has check sizes arguments wire blocks indices names reader
      after readerAfter steps readerSteps mine theirs scope fits (settles _ _)
  next type value bound wire blocks =>
    exact follows_shared_quiet site children has (.compute type value) bound wire blocks indices
      names reader after readerAfter steps readerSteps mine theirs environment naturals scope fits
      ⟨_, rfl⟩
  next => exact absurd covered (by simp)

/-- **A body of straight nodes is followed**, and the groups stand at every end. -/
theorem follows_straight_all (site : Site I Inner Message Kept)
    (children : Children I Message Kept) (has : Nat → Bool) (indices : List Nat)
    (environment : site.place.environment = site.bench.environment)
    (naturals : site.place.naturals = site.bench.naturals)
    (settles : ∀ (kept : Kept) (process : Process I Unit),
      Settled (judgedBy I (site.keeping.answers kept) process))
    (nodes : List LayoutNode) (covered : nodes.all (straight has) = true)
    (names reader after readerAfter : GroupLevels) (steps readerSteps : List Local)
    (mine : LayoutNode.views has nodes names = .ok (steps, after))
    (theirs : LayoutNode.views (fun _ => false) nodes reader = .ok (readerSteps, readerAfter))
    (scope : Scope I Kept) (fits : Fits names reader scope) :
    Follows { site with indices := indices } names.levels reader.levels after.levels
        readerAfter.levels steps readerSteps (meaningAll site children nodes indices) scope ∧
      ∀ path told, (meaningAll site children nodes indices scope).advance path =
        some (.done told) → Fits after readerAfter told.scope :=
  follows_all site children has nodes indices
    (fun node member names reader after readerAfter steps readerSteps scope =>
      follows_straight site children has indices environment naturals settles node
        (List.all_eq_true.mp covered node member) scope names reader after readerAfter steps
        readerSteps)
    names reader after readerAfter steps readerSteps mine theirs scope fits

end

end Demonstrandum.Source.Law
