module

public import Demonstrandum.Game

/-!
# Routes

A general theorem of the theory has one form. It takes every player of a game to a player
of each of a list of other games, built from it by a named construction with its counts, and
bounds the first player's advantage by a function of the advantages of the built players.
The function is monotone in each of them, so a bound on a target can be put in its place.

A target that has a bound of its own is discharged: its place in the function takes the
bound. A target that has none stays, and is an assumption of the statement in the only form
that an assumption has there: the advantage of a player that an algorithm builds from the
given one. So a commitment whose extraction a hash gives and one whose extraction holds
under an assumption are on one route, with the second target discharged for the first and
left for the second. A loss that is added, the root of a fork and a second experiment are
instances of the function.

A construction is a map of players with its counts: what the built player asks, by class, as
a function of what the given one may ask, and the proof that it keeps to it. Counts compose
by composition, so a chain of routes has the counts of every built player at the end.

The order of a route's targets is the order of the advantages in its bound, as the order of
a goal's reductions is the order of the advantages in its error.

SKELETON: real. Owed: the map of a construction is any function of Lean, and nothing holds
it to what an algorithm computes. So a route as it is typed here proves nothing about a
problem by itself: for any game there is a route whose built player wins the problem by a
choice that no algorithm makes. A route is a tool of a proof. What a statement of a goal may
name as a built player is a construction of a list that the theory states, each given with
its counts and with the work of its own; that list does not exist yet.
-/

namespace Demonstrandum

open Quod.Datum

@[expose] public section

/-- A game is bounded by an error: no player within a budget has an advantage above the
error at the budget. -/
def Game.bounded (game : Game) (error : Budget → ENNReal) : Prop :=
  ∀ budget player, game.within budget player → game.advantage player ≤ error budget

/-- A construction: a map of players with its counts. -/
structure Construction (source target : Game) where
  build : source.Player → target.Player
  counts : Budget → Budget
  within : ∀ budget player, source.within budget player →
    target.within (counts budget) (build player)

/-- One construction and then another. -/
def Construction.andThen {first second third : Game} (before : Construction first second)
    (after : Construction second third) : Construction first third where
  build := after.build ∘ before.build
  counts := after.counts ∘ before.counts
  within := fun budget player held => after.within _ _ (before.within budget player held)

/-- A construction for each of a list of targets. -/
def Constructions (source : Game) : List Game → Type
  | [] => Unit
  | target :: rest => Construction source target × Constructions source rest

namespace Constructions

variable {source : Game}

/-- The advantages of the players built from a player, in the order of the targets. -/
noncomputable def advantages :
    {targets : List Game} → Constructions source targets → source.Player → List ENNReal
  | [], _, _ => []
  | target :: _, (first, rest), player =>
    target.advantage (first.build player) :: advantages rest player

/-- The players built from a player, each with its target, in the order of the targets. -/
def solved : {targets : List Game} → Constructions source targets → source.Player → List Solver
  | [], _, _ => []
  | target :: _, (first, rest), player => ⟨target, first.build player⟩ :: solved rest player

/-- What the built players may ask at a budget of the source's player, in the order of the
targets. -/
def counts : {targets : List Game} → Constructions source targets → Budget → List Budget
  | [], _, _ => []
  | _ :: _, (first, rest), budget => first.counts budget :: counts rest budget

theorem advantages_eq_solved :
    {targets : List Game} → (built : Constructions source targets) → (player : source.Player) →
      built.advantages player =
        (built.solved player).map fun entry => entry.problem.advantage entry.player
  | [], _, _ => rfl
  | _ :: _, (_, rest), player => congrArg (_ :: ·) (advantages_eq_solved rest player)

/-- Each built player is within its construction's counts. -/
theorem solved_within :
    {targets : List Game} → (built : Constructions source targets) → (budget : Budget) →
      (player : source.Player) → source.within budget player →
      List.Forall₂ (fun (entry : Solver) (allowed : Budget) =>
        entry.problem.within allowed entry.player) (built.solved player) (built.counts budget)
  | [], _, _, _, _ => .nil
  | _ :: _, (first, rest), budget, player, held =>
    .cons (first.within budget player held) (solved_within rest budget player held)

theorem advantages_length :
    {targets : List Game} → (built : Constructions source targets) → (player : source.Player) →
      (built.advantages player).length = targets.length
  | [], _, _ => rfl
  | _ :: _, (_, rest), player => congrArg Nat.succ (advantages_length rest player)

/-- Constructions from a game, each after a construction into that game. -/
def after {earlier : Game} (before : Construction earlier source) :
    {targets : List Game} → Constructions source targets → Constructions earlier targets
  | [], _ => ()
  | _ :: _, (first, rest) => (before.andThen first, after before rest)

theorem advantages_after {earlier : Game} (before : Construction earlier source) :
    {targets : List Game} → (built : Constructions source targets) → (player : earlier.Player) →
      (built.after before).advantages player = built.advantages (before.build player)
  | [], _, _ => rfl
  | _ :: _, (_, rest), player => by
    simp [after, advantages, Construction.andThen, advantages_after before rest player]

/-- The constructions of two lists of targets together. -/
def append : {left right : List Game} → Constructions source left →
    Constructions source right → Constructions source (left ++ right)
  | [], _, _, second => second
  | _ :: _, _, (first, rest), second => (first, append rest second)

theorem advantages_append :
    {left right : List Game} → (first : Constructions source left) →
      (second : Constructions source right) → (player : source.Player) →
      (first.append second).advantages player =
        first.advantages player ++ second.advantages player
  | [], _, _, _, _ => rfl
  | _ :: _, _, (_, rest), second, player => by
    simp [append, advantages, advantages_append rest second player]

end Constructions

/-- A route from a game to a list of targets: a construction for each target, and a bound of
the advantage in the source by a monotone function of the advantages of the built players. -/
structure Route (source : Game) (targets : List Game) where
  constructions : Constructions source targets
  error : Budget → List ENNReal → ENNReal
  monotone : ∀ budget below above, List.Forall₂ (· ≤ ·) below above →
    error budget below ≤ error budget above
  bound : ∀ budget player, source.within budget player →
    source.advantage player ≤ error budget (constructions.advantages player)

namespace Route

/-- A bound of a game is a route with no target. -/
def ofBounded {game : Game} {error : Budget → ENNReal} (bounded : game.bounded error) :
    Route game [] where
  constructions := ()
  error := fun budget _ => error budget
  monotone := fun _ _ _ _ => le_rfl
  bound := fun budget player held => bounded budget player held

/-- A route with no target is a bound. -/
theorem bounded {game : Game} (route : Route game []) :
    game.bounded fun budget => route.error budget [] :=
  fun budget player held => route.bound budget player held

/-- A route to one target with a loss that is added. -/
def added {source target : Game} (construction : Construction source target)
    (loss : Budget → ENNReal)
    (bound : ∀ budget player, source.within budget player →
      source.advantage player ≤ target.advantage (construction.build player) + loss budget) :
    Route source [target] where
  constructions := (construction, ())
  error := fun budget advantages => advantages.headD 0 + loss budget
  monotone := fun _ _ _ related => by
    cases related with
    | nil => exact le_rfl
    | cons first _ => exact add_le_add first le_rfl
  bound := bound

/-- A route to one target with no loss. -/
def lossless {source target : Game} (construction : Construction source target)
    (bound : ∀ budget player, source.within budget player →
      source.advantage player ≤ target.advantage (construction.build player)) :
    Route source [target] where
  constructions := (construction, ())
  error := fun _ advantages => advantages.headD 0
  monotone := fun _ _ _ related => by
    cases related with
    | nil => exact le_rfl
    | cons first _ => exact first
  bound := bound

/-- A route for the first target of a route is put in its place: the targets of the second
take the place of the first target, and its bound takes the place of that advantage. -/
def substitute {source first : Game} {rest inner : List Game}
    (route : Route source (first :: rest)) (within : Route first inner) :
    Route source (inner ++ rest) where
  constructions := (within.constructions.after route.constructions.1).append route.constructions.2
  error := fun budget advantages =>
    route.error budget
      (within.error (route.constructions.1.counts budget) (advantages.take inner.length) ::
        advantages.drop inner.length)
  monotone := fun budget below above related => by
    refine route.monotone budget _ _ (List.Forall₂.cons ?_ ?_)
    · exact within.monotone _ _ _ (List.forall₂_take inner.length related)
    · exact List.forall₂_drop inner.length related
  bound := fun budget player held => by
    have outer := route.bound budget player held
    have inside := within.bound _ _ (route.constructions.1.within budget player held)
    have length : ((within.constructions.after route.constructions.1).advantages player).length =
        inner.length := Constructions.advantages_length _ player
    rw [Constructions.advantages_append, List.take_left' length, List.drop_left' length,
      Constructions.advantages_after]
    refine outer.trans (route.monotone budget _ _ (List.Forall₂.cons inside ?_))
    exact List.forall₂_refl _

/-- The first target of a route discharged by a bound of it. -/
def discharge {source first : Game} {rest : List Game} (route : Route source (first :: rest))
    {error : Budget → ENNReal} (bounded : first.bounded error) : Route source rest :=
  route.substitute (ofBounded bounded)

end Route

/-- A route to two targets with a route for the second put in its place. -/
def Route.substituteSecond {source first second : Game} {inner : List Game}
    (route : Route source [first, second]) (within : Route second inner) :
    Route source (first :: inner) where
  constructions := (route.constructions.1, within.constructions.after route.constructions.2.1)
  error := fun budget advantages =>
    route.error budget [advantages.headD 0,
      within.error (route.constructions.2.1.counts budget) advantages.tail]
  monotone := fun budget below above related => by
    cases related with
    | nil => exact le_rfl
    | cons head tail =>
      exact route.monotone budget _ _
        (.cons head (.cons (within.monotone _ _ _ tail) .nil))
  bound := fun budget player held => by
    have outer := route.bound budget player held
    have inside := within.bound _ _ (route.constructions.2.1.within budget player held)
    refine outer.trans (route.monotone budget _ _ ?_)
    simp only [Constructions.advantages, Constructions.advantages_after, List.headD_cons,
      List.tail_cons]
    exact .cons le_rfl (.cons inside .nil)

end

end Demonstrandum
