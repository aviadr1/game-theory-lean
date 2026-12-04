/-
# General finite two-player games and what a player can *force*

`SymmetricGame` (in `TwoPlayerGame.lean`) is tuned for games where the rules are
identical for both sides and turns strictly alternate. Many games in the problem
catalog do not fit that mould (Kalah grants extra turns, Othello has passes,
scores are not just win/lose). This module gives the most general vocabulary that
problem *statements* are written in:

* `Game` — positions, whose turn it is, successor positions, and a terminal
  result (score for `Player.first`; positive = first player wins).
* `Forces G p goal s` — player `p` has a strategy from `s` that is guaranteed to
  reach a terminal position whose result satisfies `goal`, in finitely many moves,
  whatever the opponent does.
* `FirstPlayerWins`, `SecondPlayerWins`, `IsDraw`, `ValueIs` — the standard
  "solved game" statements, defined once so every problem means the same thing.

Conventions a rules file must respect:
* A position is terminal iff `result s = some r`.
* Non-terminal positions should have at least one successor. (An opponent node
  with no successors can never be "forced" through: `Forces.opponent` requires
  `moves s ≠ []`, so a malformed rules file cannot produce vacuous wins.)
* Loopy games (repetition draws, 50-move rules) must encode the loop-breaking
  rule in the position (for example a ply counter) so that play is finite.
-/

namespace GameTheory

/-- The two players. `first` moves first from `Game.start`. -/
inductive Player where
  | first
  | second
  deriving DecidableEq, Repr

/-- The other player. -/
def Player.other : Player → Player
  | .first => .second
  | .second => .first

@[simp] theorem Player.other_other (p : Player) : p.other.other = p := by
  cases p <;> rfl


/-- A finite two-player, perfect-information, zero-sum game (chance-free). -/
structure Game where
  Pos : Type
  start : Pos
  /-- Whose turn it is at a (non-terminal) position. -/
  turn : Pos → Player
  /-- All positions reachable in one legal move. -/
  moves : Pos → List Pos
  /-- `some r` at terminal positions: the final score for `Player.first`
  (`r > 0` first player wins, `r < 0` second player wins, `r = 0` draw). -/
  result : Pos → Option Int

namespace Game

variable (G : Game)

/-- `G.Forces p goal s`: from `s`, player `p` can guarantee that the game ends
(after finitely many moves) with a first-player result `r` satisfying `goal r`. -/
inductive Forces (p : Player) (goal : Int → Prop) : G.Pos → Prop where
  /-- The game is over and the result is good for `p`. -/
  | terminal {s : G.Pos} {r : Int} :
      G.result s = some r → goal r → Forces p goal s
  /-- `p` is to move and has a move after which they can still force `goal`. -/
  | choose {s t : G.Pos} :
      G.result s = none → G.turn s = p → t ∈ G.moves s →
      Forces p goal t → Forces p goal s
  /-- The opponent is to move; every reply still lets `p` force `goal`. -/
  | opponent {s : G.Pos} :
      G.result s = none → G.turn s ≠ p → G.moves s ≠ [] →
      (∀ t ∈ G.moves s, Forces p goal t) → Forces p goal s

/-- The winning condition for player `p` on a first-player result. -/
def _root_.GameTheory.Player.winGoal : Player → Int → Prop
  | .first, r => r > 0
  | .second, r => r < 0

/-- Player `p` can force a win from `s`. -/
def Wins (p : Player) (s : G.Pos) : Prop := G.Forces p p.winGoal s

/-- The first player can force a win from the start. -/
def FirstPlayerWins : Prop := G.Wins .first G.start

/-- The second player can force a win from the start. -/
def SecondPlayerWins : Prop := G.Wins .second G.start

/-- Under perfect play the game is a draw: each side can force at least a draw. -/
def IsDraw : Prop :=
  G.Forces .first (fun r => r ≥ 0) G.start ∧ G.Forces .second (fun r => r ≤ 0) G.start

/-- The minimax value of position `s` is exactly `v` (from the first player's view). -/
def ValueAt (s : G.Pos) (v : Int) : Prop :=
  G.Forces .first (fun r => r ≥ v) s ∧ G.Forces .second (fun r => r ≤ v) s

/-- The minimax value of the game is exactly `v`. -/
def ValueIs (v : Int) : Prop := G.ValueAt G.start v

/-- Forcing is monotone in the goal. -/
theorem Forces.mono {G : Game} {p : Player} {goal goal' : Int → Prop}
    (hg : ∀ r, goal r → goal' r) {s : G.Pos} (h : G.Forces p goal s) :
    G.Forces p goal' s := by
  induction h with
  | terminal hr hgoal => exact .terminal hr (hg _ hgoal)
  | choose hr ht hmem _ ih => exact .choose hr ht hmem ih
  | opponent hr ht hne _ ih => exact .opponent hr ht hne ih

/-- Two opposing players cannot both force their goals unless some result
satisfies both goals. (Determinism of outcome under forcing strategies.) -/
theorem Forces.disjoint {G : Game} {p : Player} {g₁ g₂ : Int → Prop} {s : G.Pos}
    (h₁ : G.Forces p g₁ s) (h₂ : G.Forces p.other g₂ s) : ∃ r, g₁ r ∧ g₂ r := by
  induction h₁ with
  | terminal hr hg =>
    cases h₂ with
    | terminal hr' hg' => rw [hr] at hr'; cases hr'; exact ⟨_, hg, hg'⟩
    | choose hr' => rw [hr] at hr'; cases hr'
    | opponent hr' => rw [hr] at hr'; cases hr'
  | choose hr ht hmem _ ih =>
    cases h₂ with
    | terminal hr' => rw [hr] at hr'; cases hr'
    | choose _ ht' => rw [ht] at ht'; cases p <;> cases ht'
    | opponent _ _ _ hall => exact ih (hall _ hmem)
  | @opponent s hr ht _ _ ih =>
    cases h₂ with
    | terminal hr' => rw [hr] at hr'; cases hr'
    | choose _ _ hmem' h' => exact ih _ hmem' h'
    | opponent _ ht' => exact absurd (by cases p <;> cases h : G.turn s <;> simp_all [Player.other]) ht'

/-- The two players cannot both have a winning strategy. -/
theorem Wins.not_both {G : Game} {s : G.Pos} (h₁ : G.Wins .first s) (h₂ : G.Wins .second s) :
    False := by
  obtain ⟨r, h1, h2⟩ := Forces.disjoint (p := .first) h₁ h₂
  simp only [Player.winGoal] at h1 h2
  omega

/-- Normal-play convention for impartial-style games: the player who cannot
move loses. Builds a `Game` from a successor function. -/
def normalPlay {P : Type} (start : P) (turn : P → Player) (moves : P → List P) : Game where
  Pos := P
  start := start
  turn := turn
  moves := moves
  result s := if moves s = [] then
      some (match turn s with | .first => -1 | .second => 1)
    else none

end Game

end GameTheory
