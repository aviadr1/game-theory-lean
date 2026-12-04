/-
# Gobblet Gobblers: Formal Rules

Official rules of Gobblet Gobblers (3×3 board, 2 players, 3 piece sizes × 2 pieces each):
- Each square (`Square.s0` .. `Square.s8`) holds a stack of up to 3 sizes:
  Small (`s`), Medium (`m`), and Large (`l`), each owned by `Owner.none`, `Owner.p1`
  (current player to move), or `Owner.p2` (opponent).
- Only the largest piece on a square is visible (`Cell.top`).
- On your turn you may either:
  1. `Move.place sz to`: place one of your off-board pieces of size `sz` (if you have
     strictly fewer than 2 pieces of size `sz` already on the board) onto square `to`,
     provided `to` has no piece of size `≥ sz`.
  2. `Move.slide fromSq toSq`: pick up your visible (top) piece on `fromSq` and move it
     to a different square `toSq` that has no piece of size `≥` the lifted piece.
- Perspective normalization: `Board.swap` exchanges `Owner.p1 ↔ Owner.p2` after each ply.
- Win priority (uncover rule): handled cleanly by `GameTheory.WinsIn` — if a move leaves
  the opponent with a visible 3-in-a-row, the opponent wins immediately even if the
  moving player also completed a 3-in-a-row.
-/

import GameTheory.FiniteGroup
import GameTheory.TwoPlayerGame

namespace Games.GobbletGobblers

open GameTheory

/-- Piece ownership from the perspective of the player currently to move. -/
inductive Owner where
  | none | p1 | p2
  deriving DecidableEq, BEq, Repr

namespace Owner

def swap : Owner → Owner
  | .none => .none
  | .p1   => .p2
  | .p2   => .p1

theorem swap_swap (o : Owner) : o.swap.swap = o := by
  cases o <;> rfl

end Owner

/-- The three Gobbler piece sizes, strictly ordered `small < medium < large`. -/
inductive Size where
  | small | medium | large
  deriving DecidableEq, BEq, Repr

namespace Size

def all : List Size := [.small, .medium, .large]

theorem mem_all (sz : Size) : sz ∈ all := by
  cases sz <;> simp [all]

end Size

/-- Contents of a single square on the 3×3 board: at most one piece of each size. -/
structure Cell where
  s : Owner := .none
  m : Owner := .none
  l : Owner := .none
  deriving DecidableEq, BEq, Repr

namespace Cell

def empty : Cell := {}

def swap (c : Cell) : Cell :=
  { s := c.s.swap, m := c.m.swap, l := c.l.swap }

theorem swap_swap (c : Cell) : c.swap.swap = c := by
  cases c; simp [swap, Owner.swap_swap]

/-- Visible owner on top of the square (`none` if the square is empty). -/
def topOwner (c : Cell) : Owner :=
  match c.l with
  | .none =>
    match c.m with
    | .none => c.s
    | o => o
  | o => o

/-- Size of the top piece on the square, if any. -/
def topSize (c : Cell) : Option Size :=
  match c.l with
  | .none =>
    match c.m with
    | .none =>
      match c.s with
      | .none => none
      | _ => some .small
    | _ => some .medium
  | _ => some .large

/-- Can a piece of size `sz` be placed onto this cell (empty or strictly smaller top)? -/
def canAccept (c : Cell) (sz : Size) : Bool :=
  match sz with
  | .small  => c.s == .none && c.m == .none && c.l == .none
  | .medium => c.m == .none && c.l == .none
  | .large  => c.l == .none

/-- Place a piece of size `sz` belonging to `p1` onto this cell. -/
def putP1 (c : Cell) (sz : Size) : Cell :=
  match sz with
  | .small  => { c with s := .p1 }
  | .medium => { c with m := .p1 }
  | .large  => { c with l := .p1 }

/-- Remove a piece of size `sz` from this cell. -/
def remove (c : Cell) (sz : Size) : Cell :=
  match sz with
  | .small  => { c with s := .none }
  | .medium => { c with m := .none }
  | .large  => { c with l := .none }

/-- Get the owner of the piece of size `sz` on this cell. -/
def getSize (c : Cell) (sz : Size) : Owner :=
  match sz with
  | .small  => c.s
  | .medium => c.m
  | .large  => c.l

theorem topOwner_swap (c : Cell) : c.swap.topOwner = c.topOwner.swap := by
  rcases c with ⟨s, m, l⟩
  cases l <;> cases m <;> cases s <;> rfl

end Cell

/-- The 3×3 Gobblet Gobblers board stored as 9 explicit cells for fast kernel reduction. -/
structure Board where
  c0 : Cell := {}
  c1 : Cell := {}
  c2 : Cell := {}
  c3 : Cell := {}
  c4 : Cell := {}
  c5 : Cell := {}
  c6 : Cell := {}
  c7 : Cell := {}
  c8 : Cell := {}
  deriving DecidableEq, BEq, Repr

/-- The empty starting board. -/
def initialBoard : Board := {}

namespace Board

def get (b : Board) : Square → Cell
  | .s0 => b.c0 | .s1 => b.c1 | .s2 => b.c2
  | .s3 => b.c3 | .s4 => b.c4 | .s5 => b.c5
  | .s6 => b.c6 | .s7 => b.c7 | .s8 => b.c8

def set (b : Board) (sq : Square) (c : Cell) : Board :=
  match sq with
  | .s0 => { b with c0 := c } | .s1 => { b with c1 := c } | .s2 => { b with c2 := c }
  | .s3 => { b with c3 := c } | .s4 => { b with c4 := c } | .s5 => { b with c5 := c }
  | .s6 => { b with c6 := c } | .s7 => { b with c7 := c } | .s8 => { b with c8 := c }

def swap (b : Board) : Board :=
  { c0 := b.c0.swap, c1 := b.c1.swap, c2 := b.c2.swap
    c3 := b.c3.swap, c4 := b.c4.swap, c5 := b.c5.swap
    c6 := b.c6.swap, c7 := b.c7.swap, c8 := b.c8.swap }

theorem swap_swap (b : Board) : b.swap.swap = b := by
  cases b; simp [swap, Cell.swap_swap]

theorem get_set_same (b : Board) (sq : Square) (c : Cell) :
    (b.set sq c).get sq = c := by
  cases sq <;> rfl

theorem ext {b1 b2 : Board} (h : ∀ sq, b1.get sq = b2.get sq) : b1 = b2 := by
  cases b1; cases b2
  have h0 := h .s0; have h1 := h .s1; have h2 := h .s2
  have h3 := h .s3; have h4 := h .s4; have h5 := h .s5
  have h6 := h .s6; have h7 := h .s7; have h8 := h .s8
  simp [get] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]

/-- Indicator (1 or 0) for whether cell `c` holds a `p1` piece of size `sz`. -/
def cellCountP1 (c : Cell) (sz : Size) : Nat :=
  if c.getSize sz == .p1 then 1 else 0

/-- Count how many pieces of size `sz` belonging to `p1` are currently on the board. -/
def countP1 (b : Board) (sz : Size) : Nat :=
  cellCountP1 b.c0 sz + cellCountP1 b.c1 sz + cellCountP1 b.c2 sz +
  cellCountP1 b.c3 sz + cellCountP1 b.c4 sz + cellCountP1 b.c5 sz +
  cellCountP1 b.c6 sz + cellCountP1 b.c7 sz + cellCountP1 b.c8 sz

/-- Helper: check if three cells all have visible top owner `o`. -/
def lineOwned (a b c : Cell) (o : Owner) : Bool :=
  a.topOwner == o && b.topOwner == o && c.topOwner == o

/-- True iff `o` has at least one visible 3-in-a-row on board `b`. -/
def hasWin (b : Board) (o : Owner) : Bool :=
  -- 3 rows
  lineOwned b.c0 b.c1 b.c2 o ||
  lineOwned b.c3 b.c4 b.c5 o ||
  lineOwned b.c6 b.c7 b.c8 o ||
  -- 3 columns
  lineOwned b.c0 b.c3 b.c6 o ||
  lineOwned b.c1 b.c4 b.c7 o ||
  lineOwned b.c2 b.c5 b.c8 o ||
  -- 2 diagonals
  lineOwned b.c0 b.c4 b.c8 o ||
  lineOwned b.c2 b.c4 b.c6 o

def hasWinP1 (b : Board) : Bool := b.hasWin .p1
def hasWinP2 (b : Board) : Bool := b.hasWin .p2

theorem hasWin_swap (b : Board) (o : Owner) :
    b.swap.hasWin o.swap = b.hasWin o := by
  have hline : ∀ x y z : Cell, lineOwned x.swap y.swap z.swap o.swap = lineOwned x y z o := by
    intro x y z
    simp only [lineOwned, Cell.topOwner_swap]
    cases x.topOwner <;> cases y.topOwner <;> cases z.topOwner <;> cases o <;> rfl
  simp only [hasWin, swap, hline]

end Board

/-- A legal move in Gobblet Gobblers: either place a reserve piece or slide a visible board piece. -/
inductive Move where
  | place (sz : Size) (toSq : Square)
  | slide (fromSq toSq : Square)
  deriving DecidableEq, BEq, Repr

/-- Check whether `m` is a legal move for the current player (`p1`) on board `b`. -/
def isLegal (b : Board) : Move → Bool
  | .place sz toSq =>
      (b.countP1 sz < 2) && (b.get toSq).canAccept sz
  | .slide fromSq toSq =>
      (fromSq != toSq) &&
      let src := b.get fromSq
      (src.topOwner == .p1) &&
      match src.topSize with
      | some sz => (b.get toSq).canAccept sz
      | none => false

/-- Apply move `m` for the current player (`p1`) on board `b`. -/
def applyMove (b : Board) : Move → Board
  | .place sz toSq =>
      b.set toSq ((b.get toSq).putP1 sz)
  | .slide fromSq toSq =>
      let src := b.get fromSq
      match src.topSize with
      | some sz =>
        let b1 := b.set fromSq (src.remove sz)
        b1.set toSq ((b1.get toSq).putP1 sz)
      | none => b

/-- Exhaustive list of all syntactically possible moves (3×9 drops + 9×9 slides = 108). -/
def allMoves : List Move :=
  (Size.all.flatMap fun sz => Square.all.map fun sq => Move.place sz sq) ++
  (Square.all.flatMap fun f => Square.all.map fun t => Move.slide f t)

theorem mem_allMoves (m : Move) : m ∈ allMoves := by
  cases m with
  | place sz toSq =>
    simp only [allMoves, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl ⟨sz, Size.mem_all sz, toSq, Square.mem_all toSq, rfl⟩
  | slide f t =>
    simp only [allMoves, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨f, Square.mem_all f, t, Square.mem_all t, rfl⟩

/-- Complete list of all legal moves from board `b`. -/
def allLegalMoves (b : Board) : List Move :=
  allMoves.filter (isLegal b)

theorem allLegalMoves_complete (b : Board) (m : Move) (h : isLegal b m = true) :
    m ∈ allLegalMoves b := by
  simp only [allLegalMoves, List.mem_filter]
  exact ⟨mem_allMoves m, h⟩

/-- Gobblet Gobblers instantiated as a `GameTheory.SymmetricGame`. -/
def gobbletGame : SymmetricGame where
  State := Board
  Move := Move
  decEqState := inferInstance
  isLegal := isLegal
  applyMove := applyMove
  swap := Board.swap
  hasCurrentWin := Board.hasWinP1
  hasOppWin := Board.hasWinP2
  allLegalMoves := allLegalMoves
  allLegalMoves_complete := allLegalMoves_complete

end Games.GobbletGobblers
