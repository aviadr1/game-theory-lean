import research.CorrelatedChainGames.Permanent
import research.CorrelatedChainGames.SixteenChain

/-! # A sixteen-state correlated Markov chain game with no uniform value

The main theorem is `no_uniform_value`.  The finite games are those of `Definitions.lean`.  This file adds
strategies of the infinite game and the uniform value.  The definition of the uniform value is the standard
one, as in Definition 2.2 of Gensbittel, Oliu-Barton and Venel, arXiv:1301.1935.  It is not a quotation from
arXiv:1210.7221, which uses the term without a formal definition. -/

open Finset
namespace CorrelatedChainGames
namespace Sixteen

open Permanent (avg_abs sum_snoc)

/-! ## Infinite horizon, for an arbitrary finite game -/
section general
variable {k l m n : ℕ}

/-- A behavioural strategy of Player 1 for all stages `0, 1, 2, ...`: a law on the own actions, given
the own states up to now and all earlier pairs of actions. -/
abbrev InfStrategy1 (k m n : ℕ) :=
  (t : ℕ) → (Fin (t + 1) → Fin (k + 1)) → (Fin t → Fin (m + 1) × Fin (n + 1)) → Fin (m + 1) → ℝ

/-- The same for Player 2. -/
abbrev InfStrategy2 (l m n : ℕ) :=
  (t : ℕ) → (Fin (t + 1) → Fin (l + 1)) → (Fin t → Fin (m + 1) × Fin (n + 1)) → Fin (n + 1) → ℝ

def IsInf1 (σ : InfStrategy1 k m n) : Prop := ∀ t hk ha, IsProb (σ t hk ha)
def IsInf2 (τ : InfStrategy2 l m n) : Prop := ∀ t hl ha, IsProb (τ t hl ha)

/-- Expected average payoff to Player 1 over the first `T + 1` stages. -/
noncomputable def payoff (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ)
    (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ)
    (σ : InfStrategy1 k m n) (τ : InfStrategy2 l m n) (T : ℕ) : ℝ :=
  expectedPayoff (T := T) g π P (fun t => σ t.val) (fun t => τ t.val)

/-- Player 1 guarantees `v`: for every `ε > 0` one strategy yields at least `v - ε` on average in
all long enough games, whatever Player 2 does. -/
def Guarantees1 (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ)
    (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ) (v : ℝ) : Prop :=
  ∀ ε > 0, ∃ σ : InfStrategy1 k m n, IsInf1 σ ∧ ∃ N : ℕ, ∀ T ≥ N,
    ∀ τ : InfStrategy2 l m n, IsInf2 τ → v - ε ≤ payoff g π P σ τ T

/-- Player 2 guarantees `v`: for every `ε > 0` one strategy keeps the average payoff to Player 1
at most `v + ε` in all long enough games, whatever Player 1 does. -/
def Guarantees2 (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ)
    (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ) (v : ℝ) : Prop :=
  ∀ ε > 0, ∃ τ : InfStrategy2 l m n, IsInf2 τ ∧ ∃ N : ℕ, ∀ T ≥ N,
    ∀ σ : InfStrategy1 k m n, IsInf1 σ → payoff g π P σ τ T ≤ v + ε

/-- `v` is the uniform value: both players guarantee it. -/
def IsUniformValue (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ)
    (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ) (v : ℝ) : Prop :=
  Guarantees1 g π P v ∧ Guarantees2 g π P v

end general

/-! ## Certificates for the one-stage game -/

/-- Law of a bit equal to `1` with probability `p`. -/
def bit (p : ℝ) (b : Fin 2) : ℝ := if b = 1 then p else 1 - p

/-- One-stage payoff at signal `α` when row `i` is played, the main bit of the column player has law `bit q` and
column `1` has probability `y`, for main bit `b` of the row player. -/
def vb (G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (q : ℝ) (y : Fin 2 × Fin 2 → ℝ) (α : Fin 2 × Fin 2) (b i : Fin 2) : ℝ :=
  ∑ d, bit q d * ∑ j, bit (y α) j * G (b + α.1) (d + α.2) i j

/-- At every belief `p` the column player has a splitting `q = m/4` and a plan `y` that keep the average payoff at most `c`. -/
def Cert (G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (c : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∃ (m : Fin 5) (y : Fin 2 × Fin 2 → ℝ) (x : Fin 2 × Fin 2 → ℝ),
    (∀ α, 0 ≤ y α ∧ y α ≤ 1) ∧
    (∀ α i, (1 - p) * vb G (m.val / 4) y α 0 i + p * vb G (m.val / 4) y α 1 i ≤ x α) ∧
    ∑ α, x α ≤ 4 * c

/-- The payoffs of the game with the players exchanged. -/
def G' (a b : Fin 2) (i j : Fin 2) : ℝ := - G b a j i

def mk (a b c d : ℝ) (α : Fin 2 × Fin 2) : ℝ :=
  if α.1 = 0 then (if α.2 = 0 then a else b) else (if α.2 = 0 then c else d)

lemma cert_of (H : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (c p : ℝ) (m : Fin 5) (y00 y01 y10 y11 x00 x01 x10 x11 : ℝ)
    (hy : (0 ≤ y00 ∧ y00 ≤ 1) ∧ (0 ≤ y01 ∧ y01 ≤ 1) ∧ (0 ≤ y10 ∧ y10 ≤ 1) ∧ (0 ≤ y11 ∧ y11 ≤ 1))
    (h : ∀ α i, (1 - p) * vb H (m.val / 4) (mk y00 y01 y10 y11) α 0 i +
      p * vb H (m.val / 4) (mk y00 y01 y10 y11) α 1 i ≤ mk x00 x01 x10 x11 α)
    (hx : x00 + x01 + (x10 + x11) ≤ 4 * c) :
    ∃ (m : Fin 5) (y : Fin 2 × Fin 2 → ℝ) (x : Fin 2 × Fin 2 → ℝ),
    (∀ α, 0 ≤ y α ∧ y α ≤ 1) ∧
    (∀ α i, (1 - p) * vb H (m.val / 4) y α 0 i + p * vb H (m.val / 4) y α 1 i ≤ x α) ∧
    ∑ α, x α ≤ 4 * c := by
  refine ⟨m, mk y00 y01 y10 y11, mk x00 x01 x10 x11, ?_, h, ?_⟩
  · intro α; unfold mk; obtain ⟨h1, h2, h3, h4⟩ := hy
    split_ifs <;> assumption
  · rw [Fintype.sum_prod_type]
    simpa [Fin.sum_univ_two, mk] using hx

lemma certG : Cert G (71 / 400) := by
  intro p h0 h1
  rcases le_total p (7/40) with h | h
  · refine cert_of _ _ p 2 (1) (1) (0) (0) (1 * p + 0) (1 * p + 0) (1 * p + 0) (1 * p + 0) (by norm_num) ?_ (by linarith)
    rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [vb, bit, mk, G, Fin.sum_univ_two] <;> linarith
  rcases le_total p (2/5) with h | h
  · refine cert_of _ _ p 0 (0) (1) (17/40) (1) (-10/9 * p + 38/45) (2 * p + -1) (23/20 * p + -3/20) (-2 * p + 1) (by norm_num) ?_ (by linarith)
    rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [vb, bit, mk, G, Fin.sum_univ_two] <;> linarith
  rcases le_total p (1/2) with h | h
  · refine cert_of _ _ p 0 (1/5) (1) (1/5) (1) (-8/5 * p + 1) (2 * p + -1) (-4/5 * p + 3/5) (-2 * p + 1) (by norm_num) ?_ (by linarith)
    rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [vb, bit, mk, G, Fin.sum_univ_two] <;> linarith
  rcases le_total p (3/5) with h | h
  · refine cert_of _ _ p 0 (1/5) (1) (1/5) (1) (4/5 * p + -1/5) (2 * p + -1) (8/5 * p + -3/5) (-2 * p + 1) (by norm_num) ?_ (by linarith)
    rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [vb, bit, mk, G, Fin.sum_univ_two] <;> linarith
  rcases le_total p (33/40) with h | h
  · refine cert_of _ _ p 0 (17/40) (1) (0) (1) (-23/20 * p + 1) (2 * p + -1) (10/9 * p + -4/15) (-2 * p + 1) (by norm_num) ?_ (by linarith)
    rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [vb, bit, mk, G, Fin.sum_univ_two] <;> linarith
  refine cert_of _ _ p 2 (0) (0) (1) (1) (-1 * p + 1) (-1 * p + 1) (-1 * p + 1) (-1 * p + 1) (by norm_num) ?_ (by linarith)
  rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp [vb, bit, mk, G, Fin.sum_univ_two] <;> linarith

lemma certG' : Cert G' (-(1 / 5)) := by
  intro p h0 h1
  rcases le_total p (1/10) with h | h
  · refine cert_of _ _ p 0 (1) (1/2) (1) (1) (2 * p + -1) (0 * p + 0) (-2 * p + 1) (2 * p + -1) (by norm_num) ?_ (by linarith)
    rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [vb, bit, mk, G, G', Fin.sum_univ_two] <;> linarith
  rcases le_total p (9/20) with h | h
  · refine cert_of _ _ p 1 (1) (11/20) (1) (1) (9/14 * p + -43/70) (9/35 * p + -103/1120) (-3/2 * p + 1/2) (9/14 * p + -43/70) (by norm_num) ?_ (by linarith)
    rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [vb, bit, mk, G, G', Fin.sum_univ_two] <;> linarith
  rcases le_total p (1/2) with h | h
  · refine cert_of _ _ p 1 (1) (1) (1) (1) (3/2 * p + -1) (-3/2 * p + 1/2) (-3/2 * p + 1/2) (3/2 * p + -1) (by norm_num) ?_ (by linarith)
    rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [vb, bit, mk, G, G', Fin.sum_univ_two] <;> linarith
  rcases le_total p (11/20) with h | h
  · refine cert_of _ _ p 1 (1) (1) (1) (1) (3/2 * p + -1) (-3/2 * p + 1/2) (-3/2 * p + 1/2) (3/2 * p + -1) (by norm_num) ?_ (by linarith)
    rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [vb, bit, mk, G, G', Fin.sum_univ_two] <;> linarith
  rcases le_total p (9/10) with h | h
  · refine cert_of _ _ p 1 (1) (1) (1) (11/20) (3/2 * p + -1) (-9/14 * p + 1/35) (-9/14 * p + 1/35) (-9/35 * p + 37/224) (by norm_num) ?_ (by linarith)
    rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [vb, bit, mk, G, G', Fin.sum_univ_two] <;> linarith
  refine cert_of _ _ p 0 (1) (1) (1) (1/2) (2 * p + -1) (-2 * p + 1) (-2 * p + 1) (0 * p + 0) (by norm_num) ?_ (by linarith)
  rintro ⟨a, b⟩ i; fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp [vb, bit, mk, G, G', Fin.sum_univ_two] <;> linarith

/-! ## The reduced game: histories, beliefs and the martingale argument -/

/-- What both players know before the actions of stage `t`: the past pairs of actions and the past flips of the two main bits. -/
def Hist : ℕ → Type
  | 0 => Unit
  | t + 1 => Hist t × (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

instance instFintypeHist : (t : ℕ) → Fintype (Hist t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 => @instFintypeProd _ _ (instFintypeHist t) _

/-- Add one stage: row, column, flips. -/
def ext {t : ℕ} (h : Hist t) (i j : Fin 2) (s : Fin 2 × Fin 2) : Hist (t + 1) := (h, (i, j), s)

/-- Forget the last stage. -/
def prev {t : ℕ} (h : Hist (t + 1)) : Hist t := h.1

/-- The sum of the flips so far. -/
def cur : (t : ℕ) → Hist t → Fin 2 × Fin 2
  | 0, _ => (0, 0)
  | t + 1, h => cur t h.1 + h.2.2

/-- A strategy that sees only the public history. -/
abbrev Plan := (t : ℕ) → Hist t → Fin 2 → ℝ

def IsPlan (y : Plan) : Prop := ∀ t h, IsProb (y t h)

/-- Probability that the row player's plan plays the rows recorded in `h`. -/
def w1 (f : Plan) : (t : ℕ) → Hist t → ℝ
  | 0, _ => 1
  | t + 1, h => w1 f t h.1 * f t h.1 h.2.1.1

/-- Probability that the column player's plan plays the columns recorded in `h`. -/
def w2 (f : Plan) : (t : ℕ) → Hist t → ℝ
  | 0, _ => 1
  | t + 1, h => w2 f t h.1 * f t h.1 h.2.1.2

/-- Sum over histories, weighted by the flips and the column player's plan. -/
noncomputable def E (y : Plan) (t : ℕ) (F : Hist t → ℝ) : ℝ := ∑ h, (1 / 4) ^ t * w2 y t h * F h

lemma sum_hist {t : ℕ} (f : Hist (t + 1) → ℝ) : ∑ h, f h = ∑ h : Hist t, ∑ i, ∑ j, ∑ s, f (ext h i j s) := by
  refine (Fintype.sum_prod_type (f := fun x : Hist t × (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => f x)).trans ?_
  refine sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

lemma prev_ext {t : ℕ} (h : Hist t) (i j s) : prev (ext h i j s) = h := rfl
lemma cur_ext {t : ℕ} (h : Hist t) (i j s) : cur (t + 1) (ext h i j s) = cur t h + s := rfl
lemma w1_ext (f : Plan) {t : ℕ} (h : Hist t) (i j s) : w1 f (t + 1) (ext h i j s) = w1 f t h * f t h i := rfl
lemma w2_ext (f : Plan) {t : ℕ} (h : Hist t) (i j s) : w2 f (t + 1) (ext h i j s) = w2 f t h * f t h j := rfl

lemma E_step (y : Plan) (t : ℕ) (F : Hist (t + 1) → ℝ) :
    E y (t + 1) F = E y t fun h => ∑ i, ∑ j, y t h j * ∑ s, 1 / 4 * F (ext h i j s) := by
  unfold E
  rw [sum_hist]
  refine sum_congr rfl fun h _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun s _ => ?_
  rw [w2_ext]
  ring

lemma w2_nonneg {y : Plan} (hy : IsPlan y) : ∀ t h, 0 ≤ w2 y t h
  | 0, _ => zero_le_one
  | t + 1, h => mul_nonneg (w2_nonneg hy t h.1) ((hy t h.1).1 _)

lemma E_mono {y : Plan} (hy : IsPlan y) {t : ℕ} {F F' : Hist t → ℝ} (h : ∀ x, F x ≤ F' x) :
    E y t F ≤ E y t F' :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (mul_nonneg (by positivity) (w2_nonneg hy t x))

lemma E_add (y : Plan) {t : ℕ} (F F' : Hist t → ℝ) : E y t (fun h => F h + F' h) = E y t F + E y t F' := by
  unfold E; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

lemma E_mul (y : Plan) {t : ℕ} (a : ℝ) (F : Hist t → ℝ) : E y t (fun h => a * F h) = a * E y t F := by
  unfold E; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

/-- `A b t h` is the average probability that a row player with main bit `b` plays the rows of `h`;
`D b t h i` is the same with row `i` added at stage `t`. -/
structure Row (A : Fin 2 → (t : ℕ) → Hist t → ℝ) (D : Fin 2 → (t : ℕ) → Hist t → Fin 2 → ℝ) : Prop where
  zero : ∀ b h, A b 0 h = 1
  sum : ∀ b t h, ∑ i, D b t h i = A b t h
  succ : ∀ b t h i j s, A b (t + 1) (ext h i j s) = D b t h i
  nonneg : ∀ b t h i, 0 ≤ D b t h i

section row
variable {A : Fin 2 → (t : ℕ) → Hist t → ℝ} {D : Fin 2 → (t : ℕ) → Hist t → Fin 2 → ℝ}

lemma Row.A_nonneg (R : Row A D) (b t h) : 0 ≤ A b t h := by
  rw [← R.sum]; exact sum_nonneg fun i _ => R.nonneg b t h i

/-- The belief on the main bit of the row player. -/
noncomputable def bel (A : Fin 2 → (t : ℕ) → Hist t → ℝ) (t : ℕ) (h : Hist t) : ℝ :=
  A 1 t h / (A 0 t h + A 1 t h)

lemma Row.bel_mem (R : Row A D) (t h) : 0 ≤ bel A t h ∧ bel A t h ≤ 1 := by
  have h0 := R.A_nonneg 0 t h
  have h1 := R.A_nonneg 1 t h
  exact ⟨div_nonneg h1 (add_nonneg h0 h1), div_le_one_of_le₀ (by linarith) (add_nonneg h0 h1)⟩

lemma Row.mul_bel (R : Row A D) (t h) : (A 0 t h + A 1 t h) * bel A t h = A 1 t h := by
  have h0 := R.A_nonneg 0 t h
  have h1 := R.A_nonneg 1 t h
  unfold bel
  by_cases hz : A 0 t h + A 1 t h = 0
  · rw [hz, zero_mul]; linarith
  · field_simp

/-- The belief, frozen at stage `N`. -/
noncomputable def fr (A : Fin 2 → (t : ℕ) → Hist t → ℝ) (N : ℕ) : (t : ℕ) → Hist t → ℝ
  | 0, h => bel A 0 h
  | t + 1, h => if t + 1 ≤ N then bel A (t + 1) h else fr A N t h.1

lemma fr_eq (N : ℕ) : ∀ t h, t ≤ N → fr A N t h = bel A t h
  | 0, _, _ => rfl
  | t + 1, h, ht => by unfold fr; rw [if_pos ht]

lemma fr_succ (N t : ℕ) (h : Hist (t + 1)) (ht : N ≤ t) : fr A N (t + 1) h = fr A N t (prev h) := by
  unfold prev
  rw [fr, if_neg (by omega)]

lemma Row.fr_mem (R : Row A D) (N : ℕ) : ∀ t h, 0 ≤ fr A N t h ∧ fr A N t h ≤ 1
  | 0, h => R.bel_mem 0 h
  | t + 1, h => by
      unfold fr; split_ifs
      · exact R.bel_mem _ h
      · exact Row.fr_mem R N t h.1

/-- Summing out the last stage. -/
lemma Row.pull (R : Row A D) {y : Plan} (hy : IsPlan y) (b : Fin 2) (t : ℕ) (f : Hist t → ℝ) :
    E y (t + 1) (fun h => A b (t + 1) h * f (prev h)) = E y t fun h => A b t h * f h := by
  rw [E_step]
  congr 1; funext h
  simp only [R.succ, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, prev_ext]
  rw [← R.sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, (hy t h).2]
  norm_num
  ring

/-- Total mass. -/
lemma Row.mass (R : Row A D) {y : Plan} (hy : IsPlan y) (b : Fin 2) : ∀ t, E y t (fun h => A b t h) = 1
  | 0 => by
      have : ∀ f : Hist 0 → ℝ, ∑ h, f h = f () := fun f => by
        exact Fintype.sum_unique (ι := Unit) f
      simp [E, this, w2, R.zero]
  | t + 1 => by
      have := R.pull hy b t fun _ => 1
      simp only [mul_one] at this
      rw [this]; exact Row.mass R hy b t

/-- Second moment of the belief. -/
noncomputable def Z (A : Fin 2 → (t : ℕ) → Hist t → ℝ) (y : Plan) (t : ℕ) : ℝ :=
  E y t fun h => (A 0 t h + A 1 t h) / 2 * bel A t h ^ 2

lemma Row.Z_le (R : Row A D) {y : Plan} (hy : IsPlan y) (t : ℕ) : Z A y t ≤ 1 := by
  have : Z A y t ≤ E y t fun h => 1 / 2 * A 0 t h + 1 / 2 * A 1 t h := by
    refine E_mono hy fun h => ?_
    have h0 := R.A_nonneg 0 t h
    have h1 := R.A_nonneg 1 t h
    obtain ⟨h2, h3⟩ := R.bel_mem t h
    have : bel A t h ^ 2 ≤ 1 := by nlinarith
    nlinarith
  rw [E_add, E_mul, E_mul, R.mass hy, R.mass hy] at this
  linarith

/-- After `N` the mean square move of the belief is the growth of its second moment. -/
lemma Row.var (R : Row A D) {y : Plan} (hy : IsPlan y) (N : ℕ) : ∀ t, N ≤ t →
    E y t (fun h => (A 0 t h + A 1 t h) / 2 * (bel A t h - fr A N t h) ^ 2) = Z A y t - Z A y N := by
  have key : ∀ t, E y t (fun h => (A 0 t h + A 1 t h) / 2 * (bel A t h - fr A N t h) ^ 2) =
      Z A y t + (-1) * E y t (fun h => A 1 t h * fr A N t h) + 1 / 2 * E y t (fun h => A 0 t h * fr A N t h ^ 2) +
        1 / 2 * E y t (fun h => A 1 t h * fr A N t h ^ 2) := by
    intro t
    rw [Z, ← E_mul, ← E_mul, ← E_mul, ← E_add, ← E_add, ← E_add]
    congr 1; funext h
    have := R.mul_bel t h
    linear_combination (-fr A N t h) * this
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
      rw [sub_self]
      unfold E
      refine sum_eq_zero fun h _ => ?_
      show _ * ((A 0 N h + A 1 N h) / 2 * (bel A N h - fr A N N h) ^ 2) = 0
      rw [fr_eq N N h le_rfl]; ring
  | succ t ht ih =>
      rw [key] at ih ⊢
      have e : ∀ b (φ : ℝ → ℝ), E y (t + 1) (fun h => A b (t + 1) h * φ (fr A N (t + 1) h)) =
          E y t fun h => A b t h * φ (fr A N t h) := by
        intro b φ
        rw [← R.pull hy b t]
        congr 1; funext h
        rw [fr_succ N t h ht]
      have e1 := e 1 id
      have e2 := e 0 (· ^ 2)
      have e3 := e 1 (· ^ 2)
      simp only [id] at e1 e2 e3
      rw [e1, e2, e3]
      linarith
end row

/-! ## The reply of the column player -/

lemma bit_prob {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProb (bit p) := by
  constructor
  · intro b; unfold bit; split_ifs <;> linarith
  · simp [bit, Fin.sum_univ_two]

lemma vb_abs {G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ} (hG : ∀ a b i j, |G a b i j| ≤ 1) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    {y : Fin 2 × Fin 2 → ℝ} (hy : ∀ α, 0 ≤ y α ∧ y α ≤ 1) (α b i) : |vb G q y α b i| ≤ 1 :=
  avg_abs (bit_prob h0 h1) fun d => avg_abs (bit_prob (hy α).1 (hy α).2) fun j => hG _ _ _ _

lemma young {ε u w : ℝ} (hε : 0 < ε) (hw : |w| ≤ 2) : u * w ≤ ε + 1 / ε * u ^ 2 := by
  have h1 : u * w ≤ |u| * 2 := by
    calc u * w ≤ |u * w| := le_abs_self _
      _ = |u| * |w| := abs_mul _ _
      _ ≤ |u| * 2 := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have h2 : ε + 1 / ε * u ^ 2 - |u| * 2 = (ε - |u|) ^ 2 / ε := by
    field_simp
    rw [← sq_abs u]; ring
  have h3 : 0 ≤ (ε - |u|) ^ 2 / ε := by positivity
  linarith

/-- Replacing the belief after the row is seen by the frozen belief `f`. -/
lemma swap_belief {ε d0 d1 f V0 V1 x : ℝ} (hε : 0 < ε) (h0 : 0 ≤ d0) (h1 : 0 ≤ d1) (hV0 : |V0| ≤ 1) (hV1 : |V1| ≤ 1)
    (hx : (1 - f) * V0 + f * V1 ≤ x) :
    1 / 2 * (d0 * V0 + d1 * V1) ≤ (d0 + d1) / 2 * x + ε * ((d0 + d1) / 2) +
      1 / ε * ((d0 + d1) / 2 * (d1 / (d0 + d1) - f) ^ 2) := by
  have hs : (d0 + d1) * (d1 / (d0 + d1)) = d1 := by
    by_cases hz : d0 + d1 = 0
    · rw [hz, zero_mul]; linarith
    · field_simp
  set p := d1 / (d0 + d1)
  have hw : |V1 - V0| ≤ 2 := by
    rw [abs_le] at *; constructor <;> linarith [hV0.1, hV0.2, hV1.1, hV1.2]
  have hy := mul_le_mul_of_nonneg_left (young (u := p - f) hε hw) (add_nonneg h0 h1)
  have hx' := mul_le_mul_of_nonneg_left hx (add_nonneg h0 h1)
  have e : d0 * V0 + d1 * V1 = (d0 + d1) * ((1 - f) * V0 + f * V1) + (d0 + d1) * ((p - f) * (V1 - V0)) := by
    linear_combination (V0 - V1) * hs
  rw [e]
  linarith

section row
variable {A : Fin 2 → (t : ℕ) → Hist t → ℝ} {D : Fin 2 → (t : ℕ) → Hist t → Fin 2 → ℝ}

/-- One stage after `N`, against a public plan `y` after which the belief moves little. -/
lemma Row.stage (R : Row A D) {y : Plan} (hy : IsPlan y) {N t : ℕ} (ht : N ≤ t) {ε c : ℝ} (hε : 0 < ε)
    (hZ : ∀ n, Z A y n ≤ Z A y N + ε ^ 2) (V : ℝ → Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℝ) (x : ℝ → Fin 2 × Fin 2 → ℝ)
    (hV : ∀ p, 0 ≤ p → p ≤ 1 → ∀ α b i, |V p α b i| ≤ 1)
    (hx : ∀ p, 0 ≤ p → p ≤ 1 → ∀ α i, (1 - p) * V p α 0 i + p * V p α 1 i ≤ x p α)
    (hc : ∀ p, 0 ≤ p → p ≤ 1 → ∑ α, x p α ≤ 4 * c) (r : Fin 2 × Fin 2) :
    E y (t + 1) (fun h => 1 / 2 * ∑ b, ∑ i, D b (t + 1) h i * V (fr A N (t + 1) h) (cur (t + 1) h + r) b i) ≤
      c + 2 * ε := by
  have p1 : E y (t + 1) (fun h => 1 / 2 * ∑ b, ∑ i, D b (t + 1) h i * V (fr A N (t + 1) h) (cur (t + 1) h + r) b i) ≤
      E y (t + 1) fun h => (A 0 (t + 1) h + A 1 (t + 1) h) / 2 * x (fr A N (t + 1) h) (cur (t + 1) h + r) +
        ε * (1 / 2 * A 0 (t + 1) h + 1 / 2 * A 1 (t + 1) h) +
        1 / ε * ∑ i, (D 0 (t + 1) h i + D 1 (t + 1) h i) / 2 *
          (D 1 (t + 1) h i / (D 0 (t + 1) h i + D 1 (t + 1) h i) - fr A N (t + 1) h) ^ 2 := by
    refine E_mono hy fun h => ?_
    obtain ⟨f0, f1⟩ := R.fr_mem N (t + 1) h
    have s := fun i => swap_belief hε (R.nonneg 0 (t + 1) h i) (R.nonneg 1 (t + 1) h i)
      (hV _ f0 f1 (cur (t + 1) h + r) 0 i) (hV _ f0 f1 (cur (t + 1) h + r) 1 i) (hx _ f0 f1 (cur (t + 1) h + r) i)
    have s0 := s 0
    have s1 := s 1
    have a0 := R.sum 0 (t + 1) h
    have a1 := R.sum 1 (t + 1) h
    simp only [Fin.sum_univ_two] at a0 a1 ⊢
    rw [← a0, ← a1]
    linarith
  have p2 : E y (t + 1) (fun h => ∑ i, (D 0 (t + 1) h i + D 1 (t + 1) h i) / 2 *
      (D 1 (t + 1) h i / (D 0 (t + 1) h i + D 1 (t + 1) h i) - fr A N (t + 1) h) ^ 2) ≤ ε ^ 2 := by
    have := R.var hy N (t + 2) (by omega)
    rw [E_step] at this
    refine le_trans (le_of_eq ?_) (this.le.trans (by linarith [hZ (t + 2)]))
    congr 1; funext h
    refine sum_congr rfl fun i _ => ?_
    have e : ∀ s j, bel A (t + 1 + 1) (ext h i j s) = D 1 (t + 1) h i / (D 0 (t + 1) h i + D 1 (t + 1) h i) := by
      intro s j; unfold bel; rw [R.succ, R.succ]
    simp only [e, R.succ, fr_succ N (t + 1) _ (Nat.le_succ_of_le ht), prev_ext, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [← sum_mul, (hy _ h).2]
    norm_num
    ring
  have p3 : E y (t + 1) (fun h => (A 0 (t + 1) h + A 1 (t + 1) h) / 2 * x (fr A N (t + 1) h) (cur (t + 1) h + r)) ≤ c := by
    rw [E_step]
    have : E y t (fun h => c * (1 / 2 * A 0 t h + 1 / 2 * A 1 t h)) = c := by
      rw [E_mul, E_add, E_mul, E_mul, R.mass hy, R.mass hy]; ring
    refine le_trans (E_mono hy fun h => ?_) this.le
    obtain ⟨f0, f1⟩ := R.fr_mem N t h
    have hs : ∑ s, x (fr A N t h) (cur t h + s + r) = ∑ α, x (fr A N t h) α :=
      ((Equiv.addLeft (cur t h)).trans (Equiv.addRight r)).sum_comp fun α => x (fr A N t h) α
    have hc' := hc _ f0 f1
    rw [← hs] at hc'
    have e : ∀ i, ∑ j, y t h j * ∑ s, 1 / 4 * ((A 0 (t + 1) (ext h i j s) + A 1 (t + 1) (ext h i j s)) / 2 *
        x (fr A N (t + 1) (ext h i j s)) (cur (t + 1) (ext h i j s) + r)) =
        (D 0 t h i + D 1 t h i) / 2 * (1 / 4 * ∑ s, x (fr A N t h) (cur t h + s + r)) := by
      intro i
      simp only [R.succ, fr_succ N t _ ht, prev_ext, cur_ext]
      rw [← sum_mul, (hy _ h).2, one_mul, mul_sum, mul_sum]
      exact sum_congr rfl fun s _ => by ring
    simp only [e]
    rw [← sum_mul, ← sum_div, sum_add_distrib, R.sum, R.sum]
    have h0 := R.A_nonneg 0 t h
    have h1 := R.A_nonneg 1 t h
    calc (A 0 t h + A 1 t h) / 2 * (1 / 4 * ∑ s, x (fr A N t h) (cur t h + s + r))
        ≤ (A 0 t h + A 1 t h) / 2 * c := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = _ := by ring
  refine p1.trans ?_
  rw [E_add, E_add, E_mul, E_mul, E_add, E_mul, E_mul, R.mass hy, R.mass hy]
  have : 1 / ε * E y (t + 1) (fun h => ∑ i, (D 0 (t + 1) h i + D 1 (t + 1) h i) / 2 *
      (D 1 (t + 1) h i / (D 0 (t + 1) h i + D 1 (t + 1) h i) - fr A N (t + 1) h) ^ 2) ≤ 1 / ε * ε ^ 2 :=
    mul_le_mul_of_nonneg_left p2 (by positivity)
  have e : 1 / ε * ε ^ 2 = ε := by field_simp
  linarith
end row

/-- The lottery: ticket `u` tells the main bit `d` which shift to use.  For uniform `u` the shift is uniform, and given shift `r`
the bit `d + r` equals `1` with probability `m / 4`. -/
def lot (m : Fin 5) (d : Fin 2) (u : Fin 4) : Fin 2 :=
  if u.val < (if d = 1 then m.val else 4 - m.val) then 0 else 1

lemma lot_sum (m : Fin 5) (Φ : Fin 2 → Fin 2 → ℝ) :
    ∑ u, ∑ d, Φ d (lot m d u) = 4 * ∑ r, ∑ d, bit ((m.val : ℝ) / 4) (d + r) * Φ d r := by
  fin_cases m <;> simp [lot, bit, Fin.sum_univ_succ] <;> ring

lemma vb_shift (G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (q : ℝ) (y : Fin 2 × Fin 2 → ℝ) (α : Fin 2 × Fin 2) (r b i : Fin 2) :
    vb G q y (α + (0, r)) b i =
      ∑ d, bit q (d + r) * ∑ j, bit (y (α + (0, r))) j * G (b + α.1) (d + α.2) i j := by
  unfold vb
  rw [← Equiv.sum_comp (Equiv.addRight r)]
  have e : ∀ d a : Fin 2, d + r + (a + r) = d + a := by revert r; decide
  simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, add_zero, e]

section row
variable {A : Fin 2 → (t : ℕ) → Hist t → ℝ} {D : Fin 2 → (t : ℕ) → Hist t → Fin 2 → ℝ}

/-- Follow `y0` before `N`; from `N` on play the column plan `Y f`, where `f` is the belief at stage `N`,
with the second signal shifted by `ρ f`. -/
noncomputable def after (A : Fin 2 → (t : ℕ) → Hist t → ℝ) (N : ℕ) (y0 : Plan) (Y : ℝ → Fin 2 × Fin 2 → ℝ) (ρ : ℝ → Fin 2) : Plan :=
  fun t h => if t < N then y0 t h else bit (Y (fr A N t h) (cur t h + (0, ρ (fr A N t h))))

lemma after_lt {N t : ℕ} (ht : t < N) (y0 Y ρ) (h : Hist t) : after A N y0 Y ρ t h = y0 t h := by
  unfold after; rw [if_pos ht]

lemma after_ge {N t : ℕ} (ht : N ≤ t) (y0 Y ρ) (h : Hist t) :
    after A N y0 Y ρ t h = bit (Y (fr A N t h) (cur t h + (0, ρ (fr A N t h)))) := by
  unfold after; rw [if_neg (by omega)]

lemma Row.after_plan (R : Row A D) {N : ℕ} {y0 : Plan} (h0 : IsPlan y0) {Y : ℝ → Fin 2 × Fin 2 → ℝ}
    (hY : ∀ p, 0 ≤ p → p ≤ 1 → ∀ α, 0 ≤ Y p α ∧ Y p α ≤ 1) (ρ) : IsPlan (after A N y0 Y ρ) := by
  intro t h
  obtain ⟨f0, f1⟩ := R.fr_mem N t h
  unfold after; split_ifs
  · exact h0 t h
  · exact bit_prob (hY _ f0 f1 _).1 (hY _ f0 f1 _).2

lemma after_w2 (N : ℕ) (y0 Y) (ρ ρ' : ℝ → Fin 2) : ∀ t (h : Hist t),
    (N ≤ t → ρ (fr A N t h) = ρ' (fr A N t h)) → w2 (after A N y0 Y ρ) t h = w2 (after A N y0 Y ρ') t h
  | 0, _, _ => rfl
  | t + 1, h, H => by
      show w2 _ t (prev h) * after A N y0 Y ρ t (prev h) _ = w2 _ t (prev h) * after A N y0 Y ρ' t (prev h) _
      by_cases ht : t < N
      · rw [after_w2 N y0 Y ρ ρ' t (prev h) fun h' => absurd h' (by omega), after_lt ht, after_lt ht]
      · have H' := H (by omega)
        rw [fr_succ N t h (by omega)] at H'
        rw [after_w2 N y0 Y ρ ρ' t (prev h) fun _ => H', after_ge (by omega), after_ge (by omega), H']

lemma after_w2_lt (N : ℕ) (y0 Y) (ρ : ℝ → Fin 2) : ∀ t (h : Hist t), t ≤ N → w2 (after A N y0 Y ρ) t h = w2 y0 t h
  | 0, _, _ => rfl
  | t + 1, h, H => by
      show w2 _ t (prev h) * after A N y0 Y ρ t (prev h) _ = w2 _ t (prev h) * y0 t (prev h) _
      rw [after_w2_lt N y0 Y ρ t (prev h) (by omega), after_lt (by omega)]

/-- Expected stage payoff when the column player with main bit `d` follows the plan `τ d`. -/
noncomputable def St (G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (D : Fin 2 → (t : ℕ) → Hist t → Fin 2 → ℝ)
    (τ : Fin 2 → Plan) (t : ℕ) : ℝ :=
  1 / 4 * ∑ d, E (τ d) t fun h => ∑ b, ∑ i, D b t h i * ∑ j, τ d t h j * G (b + (cur t h).1) (d + (cur t h).2) i j

lemma Row.St_le_one (R : Row A D) {G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ} (hG : ∀ a b i j, |G a b i j| ≤ 1)
    {τ : Fin 2 → Plan} (hτ : ∀ d, IsPlan (τ d)) (t : ℕ) : St G D τ t ≤ 1 := by
  have : ∀ d, E (τ d) t (fun h => ∑ b, ∑ i, D b t h i * ∑ j, τ d t h j * G (b + (cur t h).1) (d + (cur t h).2) i j) ≤ 2 := by
    intro d
    have e : E (τ d) t (fun h => A 0 t h + A 1 t h) = 2 := by
      rw [E_add, R.mass (hτ d), R.mass (hτ d)]; norm_num
    refine le_trans (E_mono (hτ d) fun h => ?_) e.le
    rw [← R.sum, ← R.sum, Fin.sum_univ_two]
    refine add_le_add ?_ ?_ <;>
    · refine sum_le_sum fun i _ => mul_le_of_le_one_right (R.nonneg _ _ _ _) ?_
      exact (abs_le.1 (avg_abs (hτ d t h) fun j => hG _ _ _ _)).2
  unfold St
  rw [Fin.sum_univ_two]
  linarith [this 0, this 1]

/-- Averaging over the lottery ticket gives public plans. -/
lemma avg_lot (G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) {N t : ℕ} (ht : N ≤ t) (y0 Y) (m : ℝ → Fin 5) :
    ∑ u, St G D (fun d => after A N y0 Y fun p => lot (m p) d u) t =
      2 * ∑ r : Fin 2, E (after A N y0 Y fun _ => r) t fun h => 1 / 2 * ∑ b, ∑ i, D b t h i *
        vb G ((m (fr A N t h)).val / 4) (Y (fr A N t h)) (cur t h + (0, r)) b i := by
  unfold St E
  simp only [mul_sum (s := (univ : Finset (Hist t)))]
  have L : ∀ (f : Fin 4 → Fin 2 → Hist t → ℝ), ∑ u, 1 / 4 * ∑ d, ∑ h, f u d h = ∑ h, 1 / 4 * ∑ u, ∑ d, f u d h := by
    intro f
    rw [← mul_sum, ← mul_sum]
    congr 1
    exact (sum_congr rfl fun u _ => sum_comm).trans sum_comm
  rw [L, sum_comm, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  have K := lot_sum (m (fr A N t h)) fun d r => (1 / 4) ^ t * w2 (after A N y0 Y fun _ => r) t h *
    ∑ b, ∑ i, D b t h i * ∑ j, bit (Y (fr A N t h) (cur t h + (0, r))) j * G (b + (cur t h).1) (d + (cur t h).2) i j
  have K' : ∀ u d, (1 / 4) ^ t * w2 (after A N y0 Y fun p => lot (m p) d u) t h * (∑ b, ∑ i, D b t h i *
      ∑ j, after A N y0 Y (fun p => lot (m p) d u) t h j * G (b + (cur t h).1) (d + (cur t h).2) i j) =
      (1 / 4) ^ t * w2 (after A N y0 Y fun _ => lot (m (fr A N t h)) d u) t h * ∑ b, ∑ i, D b t h i *
      ∑ j, bit (Y (fr A N t h) (cur t h + (0, lot (m (fr A N t h)) d u))) j * G (b + (cur t h).1) (d + (cur t h).2) i j := by
    intro u d
    rw [after_w2 N y0 Y _ (fun _ => lot (m (fr A N t h)) d u) t h fun _ => rfl]
    simp only [after_ge ht]
  simp only [K']
  rw [K]
  simp only [vb_shift, Fin.sum_univ_two]
  ring

/-- **The reply.**  Against a fixed row player there are four strategies of the column player whose average payoff is at most `c + 2 ε` at every
stage after some `N`. -/
theorem Row.reply (R : Row A D) {G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ} (hG : ∀ a b i j, |G a b i j| ≤ 1) {c : ℝ}
    (hc : Cert G c) {ε : ℝ} (hε : 0 < ε) : ∃ (N : ℕ) (τ : Fin 4 → Fin 2 → Plan), (∀ u d, IsPlan (τ u d)) ∧
      ∀ t, N < t → ∑ u, St G D (τ u) t ≤ 4 * (c + 2 * ε) := by
  -- choose the public plan and the stage where nearly all revelation is over
  let S : Set ℝ := {z | ∃ y n, IsPlan y ∧ z = Z A y n}
  have hS : S.Nonempty := ⟨_, fun _ _ => bit 0, 0, fun _ _ => bit_prob le_rfl zero_le_one, rfl⟩
  have hB : BddAbove S := ⟨1, by rintro z ⟨y, n, hy, rfl⟩; exact R.Z_le hy n⟩
  obtain ⟨_, ⟨y0, N, h0, rfl⟩, hN⟩ := exists_lt_of_lt_csSup hS (sub_lt_self (sSup S) (pow_pos hε 2))
  have hc' : ∀ p : ℝ, ∃ (m : Fin 5) (y : Fin 2 × Fin 2 → ℝ) (x : Fin 2 × Fin 2 → ℝ), 0 ≤ p → p ≤ 1 →
      (∀ α, 0 ≤ y α ∧ y α ≤ 1) ∧
      (∀ α i, (1 - p) * vb G (m.val / 4) y α 0 i + p * vb G (m.val / 4) y α 1 i ≤ x α) ∧ ∑ α, x α ≤ 4 * c := by
    intro p
    by_cases hp : 0 ≤ p ∧ p ≤ 1
    · obtain ⟨m, y, x, h⟩ := hc p hp.1 hp.2
      exact ⟨m, y, x, fun _ _ => h⟩
    · exact ⟨0, 0, 0, fun a b => absurd ⟨a, b⟩ hp⟩
  choose m Y x H using hc'
  have hY : ∀ p, 0 ≤ p → p ≤ 1 → ∀ α, 0 ≤ Y p α ∧ Y p α ≤ 1 := fun p a b => (H p a b).1
  refine ⟨N, fun u d => after A N y0 Y fun p => lot (m p) d u, fun u d => R.after_plan h0 hY _, ?_⟩
  intro t ht
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [avg_lot G (by omega)]
  have key : ∀ r : Fin 2, E (after A N y0 Y fun _ => r) (t + 1) (fun h => 1 / 2 * ∑ b, ∑ i, D b (t + 1) h i *
      vb G ((m (fr A N (t + 1) h)).val / 4) (Y (fr A N (t + 1) h)) (cur (t + 1) h + (0, r)) b i) ≤ c + 2 * ε := by
    intro r
    have hy := R.after_plan (N := N) h0 hY fun _ => r
    refine R.stage hy (by omega) hε ?_ (fun p => vb G ((m p).val / 4) (Y p)) x ?_ (fun p a b => (H p a b).2.1)
      (fun p a b => (H p a b).2.2) (0, r)
    · intro n
      have e : Z A (after A N y0 Y fun _ => r) N = Z A y0 N := by
        unfold Z E
        exact sum_congr rfl fun h _ => by rw [after_w2_lt N y0 Y _ N h le_rfl]
      rw [e]
      linarith [le_csSup hB ⟨_, n, hy, rfl⟩]
    · intro p a b α b' i
      have h5 : ((m p).val : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.1 (m p).isLt
      exact vb_abs hG (by positivity) (by linarith) (hY p a b) _ _ _
  rw [Fin.sum_univ_two]
  linarith [key 0, key 1]
end row

/-! ## Expectations in the original game, stage by stage -/
section general
variable {k l m n : ℕ}

/-- Splitting off the last stage of a play. -/
lemma playProb_snoc {T : ℕ} (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ)
    (σ : Strategy1 k m n (T + 2)) (τ : Strategy2 l m n (T + 2))
    (ks : Fin (T + 1) → Fin (k + 1)) (a : Fin (k + 1)) (ls : Fin (T + 1) → Fin (l + 1))
    (b : Fin (l + 1)) (is : Fin (T + 1) → Fin (m + 1)) (i : Fin (m + 1))
    (js : Fin (T + 1) → Fin (n + 1)) (j : Fin (n + 1)) :
    playProb (T := T + 1) π P σ τ (Fin.snoc ks a) (Fin.snoc ls b) (Fin.snoc is i) (Fin.snoc js j) =
    playProb (T := T) π P (fun t => σ t.castSucc) (fun t => τ t.castSucc) ks ls is js *
      P (ks (Fin.last T), ls (Fin.last T)) (a, b) *
      (σ (Fin.last (T + 1)) (Fin.snoc ks a) (fun s => (is s, js s)) i *
       τ (Fin.last (T + 1)) (Fin.snoc ls b) (fun s => (is s, js s)) j) := by
  have e : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r) (s : ℕ) (hs : s < T + 1) (hs' : s < T + 2),
      (Fin.snoc x y : Fin (T + 2) → Fin r) ⟨s, hs'⟩ = x ⟨s, hs⟩ := by
    intro r x y s hs hs'
    exact Fin.snoc_castSucc (α := fun _ => Fin r) y x ⟨s, hs⟩
  have z : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r),
      (Fin.snoc x y : Fin (T + 2) → Fin r) 0 = x 0 := fun x y => e x y 0 _ _
  unfold playProb
  rw [Fin.prod_univ_castSucc (n := T), Fin.prod_univ_castSucc (n := T + 1), z, z]
  have h1 : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r) (t : Fin (T + 1)),
      (fun s : Fin (t.castSucc.val + 1) => (Fin.snoc x y : Fin (T + 2) → Fin r)
        ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.castSucc.isLt⟩) =
      fun s : Fin (t.val + 1) => x ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩ :=
    fun x y t => funext fun s => e x y s.val _ _
  have h2 : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r) (t : Fin (T + 1)) (s : Fin t.val),
      (Fin.snoc x y : Fin (T + 2) → Fin r) ⟨s.val, Nat.lt_trans s.isLt t.castSucc.isLt⟩ =
      x ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩ := fun x y t s => e x y s.val _ _
  have h3 : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r) (s : Fin (T + 1)),
      (Fin.snoc x y : Fin (T + 2) → Fin r)
        ⟨s.val, Nat.lt_trans s.isLt (Fin.last (T + 1)).isLt⟩ = x s := fun x y s => e x y s.val _ _
  have A : (∏ t : Fin (T + 1),
      σ t.castSucc (fun s => (Fin.snoc ks a : Fin (T + 2) → _) ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.castSucc.isLt⟩)
        (fun s => ((Fin.snoc is i : Fin (T + 2) → _) ⟨s.val, Nat.lt_trans s.isLt t.castSucc.isLt⟩,
          (Fin.snoc js j : Fin (T + 2) → _) ⟨s.val, Nat.lt_trans s.isLt t.castSucc.isLt⟩))
        ((Fin.snoc is i : Fin (T + 2) → _) t.castSucc) *
      τ t.castSucc (fun s => (Fin.snoc ls b : Fin (T + 2) → _) ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.castSucc.isLt⟩)
        (fun s => ((Fin.snoc is i : Fin (T + 2) → _) ⟨s.val, Nat.lt_trans s.isLt t.castSucc.isLt⟩,
          (Fin.snoc js j : Fin (T + 2) → _) ⟨s.val, Nat.lt_trans s.isLt t.castSucc.isLt⟩))
        ((Fin.snoc js j : Fin (T + 2) → _) t.castSucc)) =
      ∏ t : Fin (T + 1),
      σ t.castSucc (fun s => ks ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩)
        (fun s => (is ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩, js ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (is t) *
      τ t.castSucc (fun s => ls ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩)
        (fun s => (is ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩, js ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (js t) := by
    refine prod_congr rfl fun t _ => ?_
    simp only [h2, Fin.snoc_castSucc]
    rw [h1 ks a t, h1 ls b t]
    rfl
  rw [A]
  simp only [h3, Fin.snoc_last, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.succ_last]
  have h4 : ∀ {r : ℕ} (x : Fin (T + 1) → Fin r) (y : Fin r),
      (fun s : Fin ((Fin.last (T + 1)).val + 1) => (Fin.snoc x y : Fin (T + 2) → Fin r)
        ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Fin.last (T + 1)).isLt⟩) = Fin.snoc x y := fun x y => rfl
  rw [h4, h4]
  have h5 : ∀ a b c d e f : ℝ, a * (b * c) * (d * (e * f)) = a * b * d * c * (e * f) := by
    intros; ring
  exact h5 _ _ _ _ _ _

/-- Expectation of a function of the first `T + 1` stages. -/
noncomputable def Ex (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ)
    (σ : InfStrategy1 k m n) (τ : InfStrategy2 l m n) (T : ℕ)
    (F : (Fin (T + 1) → Fin (k + 1)) → (Fin (T + 1) → Fin (l + 1)) → (Fin (T + 1) → Fin (m + 1)) →
      (Fin (T + 1) → Fin (n + 1)) → ℝ) : ℝ :=
  ∑ ks, ∑ ls, ∑ is, ∑ js, playProb (T := T) π P (fun t => σ t.val) (fun t => τ t.val) ks ls is js * F ks ls is js

variable (π : Fin (k + 1) × Fin (l + 1) → ℝ) (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ)
  (σ : InfStrategy1 k m n) (τ : InfStrategy2 l m n)

/-- One more stage. -/
lemma Ex_succ (T : ℕ) (F : (Fin (T + 2) → Fin (k + 1)) → (Fin (T + 2) → Fin (l + 1)) → (Fin (T + 2) → Fin (m + 1)) →
      (Fin (T + 2) → Fin (n + 1)) → ℝ) :
    Ex π P σ τ (T + 1) F = Ex π P σ τ T fun ks ls is js =>
      ∑ a, ∑ b, P (ks (Fin.last T), ls (Fin.last T)) (a, b) *
        ∑ i, ∑ j, σ (T + 1) (Fin.snoc ks a) (fun s => (is s, js s)) i *
          τ (T + 1) (Fin.snoc ls b) (fun s => (is s, js s)) j *
          F (Fin.snoc ks a) (Fin.snoc ls b) (Fin.snoc is i) (Fin.snoc js j) := by
  have sp : ∀ {r : ℕ} (f : (Fin (T + 1 + 1) → Fin r) → ℝ),
      ∑ x, f x = ∑ x : Fin (T + 1) → Fin r, ∑ y : Fin r, f (Fin.snoc x y) := fun f => sum_snoc f
  unfold Ex
  simp only [sp]
  refine sum_congr rfl fun ks _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun ls _ => ?_
  have c1 : ∀ (f : Fin (k + 1) → Fin (l + 1) → (Fin (T + 1) → Fin (m + 1)) → Fin (m + 1) →
      (Fin (T + 1) → Fin (n + 1)) → Fin (n + 1) → ℝ),
      ∑ a, ∑ b, ∑ is, ∑ i, ∑ js, ∑ j, f a b is i js j = ∑ is, ∑ js, ∑ a, ∑ b, ∑ i, ∑ j, f a b is i js j := by
    intro f
    refine (sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun is _ => sum_comm).trans ?_
    refine (sum_congr rfl fun a _ => sum_comm).trans ?_
    refine sum_comm.trans (sum_congr rfl fun is _ => ?_)
    refine (sum_congr rfl fun a _ => sum_comm).trans sum_comm
  rw [c1]
  refine sum_congr rfl fun is _ => sum_congr rfl fun js _ => ?_
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [playProb_snoc]
  have h5 : ∀ a b c d e : ℝ, a * b * (c * d) * e = a * (b * (c * d * e)) := by intros; ring
  exact h5 _ _ _ _ _

lemma Ex_zero (F : (Fin 1 → Fin (k + 1)) → (Fin 1 → Fin (l + 1)) → (Fin 1 → Fin (m + 1)) → (Fin 1 → Fin (n + 1)) → ℝ) :
    Ex π P σ τ 0 F = ∑ a, ∑ b, π (a, b) * ∑ i, ∑ j, σ 0 (fun _ => a) Fin.elim0 i * τ 0 (fun _ => b) Fin.elim0 j *
      F (fun _ => a) (fun _ => b) (fun _ => i) (fun _ => j) := by
  have u : ∀ {r : ℕ} (f : (Fin (0 + 1) → Fin r) → ℝ), ∑ x, f x = ∑ y, f fun _ => y := by
    intro r f
    exact ((Equiv.funUnique (Fin 1) (Fin r)).symm.sum_comp f).symm
  unfold Ex
  simp only [u, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold playProb
  rw [Fin.prod_univ_one, univ_eq_empty, prod_empty, mul_one, mul_assoc]
  have h0 : (fun s : Fin (0 : Fin (0 + 1)).val => (i, j)) = Fin.elim0 := funext fun s => s.elim0
  congr 2
  exact congrArg₂ (fun x y => σ 0 (fun _ => a) x i * τ 0 (fun _ => b) y j) h0 h0

lemma Ex_add (T : ℕ) (F F') : Ex π P σ τ T (fun a b c d => F a b c d + F' a b c d) = Ex π P σ τ T F + Ex π P σ τ T F' := by
  unfold Ex
  simp only [mul_add, sum_add_distrib]

variable {π P σ τ}

/-- The last stage does not matter for a function of the earlier ones. -/
lemma Ex_marginal (hP : ∀ z, IsProb (P z)) (hσ : IsInf1 σ) (hτ : IsInf2 τ) (T : ℕ)
    (F : (Fin (T + 1) → Fin (k + 1)) → (Fin (T + 1) → Fin (l + 1)) → (Fin (T + 1) → Fin (m + 1)) →
      (Fin (T + 1) → Fin (n + 1)) → ℝ) :
    Ex π P σ τ (T + 1) (fun ks ls is js => F (fun t => ks t.castSucc) (fun t => ls t.castSucc)
      (fun t => is t.castSucc) (fun t => js t.castSucc)) = Ex π P σ τ T F := by
  rw [Ex_succ]
  congr 1; funext ks ls is js
  simp only [Fin.snoc_castSucc, ← sum_mul, ← mul_sum]
  simp only [← mul_sum, (hτ _ _ _).2, mul_one, (hσ _ _ _).2]
  have := (hP (ks (Fin.last T), ls (Fin.last T))).2
  rw [Fintype.sum_prod_type] at this
  simp only [← mul_assoc, ← sum_mul, mul_one, this, one_mul]

/-- The average payoff is the average of the stage payoffs. -/
lemma payoff_eq (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ)
    (hP : ∀ z, IsProb (P z)) (hσ : IsInf1 σ) (hτ : IsInf2 τ) (T : ℕ) :
    payoff g π P σ τ T = (∑ t ∈ range (T + 1), Ex π P σ τ t fun ks ls is js =>
      g (ks (Fin.last t)) (ls (Fin.last t)) (is (Fin.last t)) (js (Fin.last t))) / ((T + 1 : ℕ) : ℝ) := by
  have key : ∀ T, Ex π P σ τ T (fun ks ls is js => ∑ t, g (ks t) (ls t) (is t) (js t)) =
      ∑ t ∈ range (T + 1), Ex π P σ τ t fun ks ls is js =>
        g (ks (Fin.last t)) (ls (Fin.last t)) (is (Fin.last t)) (js (Fin.last t)) := by
    intro T
    induction T with
    | zero =>
        rw [sum_range_one]
        congr 1; funext ks ls is js
        exact Fin.sum_univ_one _
    | succ T ih =>
        rw [sum_range_succ, ← ih, ← Ex_marginal hP hσ hτ T, ← Ex_add]
        congr 1; funext ks ls is js
        exact Fin.sum_univ_castSucc _
  rw [← key]
  unfold payoff expectedPayoff Ex
  simp only [sum_div, mul_div_assoc]
end general

/-! ## From the sixteen-state game to the reduced game -/

/-- The next states of the two players when the flips of the main bits are `s`. -/
def nk (x : Fin 4) (s : Fin 2 × Fin 2) : Fin 4 := pack (main x + s.1) (1 + s.2)
def nl (x : Fin 4) (s : Fin 2 × Fin 2) : Fin 4 := pack (main x + s.2) (1 + s.1)

lemma sum_Q (x y : Fin 4) (f : Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, Q (x, y) (a, b) * f a b = ∑ s : Fin 2 × Fin 2, 1 / 4 * f (nk x s) (nl y s) := by
  rw [sum_pack]
  refine (sum_congr rfl fun a _ => sum_congr rfl fun s _ => sum_pack _).trans ?_
  simp only [Q, main_pack, side_pack, nk, nl, Fintype.sum_prod_type]
  generalize main x = c
  generalize main y = e
  have h : (1 : Fin 2) + 1 = 0 ∧ (0 : Fin 2) ≠ 1 := by decide
  fin_cases c <;> fin_cases e <;> simp [move, Fin.sum_univ_two, h.1] <;> ring

/-- Player 1's states along a history, from the first state `z`. -/
def ksOf (z : Fin 4) : (t : ℕ) → Hist t → Fin (t + 1) → Fin 4
  | 0, _ => fun _ => z
  | t + 1, h => Fin.snoc (α := fun _ => Fin 4) (ksOf z t h.1) (nk (ksOf z t h.1 (Fin.last t)) h.2.2)

/-- Player 2's states along a history, from the first state `z`. -/
def lsOf (z : Fin 4) : (t : ℕ) → Hist t → Fin (t + 1) → Fin 4
  | 0, _ => fun _ => z
  | t + 1, h => Fin.snoc (α := fun _ => Fin 4) (lsOf z t h.1) (nl (lsOf z t h.1 (Fin.last t)) h.2.2)

def rows : (t : ℕ) → Hist t → Fin t → Fin 2
  | 0, _ => Fin.elim0
  | t + 1, h => Fin.snoc (α := fun _ => Fin 2) (rows t h.1) h.2.1.1

def cols : (t : ℕ) → Hist t → Fin t → Fin 2
  | 0, _ => Fin.elim0
  | t + 1, h => Fin.snoc (α := fun _ => Fin 2) (cols t h.1) h.2.1.2

lemma ksOf_ext (z) {t} (h : Hist t) (i j s) :
    ksOf z (t + 1) (ext h i j s) = Fin.snoc (α := fun _ => Fin 4) (ksOf z t h) (nk (ksOf z t h (Fin.last t)) s) := rfl
lemma lsOf_ext (z) {t} (h : Hist t) (i j s) :
    lsOf z (t + 1) (ext h i j s) = Fin.snoc (α := fun _ => Fin 4) (lsOf z t h) (nl (lsOf z t h (Fin.last t)) s) := rfl
lemma rows_ext {t} (h : Hist t) (i j s) : rows (t + 1) (ext h i j s) = Fin.snoc (α := fun _ => Fin 2) (rows t h) i := rfl
lemma cols_ext {t} (h : Hist t) (i j s) : cols (t + 1) (ext h i j s) = Fin.snoc (α := fun _ => Fin 2) (cols t h) j := rfl

lemma main_ks (z : Fin 4) : ∀ t (h : Hist t), main (ksOf z t h (Fin.last t)) = main z + (cur t h).1
  | 0, _ => (add_zero _).symm
  | t + 1, h => by
      show main ((Fin.snoc (α := fun _ => Fin 4) (ksOf z t h.1) (nk (ksOf z t h.1 (Fin.last t)) h.2.2)) (Fin.last (t + 1))) =
        main z + (cur t h.1 + h.2.2).1
      rw [Fin.snoc_last, nk, main_pack, main_ks z t h.1, Prod.fst_add, add_assoc]

lemma main_ls (z : Fin 4) : ∀ t (h : Hist t), main (lsOf z t h (Fin.last t)) = main z + (cur t h).2
  | 0, _ => (add_zero _).symm
  | t + 1, h => by
      show main ((Fin.snoc (α := fun _ => Fin 4) (lsOf z t h.1) (nl (lsOf z t h.1 (Fin.last t)) h.2.2)) (Fin.last (t + 1))) =
        main z + (cur t h.1 + h.2.2).2
      rw [Fin.snoc_last, nl, main_pack, main_ls z t h.1, Prod.snd_add, add_assoc]

lemma lsOf_zero (z : Fin 4) : ∀ t (h : Hist t), lsOf z t h 0 = z
  | 0, _ => rfl
  | t + 1, h => by
      have : (0 : Fin (t + 1 + 1)) = Fin.castSucc 0 := rfl
      show (Fin.snoc (α := fun _ => Fin 4) (lsOf z t h.1) _ : Fin (t + 1 + 1) → Fin 4) 0 = z
      rw [this, Fin.snoc_castSucc, lsOf_zero z t h.1]

/-- A strategy of either player, read as a plan on public histories, for a given first state. -/
def plan1 (σ : InfStrategy1 3 1 1) (z : Fin 4) : Plan := fun t h => σ t (ksOf z t h) fun s => (rows t h s, cols t h s)
def plan2 (τ : InfStrategy2 3 1 1) (z : Fin 4) : Plan := fun t h => τ t (lsOf z t h) fun s => (rows t h s, cols t h s)

/-- The expectation in the original game as a sum over public histories. -/
lemma Ex_eq (σ : InfStrategy1 3 1 1) (τ : InfStrategy2 3 1 1) : ∀ (T : ℕ)
    (F : (Fin (T + 1) → Fin 4) → (Fin (T + 1) → Fin 4) → (Fin (T + 1) → Fin 2) → (Fin (T + 1) → Fin 2) → ℝ),
    Ex (k := 3) (l := 3) (m := 1) (n := 1) start Q σ τ T F = ∑ z1, ∑ z2, 1 / 16 * ∑ h : Hist T, (1 / 4) ^ T *
      (w1 (plan1 σ z1) T h * w2 (plan2 τ z2) T h) * ∑ i, ∑ j, plan1 σ z1 T h i * plan2 τ z2 T h j *
        F (ksOf z1 T h) (lsOf z2 T h) (Fin.snoc (α := fun _ => Fin 2) (rows T h) i) (Fin.snoc (α := fun _ => Fin 2) (cols T h) j)
  | 0, F => by
      refine (Ex_zero (k := 3) (l := 3) (m := 1) (n := 1) start Q σ τ F).trans ?_
      refine sum_congr rfl fun z1 _ => sum_congr rfl fun z2 _ => ?_
      have : ∀ f : Hist 0 → ℝ, ∑ h, f h = f () := fun f => by
        exact Fintype.sum_unique (ι := Unit) f
      rw [this]
      have e : ∀ i : Fin 2, (Fin.snoc (α := fun _ => Fin 2) (Fin.elim0 : Fin 0 → Fin 2) i) = fun _ => i := by
        intro i; funext s; rw [show s = Fin.last 0 from Fin.ext (Nat.lt_one_iff.1 s.isLt), Fin.snoc_last]
      have e0 : (fun s : Fin 0 => ((Fin.elim0 s : Fin 2), (Fin.elim0 s : Fin 2))) = Fin.elim0 := funext fun s => s.elim0
      simp only [start, plan1, plan2, ksOf, lsOf, rows, cols, w1, w2, pow_zero, one_mul, e, e0]
  | T + 1, F => by
      refine (Ex_succ (k := 3) (l := 3) (m := 1) (n := 1) start Q σ τ T F).trans ?_
      refine (Ex_eq σ τ T _).trans ?_
      refine sum_congr rfl fun z1 _ => sum_congr rfl fun z2 _ => ?_
      congr 1
      rw [sum_hist]
      refine sum_congr rfl fun h _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      refine (congrArg (fun x => (1 / 4) ^ T * (w1 (plan1 σ z1) T h * w2 (plan2 τ z2) T h) *
        (plan1 σ z1 T h i * plan2 τ z2 T h j * x)) (sum_Q _ _ _)).trans ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [w1_ext, w2_ext]
      have h5 : ∀ a b c d e f : ℝ, (1 / 4) ^ T * (a * b) * (c * d * (1 / 4 * f)) = (1 / 4) ^ (T + 1) * (a * c * (b * d)) * f := by
        intros; ring
      exact h5 _ _ _ _ 0 _

/-- The payoff function of the sixteen-state game with table `G`. -/
def pay (G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (k l : Fin 4) (i j : Fin 2) : ℝ := G (main k) (main l) i j

noncomputable def rowA (σ : InfStrategy1 3 1 1) (b : Fin 2) (t : ℕ) (h : Hist t) : ℝ :=
  1 / 2 * ∑ e, w1 (plan1 σ (pack b e)) t h
noncomputable def rowD (σ : InfStrategy1 3 1 1) (b : Fin 2) (t : ℕ) (h : Hist t) (i : Fin 2) : ℝ :=
  1 / 2 * ∑ e, w1 (plan1 σ (pack b e)) t h * plan1 σ (pack b e) t h i

lemma w1_nonneg {y : Plan} (hy : IsPlan y) : ∀ t h, 0 ≤ w1 y t h
  | 0, _ => zero_le_one
  | t + 1, h => mul_nonneg (w1_nonneg hy t h.1) ((hy t h.1).1 _)

lemma row_of {σ : InfStrategy1 3 1 1} (hσ : IsInf1 σ) : Row (rowA σ) (rowD σ) where
  zero b h := by simp [rowA, w1]
  sum b t h := by
    unfold rowA rowD
    rw [← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun e _ => by
      rw [← mul_sum]; exact (congrArg _ (hσ t _ _).2).trans (mul_one _)
  succ b t h i j s := rfl
  nonneg b t h i := mul_nonneg (by norm_num) (sum_nonneg fun e _ =>
    mul_nonneg (w1_nonneg (fun t _ => hσ t _ _) t h) ((hσ t _ _).1 i))

/-- The public history as Player 2 reads it from the own states and the past actions. -/
def histOf : (t : ℕ) → (Fin (t + 1) → Fin 4) → (Fin t → Fin 2 × Fin 2) → Hist t
  | 0, _, _ => ()
  | t + 1, ls, ac => ext (histOf t (fun s => ls s.castSucc) fun s => ac s.castSucc) (ac (Fin.last t)).1 (ac (Fin.last t)).2
      (1 + side (ls (Fin.last (t + 1))), main (ls (Fin.last (t + 1))) + main (ls (Fin.last t).castSucc))

lemma histOf_ls (z : Fin 4) : ∀ t (h : Hist t), histOf t (lsOf z t h) (fun s => (rows t h s, cols t h s)) = h
  | 0, _ => rfl
  | t + 1, h => by
      obtain ⟨h, ⟨i, j⟩, s⟩ := h
      show histOf (t + 1) (lsOf z (t + 1) (ext h i j s)) (fun u => (rows (t + 1) (ext h i j s) u, cols (t + 1) (ext h i j s) u)) =
        ext h i j s
      rw [lsOf_ext, rows_ext, cols_ext, histOf]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [histOf_ls z t h]
      congr 1
      unfold nl
      rw [side_pack, main_pack]
      obtain ⟨a, b⟩ := s
      generalize main (lsOf z t h (Fin.last t)) = c
      revert a b c; decide

/-- Player 2's strategy that follows the plan `pl d` when the first main bit is `d`. -/
def real (pl : Fin 2 → Plan) : InfStrategy2 3 1 1 := fun t ls ac => pl (main (ls 0)) t (histOf t ls ac)

lemma plan2_real (pl : Fin 2 → Plan) (z : Fin 4) : plan2 (real pl) z = pl (main z) := by
  funext t h
  show pl (main (lsOf z t h 0)) t (histOf t (lsOf z t h) fun s => (rows t h s, cols t h s)) = _
  rw [histOf_ls, lsOf_zero]

/-- The stage payoff in the original game is the stage payoff in the reduced game. -/
lemma Ex_stage (G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (σ : InfStrategy1 3 1 1) (pl : Fin 2 → Plan) (T : ℕ) :
    Ex (k := 3) (l := 3) (m := 1) (n := 1) start Q σ (real pl) T (fun ks ls is js =>
      pay G (ks (Fin.last T)) (ls (Fin.last T)) (is (Fin.last T)) (js (Fin.last T))) = St G (rowD σ) pl T := by
  rw [Ex_eq]
  simp only [pay, main_ks, main_ls, plan2_real]
  have e : ∀ (f : Fin T → Fin 2) (x : Fin 2), (Fin.snoc (α := fun _ => Fin 2) f x : Fin (T + 1) → Fin 2) (Fin.last T) = x :=
    fun f x => Fin.snoc_last (α := fun _ => Fin 2) x f
  simp only [e, sum_pack, main_pack]
  unfold St E rowD
  simp only [mul_sum (s := (univ : Finset (Hist T)))]
  have c : ∀ f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Hist T → ℝ,
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ h, f a b c d h = ∑ h, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d h := by
    intro f
    refine (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans ?_
    exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  rw [c, sum_comm (s := (univ : Finset (Fin 2))) (t := (univ : Finset (Hist T))), mul_sum]
  refine sum_congr rfl fun h _ => ?_
  simp only [Fin.sum_univ_two]
  ring

lemma move_sum (a : Fin 2) : ∑ x, ∑ s, move a x s = 1 := by
  fin_cases a <;> simp [move, Fin.sum_univ_two] <;> norm_num

lemma Q_prob (z : Fin 4 × Fin 4) : IsProb (Q z) := by
  constructor
  · intro w; unfold Q move; split_ifs <;> norm_num
  · obtain ⟨x, y⟩ := z
    rw [Fintype.sum_prod_type]
    have := sum_Q x y fun _ _ => 1
    simp only [mul_one] at this
    rw [this]
    norm_num

/-- **Player 1 guarantees nothing above `c`** if the one-stage game has a certificate at level `c`. -/
theorem upper {G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ} (hG : ∀ a b i j, |G a b i j| ≤ 1) {c : ℝ} (hc : Cert G c)
    (hc1 : -1 ≤ c) {σ : InfStrategy1 3 1 1} (hσ : IsInf1 σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ T ≥ N, ∃ τ : InfStrategy2 3 1 1, IsInf2 τ ∧
      payoff (k := 3) (l := 3) (m := 1) (n := 1) (pay G) start Q σ τ T ≤ c + ε := by
  have R := row_of hσ
  obtain ⟨N, τ, hτ, H⟩ := R.reply hG hc (ε := ε / 4) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (N + 1) / (ε / 2))
  refine ⟨M, fun T hT => ?_⟩
  have hr : ∀ u, IsInf2 (l := 3) (m := 1) (n := 1) (real (τ u)) := fun u t _ _ => hτ u _ t _
  have hp : ∀ u, payoff (k := 3) (l := 3) (m := 1) (n := 1) (pay G) start Q σ (real (τ u)) T =
      (∑ t ∈ range (T + 1), St G (rowD σ) (τ u) t) / ((T + 1 : ℕ) : ℝ) := by
    intro u
    rw [payoff_eq (k := 3) (l := 3) (m := 1) (n := 1) (pay G) Q_prob hσ (hr u)]
    congr 1
    exact sum_congr rfl fun t _ => Ex_stage G σ (τ u) t
  have hs : ∑ u, payoff (k := 3) (l := 3) (m := 1) (n := 1) (pay G) start Q σ (real (τ u)) T ≤ ∑ _u : Fin 4, (c + ε) := by
    simp only [hp]
    rw [← sum_div, sum_comm, div_le_iff₀ (by positivity)]
    have hb : ∀ t ∈ range (T + 1), ∑ u, St G (rowD σ) (τ u) t ≤ 4 * (c + ε / 2) + if t < N + 1 then 8 else 0 := by
      intro t _
      split_ifs with h
      · have : ∑ u, St G (rowD σ) (τ u) t ≤ ∑ _u : Fin 4, (1 : ℝ) := sum_le_sum fun u _ => R.St_le_one hG (hτ u) t
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
        norm_num at this
        linarith
      · linarith [H t (by omega)]
    have hf : ∑ t ∈ range (T + 1), (if t < N + 1 then (8 : ℝ) else 0) ≤ 8 * (N + 1) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : #{t ∈ range (T + 1) | t < N + 1} ≤ N + 1 := by
        calc _ ≤ #(range (N + 1)) := card_le_card fun t ht => mem_range.2 (mem_filter.1 ht).2
          _ = N + 1 := card_range _
      have : ((#{t ∈ range (T + 1) | t < N + 1} : ℕ) : ℝ) ≤ N + 1 := by exact_mod_cast this
      linarith
    refine (sum_le_sum hb).trans ?_
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hT' : (M : ℝ) ≤ T := by exact_mod_cast hT
    rw [div_lt_iff₀ (by linarith)] at hM
    have := mul_le_mul_of_nonneg_right hT' (by linarith : 0 ≤ ε / 2)
    push_cast
    nlinarith
  obtain ⟨u, -, hu⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin 4))) ⟨0, mem_univ _⟩ hs
  exact ⟨real (τ u), hr u, hu⟩

/-! ## Exchanging the players, and the theorem -/

/-- The same strategy, for the other seat at the table. -/
def sw (σ : InfStrategy1 3 1 1) : InfStrategy1 3 1 1 := fun t hk ha => σ t hk fun s => (ha s).swap

lemma Q_swap (a b c d : Fin 4) : Q (a, b) (c, d) = Q (b, a) (d, c) := mul_comm _ _

lemma playProb_sw (σ : InfStrategy1 3 1 1) (τ : InfStrategy2 3 1 1) (T : ℕ) (ks ls : Fin (T + 1) → Fin 4) (is js : Fin (T + 1) → Fin 2) :
    playProb (k := 3) (l := 3) (m := 1) (n := 1) (T := T) start Q (fun t => σ t.val) (fun t => τ t.val) ks ls is js =
    playProb (k := 3) (l := 3) (m := 1) (n := 1) (T := T) start Q (fun t => sw τ t.val) (fun t => sw σ t.val) ls ks js is := by
  unfold playProb
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
  · exact prod_congr rfl fun t _ => Q_swap _ _ _ _
  · exact prod_congr rfl fun t _ => mul_comm _ _

lemma payoff_sw (G : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (σ : InfStrategy1 3 1 1) (τ : InfStrategy2 3 1 1) (T : ℕ) :
    payoff (k := 3) (l := 3) (m := 1) (n := 1) (pay fun a b i j => - G b a j i) start Q (sw τ) (sw σ) T =
      - payoff (k := 3) (l := 3) (m := 1) (n := 1) (pay G) start Q σ τ T := by
  unfold payoff expectedPayoff
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun ks _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun ls _ => ?_
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun is _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun js _ => ?_
  rw [playProb_sw σ τ T ks ls is js]
  simp only [pay, sum_neg_distrib, neg_div, mul_neg]

lemma G_abs (a b i j : Fin 2) : |G a b i j| ≤ 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [G]

lemma one_bound (v : ℝ) (h : Guarantees1 (k := 3) (l := 3) (m := 1) (n := 1) g start Q v) : v ≤ 71 / 400 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨σ, hσ, N, H⟩ := h (ε / 2) (by linarith)
  obtain ⟨M, H'⟩ := upper G_abs certG (by norm_num) hσ (ε := ε / 2) (by linarith)
  obtain ⟨τ, hτ, h2⟩ := H' (max N M) (le_max_right _ _)
  have h1 : v - ε / 2 ≤ payoff (k := 3) (l := 3) (m := 1) (n := 1) (pay G) start Q σ τ (max N M) :=
    H (max N M) (le_max_left _ _) τ hτ
  linarith

lemma two_bound (v : ℝ) (h : Guarantees2 (k := 3) (l := 3) (m := 1) (n := 1) g start Q v) : 1 / 5 ≤ v := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨τ, hτ, N, H⟩ := h (ε / 2) (by linarith)
  have hG' : ∀ a b i j, |G' a b i j| ≤ 1 := fun a b i j => by unfold G'; rw [abs_neg]; exact G_abs _ _ _ _
  obtain ⟨M, H'⟩ := upper hG' certG' (by norm_num) (σ := sw τ) (fun t _ _ => hτ t _ _) (ε := ε / 2) (by linarith)
  obtain ⟨σ, hσ, h2⟩ := H' (max N M) (le_max_right _ _)
  have h1 : payoff (k := 3) (l := 3) (m := 1) (n := 1) (pay G) start Q (sw σ) τ (max N M) ≤ v + ε / 2 :=
    H (max N M) (le_max_left _ _) (sw σ) fun t _ _ => hσ t _ _
  have h3 := payoff_sw G (sw σ) τ (max N M)
  have h4 : sw (sw σ) = σ := rfl
  rw [h4] at h3
  have h5 : payoff (k := 3) (l := 3) (m := 1) (n := 1) (pay G') start Q (sw τ) σ (max N M) ≤ -(1 / 5) + ε / 2 := h2
  have h6 : payoff (k := 3) (l := 3) (m := 1) (n := 1) (pay G') start Q (sw τ) σ (max N M) =
    - payoff (k := 3) (l := 3) (m := 1) (n := 1) (pay G) start Q (sw σ) τ (max N M) := h3
  linarith

lemma payoff_abs (σ : InfStrategy1 3 1 1) (τ : InfStrategy2 3 1 1) (hσ : IsInf1 σ) (hτ : IsInf2 τ) (T : ℕ) :
    |payoff (k := 3) (l := 3) (m := 1) (n := 1) g start Q σ τ T| ≤ 1 := by
  have hp : ∀ t ks ls is js, 0 ≤ playProb (k := 3) (l := 3) (m := 1) (n := 1) (T := t) start Q (fun t => σ t.val) (fun t => τ t.val) ks ls is js := by
    intro t ks ls is js
    unfold playProb
    refine mul_nonneg (mul_nonneg (by unfold start; norm_num) (prod_nonneg fun s _ => (Q_prob _).1 _)) (prod_nonneg fun s _ => ?_)
    exact mul_nonneg ((hσ _ _ _).1 _) ((hτ _ _ _).1 _)
  have one : ∀ t, Ex (k := 3) (l := 3) (m := 1) (n := 1) start Q σ τ t (fun _ _ _ _ => 1) = 1 := by
    intro t
    induction t with
    | zero =>
        rw [Ex_zero]
        have h1 : ∀ a b, (∑ i, ∑ j, σ 0 (fun _ => a) Fin.elim0 i * τ 0 (fun _ => b) Fin.elim0 j * 1) = 1 := by
          intro a b
          simp only [mul_one, ← mul_sum, (hτ _ _ _).2, (hσ _ _ _).2]
        simp only [h1, start]
        simp
        norm_num
    | succ t ih => exact (Ex_marginal Q_prob hσ hτ t fun _ _ _ _ => 1).trans ih
  have st : ∀ t, |Ex (k := 3) (l := 3) (m := 1) (n := 1) start Q σ τ t (fun ks ls is js =>
      g (ks (Fin.last t)) (ls (Fin.last t)) (is (Fin.last t)) (js (Fin.last t)))| ≤ 1 := by
    intro t
    rw [← one t]
    unfold Ex
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ks _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ls _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun is _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun js _ => ?_)
    rw [abs_mul, abs_of_nonneg (hp _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (G_abs _ _ _ _) (hp _ _ _ _ _)
  rw [payoff_eq (k := 3) (l := 3) (m := 1) (n := 1) g Q_prob hσ hτ, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ)),
    div_le_one (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => st t).trans ?_)
  simp

lemma Q_two (z w : Fin 4 × Fin 4) : ∑ y, Q z y * Q y w = 1 / 16 := by
  obtain ⟨x, y⟩ := z
  obtain ⟨a, b⟩ := w
  rw [Fintype.sum_prod_type, sum_Q x y fun u v => Q (u, v) (a, b)]
  simp only [Q, nk, nl, main_pack, Fintype.sum_prod_type]
  generalize main x = c; generalize main y = d; generalize main a = e; generalize main b = f
  generalize side a = s; generalize side b = t
  have h : (1 : Fin 2) + 1 = 0 := by decide
  fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> fin_cases s <;> fin_cases t <;>
    simp [move, Fin.sum_univ_two, h] <;> norm_num

lemma Q_pow (z w : Fin 4 × Fin 4) : ∀ n, ((Matrix.of Q) ^ (n + 2)) z w = 1 / 16 := by
  intro n
  induction n generalizing z with
  | zero => rw [zero_add, pow_two, Matrix.mul_apply]; exact Q_two z w
  | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 from rfl, pow_succ', Matrix.mul_apply]
      simp only [ih, ← sum_mul, Matrix.of_apply, (Q_prob z).2, one_mul]

lemma start_stat (w : Fin 4 × Fin 4) : ∑ z, start z * Q z w = start w := by
  have h : ∀ z, start z * Q z w = ∑ y, Q (0, 0) y * Q y z * Q z w := by
    intro z; rw [← sum_mul, Q_two]; rfl
  simp only [h]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, Q_two]
  rw [← sum_mul, (Q_prob _).2]
  simp [start]

lemma g1_low : Guarantees1 (k := 3) (l := 3) (m := 1) (n := 1) g start Q (-1) := fun ε hε =>
  ⟨fun _ _ _ => bit 0, fun _ _ _ => bit_prob le_rfl zero_le_one, 0, fun T _ τ hτ => by
    linarith [(abs_le.1 (payoff_abs _ τ (fun _ _ _ => bit_prob le_rfl zero_le_one) hτ T)).1]⟩

lemma g2_high : Guarantees2 (k := 3) (l := 3) (m := 1) (n := 1) g start Q 1 := fun ε hε =>
  ⟨fun _ _ _ => bit 0, fun _ _ _ => bit_prob le_rfl zero_le_one, 0, fun T _ σ hσ => by
    linarith [(abs_le.1 (payoff_abs σ _ hσ (fun _ _ _ => bit_prob le_rfl zero_le_one) T)).2]⟩

/-- **The sixteen-state example.**  The chain is stochastic, the uniform law is stationary, and from
two steps on every transition probability is `1/16` (so the chain is irreducible and aperiodic: its matrix is
primitive, in particular irreducible, in the sense of Mathlib).  Payoffs lie in
`[-1, 1]`.  From the uniform start Player 1 guarantees nothing above `71/400`, Player 2 guarantees nothing below `1/5`,
so the largest amount Player 1 can guarantee is below the smallest amount Player 2 can guarantee, and there is no uniform value. -/
theorem no_uniform_value :
    (∀ z, IsProb (Q z)) ∧ IsProb start ∧ (∀ w, ∑ z, start z * Q z w = start w) ∧
    (∀ n ≥ 2, ∀ z w, ((Matrix.of Q) ^ n) z w = 1 / 16) ∧
    (Matrix.of Q).IsPrimitive ∧ (Matrix.of Q).IsIrreducible ∧
    (∀ a b i j, g a b i j ∈ Set.Icc (-1 : ℝ) 1) ∧
    Guarantees1 (k := 3) (l := 3) (m := 1) (n := 1) g start Q (-1) ∧
    Guarantees2 (k := 3) (l := 3) (m := 1) (n := 1) g start Q 1 ∧
    (∀ v, Guarantees1 (k := 3) (l := 3) (m := 1) (n := 1) g start Q v → v ≤ 71 / 400) ∧
    (∀ v, Guarantees2 (k := 3) (l := 3) (m := 1) (n := 1) g start Q v → 1 / 5 ≤ v) ∧
    sSup {v | Guarantees1 (k := 3) (l := 3) (m := 1) (n := 1) g start Q v} <
      sInf {v | Guarantees2 (k := 3) (l := 3) (m := 1) (n := 1) g start Q v} ∧
    ¬ ∃ v, IsUniformValue (k := 3) (l := 3) (m := 1) (n := 1) g start Q v := by
  have hp : (Matrix.of Q).IsPrimitive := ⟨fun z w => (Q_prob z).1 w, 2, by norm_num, fun z w => by rw [Q_pow z w 0]; norm_num⟩
  refine ⟨Q_prob, ⟨fun _ => by unfold start; norm_num, by simp [start]⟩, start_stat, ?_, hp, hp.isIrreducible, fun a b i j => abs_le.1 (G_abs _ _ _ _),
    g1_low, g2_high, one_bound, two_bound, ?_, ?_⟩
  · intro n hn z w
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact Q_pow z w m
  · have h1 : sSup {v | Guarantees1 (k := 3) (l := 3) (m := 1) (n := 1) g start Q v} ≤ 71 / 400 :=
      csSup_le ⟨-1, g1_low⟩ fun v h => one_bound v h
    have h2 : 1 / 5 ≤ sInf {v | Guarantees2 (k := 3) (l := 3) (m := 1) (n := 1) g start Q v} :=
      le_csInf ⟨1, g2_high⟩ fun v h => two_bound v h
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by norm_num) h2)
  · rintro ⟨v, h1, h2⟩
    linarith [one_bound v h1, two_bound v h2]

end Sixteen

end CorrelatedChainGames
