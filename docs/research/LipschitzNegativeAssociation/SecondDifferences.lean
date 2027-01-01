import research.LipschitzNegativeAssociation.Definitions

/-!
# Functions with small second differences

`Var f ≤ n/2 + κ n²/4` when all mixed second differences are at most `κ`.
-/

namespace LipschitzNA

variable {n : ℕ}

/-- Average of `f` over coordinate `i` taken as an independent bit with mean `p`. -/
def avg (p : ℝ) (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  p * f (Function.update x i true) + (1 - p) * f (Function.update x i false)

lemma disc_avg_ne (p : ℝ) {i j : Fin n} (h : j ≠ i) (f : (Fin n → Bool) → ℝ) :
    disc j (avg p i f) = avg p i (disc j f) := by
  funext x
  simp only [disc, avg, Function.update_comm h]
  ring

lemma disc_avg_self (p : ℝ) (i : Fin n) (f : (Fin n → Bool) → ℝ) (x) :
    disc i (avg p i f) x = 0 := by
  simp [disc, avg]

lemma abs_avg_le {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (i : Fin n) (f : (Fin n → Bool) → ℝ) {K : ℝ}
    (h : ∀ x, |f x| ≤ K) (x) : |avg p i f x| ≤ K := by
  have a := abs_le.mp (h (Function.update x i true))
  have b := abs_le.mp (h (Function.update x i false))
  unfold avg
  rw [abs_le]
  constructor <;> nlinarith [a.1, a.2, b.1, b.2]

/-- Increasing if every discrete derivative is nonnegative. -/
lemma mono_of_disc (g : (Fin n → Bool) → ℝ) (h : ∀ i x, 0 ≤ disc i g x) : Monotone g :=
  monotone_of_step g fun x i => sub_nonneg.1 (h i x)

/-- Number of ones in `s`. -/
def cnt (s : Finset (Fin n)) (x : Fin n → Bool) : ℝ := ∑ j ∈ s, bit j x

/-- `Q s = - ∑ Cov(X_i, X_j)` over unordered pairs in `s`, written with the variance of the count. -/
noncomputable def Q (μ : (Fin n → Bool) → ℝ) (s : Finset (Fin n)) : ℝ :=
  ((∑ i ∈ s, expect μ (bit i) * (1 - expect μ (bit i))) -
    (expect μ (fun x => cnt s x * cnt s x) - expect μ (cnt s) * expect μ (cnt s))) / 2

lemma bit_sq (i : Fin n) (x) : bit i x * bit i x = bit i x := by
  unfold bit; split_ifs <;> norm_num

lemma Q_insert (μ : (Fin n → Bool) → ℝ) {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) :
    Q μ (insert i s) = Q μ s -
      (expect μ (fun x => bit i x * cnt s x) - expect μ (bit i) * expect μ (cnt s)) := by
  have e1 : cnt (insert i s) = fun x => bit i x + cnt s x := by
    funext x; simp only [cnt, Finset.sum_insert hi]
  have e2 : (fun x => cnt (insert i s) x * cnt (insert i s) x) =
      fun x => (bit i x + 2 * (bit i x * cnt s x)) + cnt s x * cnt s x := by
    funext x; rw [e1]; linear_combination bit_sq i x
  unfold Q
  rw [e2, e1, Finset.sum_insert hi, expect_add, expect_add, expect_smul, expect_add]
  ring

lemma disc_cnt_mem {s : Finset (Fin n)} {j : Fin n} (hj : j ∈ s) (x) : disc j (cnt s) x = 1 := by
  simp only [disc, cnt, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp [bit]
  · intro b _ hb; simp [bit, Function.update_of_ne hb]
  · exact fun h => absurd hj h

lemma disc_eq_zero {g : (Fin n → Bool) → ℝ} {s : Finset (Fin n)} (hg : DependsOn g (s : Set (Fin n)))
    {j : Fin n} (hj : j ∉ s) (x) : disc j g x = 0 := by
  unfold disc
  rw [hg (x := Function.update x j true) (y := Function.update x j false), sub_self]
  intro i hi
  have : i ≠ j := fun e => hj (e ▸ hi)
  simp [Function.update_of_ne this]

/-- Main induction: integrate the coordinates of `s` out one at a time. -/
theorem second_moment_le (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hNA : NegativelyAssociated μ) {κ : ℝ} (hκ : 0 ≤ κ) (s : Finset (Fin n)) :
    ∀ f : (Fin n → Bool) → ℝ, DependsOn f (s : Set (Fin n)) → (∀ i x, |disc i f x| ≤ 1) →
      (∀ i j, i ≠ j → ∀ x, |disc j (disc i f) x| ≤ κ) →
      ∃ c : ℝ, (∀ x, |f x - c| ≤ s.card) ∧
        expect μ (fun x => (f x - c) * (f x - c)) ≤
          s.card / 4 + 2 * (κ * n + 1) * Q μ s := by
  induction s using Finset.induction_on with
  | empty =>
    intro f hf _ _
    have hc : ∀ x, f x = f fun _ => false := fun x => hf fun i hi => by simp at hi
    refine ⟨f fun _ => false, fun x => by simp [hc x], ?_⟩
    have : (fun x => (f x - f fun _ => false) * (f x - f fun _ => false)) = fun _ => (0 : ℝ) := by
      funext x; rw [hc x]; ring
    rw [this]
    simp [Q, cnt, expect]
  | insert i s hi ih =>
    intro f hf hL hK
    set p := expect μ (bit i) with hp
    have p0 : 0 ≤ p := Finset.sum_nonneg fun x _ => mul_nonneg (h0 x) (bit_mem i x).1
    have p1 : p ≤ 1 := by
      rw [← h1]
      exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (h0 x) (bit_mem i x).2
    have secdep : ∀ b, DependsOn (fun x => f (Function.update x i b)) (s : Set (Fin n)) := by
      intro b x y h
      refine hf fun j hj => ?_
      by_cases e : j = i
      · subst e; simp
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact h j (by simpa [e] using hj)
    have f'dep : DependsOn (avg p i f) (s : Set (Fin n)) := by
      intro x y h
      have a := secdep true h
      have b := secdep false h
      simp only at a b
      simp only [avg, a, b]
    have ddep : DependsOn (disc i f) (s : Set (Fin n)) := by
      intro x y h
      have a := secdep true h
      have b := secdep false h
      simp only at a b
      simp only [disc, a, b]
    have f'L : ∀ j x, |disc j (avg p i f) x| ≤ 1 := by
      intro j x
      by_cases e : j = i
      · subst e; rw [disc_avg_self]; simp
      · rw [disc_avg_ne p e]; exact abs_avg_le p0 p1 i _ (hL j) x
    have f'K : ∀ a j, a ≠ j → ∀ x, |disc j (disc a (avg p i f)) x| ≤ κ := by
      intro a j haj x
      by_cases ea : a = i
      · subst ea
        have : disc a (avg p a f) = fun _ => 0 := funext (disc_avg_self p a f)
        rw [this]; simpa [disc] using hκ
      · rw [disc_avg_ne p ea]
        by_cases ej : j = i
        · subst ej; rw [disc_avg_self]; simpa using hκ
        · rw [disc_avg_ne p ej]; exact abs_avg_le p0 p1 i _ (hK a j haj) x
    obtain ⟨c, hb, hE⟩ := ih (avg p i f) f'dep f'L f'K
    have up : ∀ x : Fin n → Bool, ∀ b, x i = b → Function.update x i b = x := by
      intro x b h; subst h; exact Function.update_eq_self i x
    have split : ∀ x, f x = avg p i f x + (bit i x - p) * disc i f x := by
      intro x
      cases h : x i
      · simp only [avg, disc, bit, h]; rw [up x false h]; simp; ring
      · simp only [avg, disc, bit, h]; rw [up x true h]; simp; ring
    refine ⟨c, fun x => ?_, ?_⟩
    · have a := abs_le.mp (hb x)
      have b := abs_le.mp (hL i x)
      have t := bit_mem i x
      have q : |(bit i x - p) * disc i f x| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (abs_le.mpr ⟨by linarith [t.1], by linarith [t.2]⟩) (abs_nonneg _) (hL i x)
      have q' := abs_le.mp q
      rw [Finset.card_insert_of_notMem hi, split x]
      push_cast
      rw [abs_le]; constructor <;> linarith [a.1, a.2, q'.1, q'.2]
    · set G : (Fin n → Bool) → ℝ := fun x => 2 * (disc i f x * (avg p i f x - c)) with hG
      set K : ℝ := 2 * (κ * n + 1) with hKdef
      have K0 : 0 ≤ K := by positivity
      have Gdep : DependsOn G (s : Set (Fin n)) := by
        intro x y h; simp only [hG, ddep h, f'dep h]
      have cdep : DependsOn (cnt s) (s : Set (Fin n)) := by
        intro x y h
        exact Finset.sum_congr rfl fun j hj => by simp only [bit, h j hj]
      have scard : (s.card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
      have Hm : Monotone fun x => G x + K * cnt s x := by
        refine mono_of_disc _ fun j x => ?_
        have e : disc j (fun x => G x + K * cnt s x) x = disc j G x + K * disc j (cnt s) x := by
          simp only [disc]; ring
        rw [e]
        by_cases hj : j ∈ s
        · rw [disc_cnt_mem hj]
          have hij : i ≠ j := fun e => hi (e ▸ hj)
          have eG : disc j G x = 2 * (disc j (disc i f) x * (avg p i f (Function.update x j true) - c)
              + disc i f (Function.update x j false) * disc j (avg p i f) x) := by
            simp only [hG]; unfold disc; ring
          have b1 : |disc j (disc i f) x * (avg p i f (Function.update x j true) - c)| ≤ κ * n := by
            rw [abs_mul]
            exact mul_le_mul (hK i j hij x) ((hb _).trans scard) (abs_nonneg _) hκ
          have b2 : |disc i f (Function.update x j false) * disc j (avg p i f) x| ≤ 1 := by
            rw [abs_mul]; exact mul_le_one₀ (hL i _) (abs_nonneg _) (f'L j x)
          rw [eG, hKdef]
          linarith [(abs_le.mp b1).1, (abs_le.mp b2).1]
        · rw [disc_eq_zero Gdep hj, disc_eq_zero cdep hj]; simp
      have Hd : DependsOn (fun x => G x + K * cnt s x) ({i}ᶜ : Set (Fin n)) := by
        intro x y h
        have h' : ∀ j ∈ (s : Set (Fin n)), x j = y j := fun j hj =>
          h j (by rintro rfl; exact hi hj)
        simp only [Gdep h', cdep h']
      have mb : Monotone (bit i) := by
        intro x y h
        have := h i
        unfold bit
        revert this
        cases x i <;> cases y i <;> simp
      have db : DependsOn (bit i) ({i} : Set (Fin n)) := by
        intro x y h
        simp only [bit, h i rfl]
      have T := hNA {i} _ _ mb Hm db Hd
      have t1 : (fun x => bit i x * (G x + K * cnt s x)) =
          fun x => bit i x * G x + K * (bit i x * cnt s x) := by funext x; ring
      rw [t1, expect_add, expect_smul μ _ K, expect_add, expect_smul μ _ K] at T
      have pt : ∀ x, (f x - c) * (f x - c) ≤
          ((avg p i f x - c) * (avg p i f x - c) + (bit i x * G x - p * G x)) +
            ((1 - 2 * p) * bit i x + p ^ 2 * 1) := by
        intro x
        have b := abs_le.mp (hL i x)
        have d2 : disc i f x ^ 2 ≤ 1 := by nlinarith [b.1, b.2]
        have t := bit_sq i x
        have e3 : (bit i x - p) ^ 2 = (1 - 2 * p) * bit i x + p ^ 2 := by linear_combination t
        have e4 := mul_le_mul_of_nonneg_left d2 (sq_nonneg (bit i x - p))
        rw [split x]
        simp only [hG]
        nlinarith [e3, e4]
      have M := expect_mono h0 pt
      have one : expect μ (fun _ => (1 : ℝ)) = 1 := by simp [expect, h1]
      rw [expect_add, expect_add, expect_add, expect_sub, expect_smul μ G p,
        expect_smul μ (bit i) (1 - 2 * p),
        expect_smul μ (fun _ => (1 : ℝ)), one] at M
      rw [Q_insert μ hi, Finset.card_insert_of_notMem hi]
      push_cast
      rw [← hp]
      rw [← hp] at M
      nlinarith [sq_nonneg (p - 1 / 2)]

/-- Second differences bounded by `κ`: `Var f ≤ n/2 + κ n²/4` under NA, for 1-Lipschitz `f`. -/
theorem variance_le_of_second_diff (μ : (Fin n → Bool) → ℝ) (h0 : ∀ x, 0 ≤ μ x)
    (h1 : ∑ x, μ x = 1) (hNA : NegativelyAssociated μ) (f : (Fin n → Bool) → ℝ)
    (hf : LipschitzOne f) {κ : ℝ} (hκ : 0 ≤ κ)
    (hK : ∀ i j, i ≠ j → ∀ x, |disc j (disc i f) x| ≤ κ) :
    expect μ (fun x => (f x - expect μ f) * (f x - expect μ f)) ≤ n / 2 + κ * n ^ 2 / 4 := by
  have hL : ∀ i x, |disc i f x| ≤ 1 := fun i x => step_abs f hf x i
  obtain ⟨c, -, hE⟩ := second_moment_le μ h0 h1 hNA hκ Finset.univ f
    (fun x y h => congrArg f (funext fun i => h i (by simp))) hL hK
  have one : expect μ (fun _ => (1 : ℝ)) = 1 := by simp [expect, h1]
  have center : ∀ (g : (Fin n → Bool) → ℝ) (a : ℝ), expect μ (fun x => (g x - a) * (g x - a)) =
      expect μ (fun x => g x * g x) - 2 * a * expect μ g + a ^ 2 := by
    intro g a
    have : (fun x => (g x - a) * (g x - a)) =
        fun x => (g x * g x - (2 * a) * g x) + a ^ 2 * 1 := by funext x; ring
    rw [this, expect_add, expect_sub, expect_smul, expect_smul μ (fun _ => (1 : ℝ)), one]; ring
  have hQ : Q μ Finset.univ ≤ n / 8 := by
    have v : 0 ≤ expect μ (fun x => (cnt Finset.univ x - expect μ (cnt Finset.univ)) *
        (cnt Finset.univ x - expect μ (cnt Finset.univ))) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (h0 x) (mul_self_nonneg _)
    rw [center] at v
    have b : ∑ i : Fin n, expect μ (bit i) * (1 - expect μ (bit i)) ≤ ∑ _i : Fin n, (1 / 4 : ℝ) :=
      Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (expect μ (bit i) - 1 / 2)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at b
    unfold Q
    nlinarith
  rw [center] at hE ⊢
  simp only [Finset.card_univ, Fintype.card_fin] at hE
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have m := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 2 * (κ * n + 1) by positivity)
  nlinarith [sq_nonneg (expect μ f - c)]

end LipschitzNA
