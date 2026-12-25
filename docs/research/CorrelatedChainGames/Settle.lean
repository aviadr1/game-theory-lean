import research.CorrelatedChainGames.Permanent

/-! # Correlated Markov chain games whose payoff table settles

The main theorem, `value_converges`, answers the question of arXiv:1210.7221 under **one extra hypothesis**,
`Settles g P`: inside a recurrence class of the chain on `K × L` the payoff table does not change.  The chain,
its initial law and the correlation of the two private components are arbitrary.  The full question is the
same statement without that hypothesis.

The proof reduces the chain to the theorem of `Permanent.lean` on payoff tables that are fixed for ever.  A
rate that does not depend on the types, on which the proof rests, was announced without proof by Neyman and
Sorin (Int. J. Game Theory 39 (2010), section 5, Comment 4).  This file does not claim that the result is
new. -/

open Finset Filter
namespace CorrelatedChainGames
namespace Settled

/-- `w` can be reached from `z` in finitely many steps (possibly none) of positive probability. -/
def Reach {S : Type} (P : S → S → ℝ) : S → S → Prop := Relation.ReflTransGen fun z w => 0 < P z w

/-- `z` lies in a recurrence class: the chain can return from every state that it can reach. -/
def Recurrent {S : Type} (P : S → S → ℝ) (z : S) : Prop := ∀ w, Reach P z w → Reach P w z

/-- The payoff table is constant on every recurrence class. -/
def Settles {k l m n : ℕ} (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ) : Prop :=
  ∀ z, Recurrent P z → ∀ w, Reach P z w → g w.1 w.2 = g z.1 z.2

/-! ## Paths, laws of paths and conditional averages -/
section laws
variable {S K : Type} [Fintype S] [Fintype K]

/-- A finite path, continued by its last state. -/
def ext {T : ℕ} (w : Fin (T + 1) → S) : ℕ → S := fun i => w ⟨min i T, by omega⟩

/-- Expectation of a function of the path under the law of the first `T + 1` states. -/
noncomputable def Ex (p : (T : ℕ) → (Fin (T + 1) → S) → ℝ) (T : ℕ) (F : (ℕ → S) → ℝ) : ℝ := ∑ w, p T w * F (ext w)

/-- `F` depends on the states `0, ..., n` only. -/
def Cyl (n : ℕ) (F : (ℕ → S) → ℝ) : Prop := ∀ ω ω', (∀ i ≤ n, ω i = ω' i) → F ω = F ω'

/-- Consistent probability laws on finite paths. -/
structure Law (p : (T : ℕ) → (Fin (T + 1) → S) → ℝ) : Prop where
  prob : ∀ T, IsProb (p T)
  cyl : ∀ n T, n ≤ T → ∀ F, Cyl n F → Ex p T F = Ex p n F

/-- The first `n + 1` observations. -/
def Ob (own : S → K) (n : ℕ) (ω : ℕ → S) : Fin (n + 1) → K := fun i => own (ω i)

/-- `f` is a function of the first `n + 1` observations. -/
def Dep (own : S → K) (n : ℕ) (f : (ℕ → S) → ℝ) : Prop := ∃ h : (Fin (n + 1) → K) → ℝ, ∀ ω, f ω = h (Ob own n ω)

variable {p : (T : ℕ) → (Fin (T + 1) → S) → ℝ} {own : S → K}

lemma Dep.mono {n q : ℕ} (h : n ≤ q) {f : (ℕ → S) → ℝ} (hf : Dep own n f) : Dep own q f := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨fun x => k fun i => x ⟨i.val, by omega⟩, fun ω => hk ω⟩

lemma Dep.cyl {n : ℕ} {f : (ℕ → S) → ℝ} (hf : Dep own n f) : Cyl n f := by
  obtain ⟨k, hk⟩ := hf
  intro ω ω' h
  rw [hk, hk]
  congr 1; funext i; exact congrArg own (h i (by omega))

lemma Cyl.mono {n q : ℕ} (h : n ≤ q) {f : (ℕ → S) → ℝ} (hf : Cyl n f) : Cyl q f :=
  fun ω ω' H => hf ω ω' fun i hi => H i (hi.trans h)

lemma Cyl.mul {n : ℕ} {f g : (ℕ → S) → ℝ} (hf : Cyl n f) (hg : Cyl n g) : Cyl n fun ω => f ω * g ω :=
  fun ω ω' H => by simp only [hf ω ω' H, hg ω ω' H]

lemma Cyl.sum {D : Type} [Fintype D] {n : ℕ} {f : D → (ℕ → S) → ℝ} (hf : ∀ d, Cyl n (f d)) :
    Cyl n fun ω => ∑ d, f d ω := fun ω ω' H => Finset.sum_congr rfl fun d _ => hf d ω ω' H

lemma Ex_mono (hp : Law p) (T : ℕ) {F G : (ℕ → S) → ℝ} (h : ∀ ω, F ω ≤ G ω) : Ex p T F ≤ Ex p T G :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h _) ((hp.prob T).1 w)

lemma Ex_const (hp : Law p) (T : ℕ) (c : ℝ) : Ex p T (fun _ => c) = c := by
  rw [Ex, ← Finset.sum_mul, (hp.prob T).2, one_mul]

lemma Ex_add (T : ℕ) (F G : (ℕ → S) → ℝ) : Ex p T (fun ω => F ω + G ω) = Ex p T F + Ex p T G := by
  simp only [Ex, mul_add, Finset.sum_add_distrib]

lemma Ex_sub (T : ℕ) (F G : (ℕ → S) → ℝ) : Ex p T (fun ω => F ω - G ω) = Ex p T F - Ex p T G := by
  simp only [Ex, mul_sub, Finset.sum_sub_distrib]

lemma Ex_smul (T : ℕ) (c : ℝ) (F : (ℕ → S) → ℝ) : Ex p T (fun ω => c * F ω) = c * Ex p T F := by
  simp only [Ex, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma Ex_sum {D : Type} [Fintype D] (T : ℕ) (F : D → (ℕ → S) → ℝ) :
    Ex p T (fun ω => ∑ d, F d ω) = ∑ d, Ex p T (F d) := by
  simp only [Ex, Finset.mul_sum]; exact Finset.sum_comm

lemma Ex_abs (hp : Law p) (T : ℕ) (F : (ℕ → S) → ℝ) : |Ex p T F| ≤ Ex p T fun ω => |F ω| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [abs_mul, abs_of_nonneg ((hp.prob T).1 w)]

/-- Conditional averages given the first observations, as averages over paths. -/
lemma kernel (hp : Law p) (own : S → K) (n T : ℕ) : ∃ κ : (Fin (n + 1) → K) → (Fin (T + 1) → S) → ℝ,
    (∀ x, IsProb (κ x)) ∧ ∀ (G : (ℕ → S) → ℝ) (h : (ℕ → S) → ℝ), Dep own n h →
      Ex p T (fun ω => G ω * h ω) = Ex p T fun ω => (∑ w, κ (Ob own n ω) w * G (ext w)) * h ω := by
  classical
  let P : (Fin (n + 1) → K) → ℝ := fun x => ∑ w, if Ob own n (ext w) = x then p T w else 0
  have p0 := (hp.prob T).1
  have pP : ∀ w, P (Ob own n (ext w)) = 0 → p T w = 0 := by
    intro w h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => by split_ifs; exacts [p0 v, le_rfl])).1 h w (Finset.mem_univ w)
    simpa using this
  let κ : (Fin (n + 1) → K) → (Fin (T + 1) → S) → ℝ := fun x w =>
    if P x = 0 then p T w else (if Ob own n (ext w) = x then p T w else 0) / P x
  refine ⟨κ, fun x => ?_, fun G h hh => ?_⟩
  · by_cases hx : P x = 0
    · have : κ x = p T := by funext w; simp [κ, hx]
      rw [this]; exact hp.prob T
    · refine ⟨fun w => ?_, ?_⟩
      · simp only [κ, hx, if_false]
        exact div_nonneg (by split_ifs; exacts [p0 w, le_rfl])
          (Finset.sum_nonneg fun v _ => by split_ifs; exacts [p0 v, le_rfl])
      · simp only [κ, hx, if_false, ← Finset.sum_div]
        exact div_self hx
  · obtain ⟨k, hk⟩ := hh
    have key : ∀ w, ∑ v, p T v * h (ext v) * κ (Ob own n (ext v)) w = p T w * h (ext w) := by
      intro w
      have e1 : ∀ v, p T v * h (ext v) * κ (Ob own n (ext v)) w =
          (if Ob own n (ext v) = Ob own n (ext w) then p T v else 0) * (h (ext w) * p T w / P (Ob own n (ext w))) := by
        intro v
        by_cases hv : P (Ob own n (ext v)) = 0
        · simp [pP v hv]
        · by_cases hvw : Ob own n (ext v) = Ob own n (ext w)
          · rw [if_pos hvw, hk, hk, hvw]
            have hv' := hv; rw [hvw] at hv'
            simp only [κ, hv', if_false, if_true]; ring
          · rw [if_neg hvw]
            simp only [κ, hv, if_false, if_neg (Ne.symm hvw), zero_div, mul_zero, zero_mul]
      simp only [e1, ← Finset.sum_mul]
      change P (Ob own n (ext w)) * _ = _
      by_cases hw : P (Ob own n (ext w)) = 0
      · simp [pP w hw]
      · field_simp
    calc Ex p T (fun ω => G ω * h ω) = ∑ w, G (ext w) * ∑ v, p T v * h (ext v) * κ (Ob own n (ext v)) w := by
          simp only [Ex, key]; exact Finset.sum_congr rfl fun w _ => by ring
      _ = _ := by
          simp only [Ex, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring

/-- **Bounded martingales settle in `L¹`**, by their energies. -/
lemma settle (hp : Law p) {f : ℕ → (ℕ → S) → ℝ} {c : ℝ} (hc : ∀ n ω, |f n ω| ≤ c) (hd : ∀ n, Dep own n (f n))
    (hm : ∀ n q, n ≤ q → ∀ h, Dep own n h → Ex p q (fun ω => f q ω * h ω) = Ex p q fun ω => f n ω * h ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ n₀, ∀ n ≥ n₀, ∀ q ≥ n, ∀ T ≥ q, Ex p T (fun ω => |f q ω - f n ω|) ≤ δ := by
  let en : ℕ → ℝ := fun n => Ex p n fun ω => f n ω * f n ω
  have sq : ∀ n q, n ≤ q → Ex p q (fun ω => (f q ω - f n ω) ^ 2) = en q - en n := by
    intro n q h
    have h1 := hm n q h (f n) (hd n)
    have h2 : Ex p q (fun ω => f n ω * f n ω) = en n := hp.cyl n q h _ ((hd n).cyl.mul (hd n).cyl)
    have h3 : Ex p q (fun ω => (f q ω - f n ω) ^ 2) = Ex p q (fun ω => f q ω * f q ω) -
        2 * Ex p q (fun ω => f q ω * f n ω) + Ex p q (fun ω => f n ω * f n ω) := by
      rw [← Ex_smul, ← Ex_sub, ← Ex_add]; congr 1; funext ω; ring
    rw [h3, h1, h2]; ring
  have bd : BddAbove (Set.range en) := by
    refine ⟨c * c, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (Ex_mono hp n fun ω => ?_).trans (Ex_const hp n (c * c)).le
    rw [← abs_mul_abs_self (f n ω)]
    exact mul_self_le_mul_self (abs_nonneg _) (hc n ω)
  obtain ⟨_, ⟨n₀, rfl⟩, h0⟩ := exists_lt_of_lt_csSup (Set.range_nonempty en)
    (show sSup (Set.range en) - δ ^ 2 < sSup (Set.range en) by linarith [pow_pos hδ 2])
  refine ⟨n₀, fun n hn q hq T hT => ?_⟩
  have e1 : en n₀ ≤ en n := by
    have := sq n₀ n hn
    have h2 : 0 ≤ Ex p n fun ω => (f n ω - f n₀ ω) ^ 2 :=
      (Ex_const hp n 0).ge.trans (Ex_mono hp n fun ω => sq_nonneg _)
    linarith
  have e2 : en q ≤ sSup (Set.range en) := le_csSup bd ⟨q, rfl⟩
  have cy : Cyl q fun ω => |f q ω - f n ω| := fun ω ω' H => by
    simp only [(hd q).cyl ω ω' H, ((hd n).mono hq).cyl ω ω' H]
  rw [hp.cyl q T hT _ cy]
  have e3 : Ex p q (fun ω => |f q ω - f n ω|) ≤ Ex p q fun ω => δ / 2 + 1 / (2 * δ) * (f q ω - f n ω) ^ 2 := by
    refine Ex_mono hp q fun ω => ?_
    have h1 : 0 ≤ (|f q ω - f n ω| - δ) ^ 2 / (2 * δ) := by positivity
    have h2 : (|f q ω - f n ω| - δ) ^ 2 / (2 * δ) = δ / 2 + 1 / (2 * δ) * (f q ω - f n ω) ^ 2 - |f q ω - f n ω| := by
      rw [sub_sq, sq_abs]; field_simp; ring
    linarith
  refine e3.trans ?_
  rw [Ex_add, Ex_const hp, Ex_smul, sq n q hq]
  have h4 : 1 / (2 * δ) * (en q - en n) ≤ 1 / (2 * δ) * δ ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : 1 / (2 * δ) * δ ^ 2 = δ / 2 := by field_simp
  linarith

end laws

/-! ## Limits of strategies along an ultrafilter -/
section limits
variable {S K : Type} [Fintype S] [Fintype K]
variable {p : (T : ℕ) → (Fin (T + 1) → S) → ℝ}

/-- A nonprincipal ultrafilter on the natural numbers. -/
noncomputable abbrev Uf : Ultrafilter ℕ := hyperfilter ℕ

lemma ev_ge (n : ℕ) : ∀ᶠ N in (Uf : Filter ℕ), n ≤ N := by
  have h : (Uf : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  exact h (eventually_ge_atTop n)

lemma ulim {a : ℕ → ℝ} {c : ℝ} (h : ∀ N, |a N| ≤ c) : ∃ x, Tendsto a (Uf : Filter ℕ) (nhds x) := by
  have h1 : ((Uf.map a : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (-c) c) := by
    rw [le_principal_iff]
    exact Filter.Eventually.of_forall (f := (Uf : Filter ℕ)) fun N => abs_le.1 (h N)
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -c) (b := c)).ultrafilter_le_nhds (Uf.map a) h1
  exact ⟨x, hx⟩

lemma tendsto_sum {D X : Type} [Fintype D] {l : Filter X} {f : D → X → ℝ} {a : D → ℝ} (h : ∀ d, Tendsto (f d) l (nhds (a d))) :
    Tendsto (fun x => ∑ d, f d x) l (nhds (∑ d, a d)) := by
  classical
  have : ∀ s : Finset D, Tendsto (fun x => ∑ d ∈ s, f d x) l (nhds (∑ d ∈ s, a d)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert d s hd ih => simp only [Finset.sum_insert hd]; exact (h d).add ih
  exact this Finset.univ

lemma prob_abs {D : Type} [Fintype D] {f : D → ℝ} (h : IsProb f) (d : D) : |f d| ≤ 1 := by
  rw [abs_of_nonneg (h.1 d), ← h.2]
  exact Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ d)

/-- An average, over paths, of probability vectors. -/
lemma avg_prob {W D : Type} [Fintype W] [Fintype D] {κ : W → ℝ} (hκ : IsProb κ) {G : W → D → ℝ} (hG : ∀ w, IsProb (G w)) :
    IsProb fun d => ∑ w, κ w * G w d :=
  ⟨fun d => Finset.sum_nonneg fun w _ => mul_nonneg (hκ.1 w) ((hG w).1 d), by
    rw [Finset.sum_comm]; simp only [← Finset.mul_sum, (hG _).2, mul_one, hκ.2]⟩

/-- Strategies on longer and longer observations have a limit `m`, a strategy at every level `n`.  For large `n`, playing
`m n` is almost as good as playing the original strategies, against every bounded payoff that depends on finitely many states. -/
theorem limit_strategy (hp : Law p) (own : S → K) {D : Type} [Fintype D] (L : ℕ → ℕ) (hL : ∀ N, N ≤ L N)
    (σ : (N : ℕ) → (Fin (L N + 1) → K) → D → ℝ) (hσ : ∀ N x, IsProb (σ N x)) :
    ∃ m : (n : ℕ) → (Fin (n + 1) → K) → D → ℝ, (∀ n x, IsProb (m n x)) ∧ ∀ δ > 0, ∀ c : ℝ, 0 ≤ c →
      ∃ n₀, ∀ n ≥ n₀, ∀ (s : ℕ) (F : (ℕ → S) → D → ℝ), (∀ ω d, |F ω d| ≤ c) → (∀ d, Cyl s fun ω => F ω d) →
        ∀ᶠ N in (Uf : Filter ℕ), |Ex p (L N) (fun ω => ∑ d, σ N (Ob own (L N) ω) d * F ω d) -
          Ex p (L N) (fun ω => ∑ d, m n (Ob own n ω) d * F ω d)| ≤ δ := by
  classical
  choose κ κ1 κ2 using fun n N => kernel hp own n (L N)
  -- the averages of `σ N` given the first observations, and their limits
  let av : (n N : ℕ) → (Fin (n + 1) → K) → D → ℝ := fun n N x d => ∑ w, κ n N x w * σ N (Ob own (L N) (ext w)) d
  have av1 : ∀ n N x, IsProb (av n N x) := fun n N x => avg_prob (κ1 n N x) fun w => hσ N _
  choose m hm using fun n x d => ulim (a := fun N => av n N x d) fun N => prob_abs (av1 n N x) d
  have m1 : ∀ n x, IsProb (m n x) := fun n x => by
    refine ⟨fun d => ge_of_tendsto (hm n x d) (Eventually.of_forall fun N => (av1 n N x).1 d), ?_⟩
    have h := tendsto_sum fun d => hm n x d
    refine tendsto_nhds_unique h ?_
    simp only [(av1 n _ x).2]
    exact tendsto_const_nhds
  -- expectations against functions of the first observations converge
  have lim : ∀ n q d (h : (ℕ → S) → ℝ), n ≤ q → Dep own n h →
      Tendsto (fun N => Ex p (L N) fun ω => σ N (Ob own (L N) ω) d * h ω) (Uf : Filter ℕ)
        (nhds (Ex p q fun ω => m n (Ob own n ω) d * h ω)) := by
    intro n q d h hnq hh
    have h1 : Tendsto (fun N => Ex p q fun ω => av n N (Ob own n ω) d * h ω) (Uf : Filter ℕ)
        (nhds (Ex p q fun ω => m n (Ob own n ω) d * h ω)) := by
      unfold Ex
      exact tendsto_sum fun w => (((hm n _ d).mul_const _).const_mul _)
    refine h1.congr' ((ev_ge q).mono fun N hN => ?_)
    have hc : Cyl n fun ω => av n N (Ob own n ω) d * h ω :=
      (Dep.cyl ⟨fun x => av n N x d, fun _ => rfl⟩).mul hh.cyl
    change Ex p q (fun ω => av n N (Ob own n ω) d * h ω) = _
    rw [hp.cyl n q hnq _ hc, ← hp.cyl n (L N) ((hnq.trans hN).trans (hL N)) _ hc]
    exact (κ2 n N (fun ω => σ N (Ob own (L N) ω) d) h hh).symm
  have mdep : ∀ n d, Dep own n fun ω => m n (Ob own n ω) d := fun n d => ⟨fun x => m n x d, fun _ => rfl⟩
  refine ⟨m, m1, fun δ hδ c hc => ?_⟩
  -- it is enough to treat one pure action
  let k : ℝ := Fintype.card D + 1
  have k0 : 0 < k := by positivity
  let ε := δ / k / (c + 3)
  have ε0 : 0 < ε := by positivity
  choose n₁ hn₁ using fun d => settle hp (own := own) (f := fun n ω => m n (Ob own n ω) d) (c := 1)
    (fun n ω => prob_abs (m1 n _) d) (fun n => mdep n d)
    (fun n q hnq h hh => tendsto_nhds_unique (lim q q d h le_rfl (hh.mono hnq)) (lim n q d h hnq hh)) ε0
  refine ⟨Finset.univ.sup n₁, fun n hn s F hF hs => ?_⟩
  have one : ∀ d, ∀ᶠ N in (Uf : Filter ℕ), |Ex p (L N) (fun ω => σ N (Ob own (L N) ω) d * F ω d) -
      Ex p (L N) (fun ω => m n (Ob own n ω) d * F ω d)| ≤ δ / k := by
    intro d
    -- the martingale of the payoff
    choose lam lam1 lam2 using fun j => kernel hp own j (max j s)
    let f : ℕ → (ℕ → S) → ℝ := fun j ω => ∑ w, lam j (Ob own j ω) w * F (ext w) d
    have fd : ∀ j, Dep own j (f j) := fun j => ⟨fun x => ∑ w, lam j x w * F (ext w) d, fun _ => rfl⟩
    have fc : ∀ j ω, |f j ω| ≤ c := fun j ω => Permanent.avg_abs (lam1 j _) fun w => hF _ _
    have fE : ∀ j T, j ≤ T → s ≤ T → ∀ h, Dep own j h → Ex p T (fun ω => F ω d * h ω) = Ex p T fun ω => f j ω * h ω := by
      intro j T hj hT h hh
      have c1 : Cyl (max j s) fun ω => F ω d * h ω :=
        ((hs d).mono (le_max_right _ _)).mul (hh.cyl.mono (le_max_left _ _))
      have c2 : Cyl (max j s) fun ω => f j ω * h ω := ((fd j).cyl.mul hh.cyl).mono (le_max_left _ _)
      rw [hp.cyl _ T (max_le hj hT) _ c1, hp.cyl _ T (max_le hj hT) _ c2]
      exact lam2 j (fun ω => F ω d) h hh
    obtain ⟨q₀, hq₀⟩ := settle hp (own := own) (f := f) fc fd (fun i q hiq h hh => by
      have c1 : Cyl q fun ω => f q ω * h ω := (fd q).cyl.mul (hh.cyl.mono hiq)
      have c2 : Cyl q fun ω => f i ω * h ω := ((fd i).cyl.mul hh.cyl).mono hiq
      rw [← hp.cyl q (max q s) (le_max_left _ _) _ c1, ← hp.cyl q (max q s) (le_max_left _ _) _ c2,
        ← fE q _ (le_max_left _ _) (le_max_right _ _) h (hh.mono hiq),
        ← fE i _ (hiq.trans (le_max_left _ _)) (le_max_right _ _) h hh]) ε0
    let q := max q₀ n
    have hqn : n ≤ q := le_max_right _ _
    have near := (Metric.tendsto_nhds.1 (lim q q d (f q) le_rfl (fd q))) ε ε0
    filter_upwards [near, ev_ge (max q s)] with N h1 hN
    have hT := hN.trans (hL N)
    have hq : q ≤ L N := (le_max_left _ _).trans hT
    have hs' : s ≤ L N := (le_max_right _ _).trans hT
    rw [Real.dist_eq] at h1
    have sd : Dep own (L N) fun ω => σ N (Ob own (L N) ω) d := ⟨fun x => σ N x d, fun _ => rfl⟩
    -- `F` against its average, for the original strategy
    have a1 : |Ex p (L N) (fun ω => σ N (Ob own (L N) ω) d * F ω d) -
        Ex p (L N) (fun ω => σ N (Ob own (L N) ω) d * f q ω)| ≤ ε := by
      have e1 := fE (L N) (L N) le_rfl hs' _ sd
      have e2 : Ex p (L N) (fun ω => σ N (Ob own (L N) ω) d * F ω d) =
          Ex p (L N) fun ω => f (L N) ω * σ N (Ob own (L N) ω) d := by
        rw [← e1]; congr 1; funext ω; ring
      rw [e2, ← Ex_sub]
      refine (Ex_abs hp _ _).trans ((Ex_mono hp _ fun ω => ?_).trans (hq₀ q (le_max_left _ _) (L N) hq (L N) le_rfl))
      have : f (L N) ω * σ N (Ob own (L N) ω) d - σ N (Ob own (L N) ω) d * f q ω =
          (f (L N) ω - f q ω) * σ N (Ob own (L N) ω) d := by ring
      rw [this, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (prob_abs (hσ N _) d)
    -- the limit strategy at level `q` against level `n`
    have a2 : |Ex p q (fun ω => m q (Ob own q ω) d * f q ω) - Ex p q (fun ω => m n (Ob own n ω) d * f q ω)| ≤ c * ε := by
      rw [← Ex_sub]
      have h2 := hn₁ d n ((Finset.le_sup (Finset.mem_univ d)).trans hn) q hqn q le_rfl
      refine (Ex_abs hp _ _).trans ?_
      refine le_trans (Ex_mono hp _ fun ω => ?_) ((Ex_smul q c _).le.trans (mul_le_mul_of_nonneg_left h2 hc))
      rw [← sub_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (fc q ω) (abs_nonneg _)
    -- back to `F`
    have a3 : Ex p (L N) (fun ω => m n (Ob own n ω) d * F ω d) = Ex p q (fun ω => m n (Ob own n ω) d * f q ω) := by
      have e1 := fE q (L N) hq hs' _ ((mdep n d).mono hqn)
      have c1 : Cyl q fun ω => m n (Ob own n ω) d * f q ω := ((mdep n d).cyl.mono hqn).mul (fd q).cyl
      rw [← hp.cyl q (L N) hq _ c1]
      calc _ = Ex p (L N) (fun ω => F ω d * m n (Ob own n ω) d) := by congr 1; funext ω; ring
        _ = _ := e1
        _ = _ := by congr 1; funext ω; ring
    rw [a3]
    have e4 : ε * (c + 3) = δ / k := by simp only [ε]; field_simp
    rw [abs_le] at a1 a2 ⊢
    have h1' := abs_lt.1 h1
    constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, h1'.1, h1'.2]
  filter_upwards [eventually_all.2 one] with N hN
  have e5 : Ex p (L N) (fun ω => ∑ d, σ N (Ob own (L N) ω) d * F ω d) - Ex p (L N) (fun ω => ∑ d, m n (Ob own n ω) d * F ω d) =
      ∑ d, (Ex p (L N) (fun ω => σ N (Ob own (L N) ω) d * F ω d) - Ex p (L N) (fun ω => m n (Ob own n ω) d * F ω d)) := by
    rw [Ex_sum, Ex_sum, Finset.sum_sub_distrib]
  rw [e5]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ => hN d).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : k * (δ / k) = δ := by field_simp
  have h6 : 0 < δ / k := by positivity
  simp only [k] at this ⊢
  nlinarith

/-- **Long private histories are worth no more than some finite part of them, for both players at once.** -/
theorem truncate (hp : Law p) {K' : Type} [Fintype K'] (own : S → K) (own' : S → K') {D D' : Type} [Fintype D] [Fintype D']
    {M : (ℕ → S) → D → D' → ℝ} {c : ℝ} (hM : ∀ ω d d', |M ω d d'| ≤ c) (c0 : 0 ≤ c) {r : ℕ}
    (hr : ∀ d d', Cyl r fun ω => M ω d d') {ε : ℝ} (hε : 0 < ε) :
    ∃ n, r ≤ n ∧ ∀ T ≥ n, ∀ (σ : (Fin (T + 1) → K) → D → ℝ) (τ : (Fin (T + 1) → K') → D' → ℝ),
      (∀ x, IsProb (σ x)) → (∀ y, IsProb (τ y)) → ∃ (σ' : (Fin (n + 1) → K) → D → ℝ) (τ' : (Fin (n + 1) → K') → D' → ℝ),
        (∀ x, IsProb (σ' x)) ∧ (∀ y, IsProb (τ' y)) ∧
        Ex p T (fun ω => ∑ d, σ (Ob own T ω) d * ∑ d', τ' (Ob own' n ω) d' * M ω d d') ≤
          Ex p T (fun ω => ∑ d', τ (Ob own' T ω) d' * ∑ d, σ' (Ob own n ω) d * M ω d d') + ε := by
  by_contra H
  push Not at H
  choose L hL σ τ hσ hτ h using fun N => H (max r N) (le_max_left _ _)
  have hL' : ∀ N, N ≤ L N := fun N => (le_max_right _ _).trans (hL N)
  obtain ⟨m, m1, m2⟩ := limit_strategy hp own L hL' σ hσ
  obtain ⟨m', m1', m2'⟩ := limit_strategy hp own' L hL' τ hτ
  obtain ⟨n1, h1⟩ := m2 (ε / 2) (by linarith) c c0
  obtain ⟨n2, h2⟩ := m2' (ε / 2) (by linarith) c c0
  let n := max n1 n2
  have e1 := h1 n (le_max_left _ _) (max n r) (fun ω d => ∑ d', m' n (Ob own' n ω) d' * M ω d d')
    (fun ω d => Permanent.avg_abs (m1' n _) fun d' => hM ω d d')
    (fun d => Cyl.sum fun d' => ((Dep.cyl (own := own') ⟨fun x => m' n x d', fun _ => rfl⟩).mono (le_max_left _ _)).mul
      ((hr d d').mono (le_max_right _ _)))
  have e2 := h2 n (le_max_right _ _) (max n r) (fun ω d' => ∑ d, m n (Ob own n ω) d * M ω d d')
    (fun ω d' => Permanent.avg_abs (m1 n _) fun d => hM ω d d')
    (fun d' => Cyl.sum fun d => ((Dep.cyl (own := own) ⟨fun x => m n x d, fun _ => rfl⟩).mono (le_max_left _ _)).mul
      ((hr d d').mono (le_max_right _ _)))
  obtain ⟨N, a1, a2, a3⟩ := (e1.and (e2.and (ev_ge n))).exists
  have hN : n ≤ max r N := a3.trans (le_max_right _ _)
  have := h N (fun x => m n fun i => x ⟨i.val, by omega⟩) (fun y => m' n fun i => y ⟨i.val, by omega⟩)
    (fun x => m1 n _) (fun y => m1' n _)
  have e3 : Ex p (L N) (fun ω => ∑ d, m n (Ob own n ω) d * ∑ d', m' n (Ob own' n ω) d' * M ω d d') =
      Ex p (L N) (fun ω => ∑ d', m' n (Ob own' n ω) d' * ∑ d, m n (Ob own n ω) d * M ω d d') := by
    congr 1; funext ω
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have b1 := abs_le.1 a1
  have b2 := abs_le.1 a2
  change Ex p (L N) (fun ω => ∑ d', τ N (Ob own' (L N) ω) d' * ∑ d, m n (Ob own n ω) d * M ω d d') + ε <
    Ex p (L N) (fun ω => ∑ d, σ N (Ob own (L N) ω) d * ∑ d', m' n (Ob own' n ω) d' * M ω d d') at this
  linarith [b1.1, b1.2, b2.1, b2.2]

end limits

/-! ## Truncation of histories -/
section plans
open Permanent
variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]

lemma EE_mix1 {T : ℕ} (ρ : A → ℝ) {σ : LS A I J I T} {D : Type} [Fintype D] {μ : D → ℝ} {q : D → LS A I J I T}
    (h : ∀ z : Fin T → A × (I × J), ∏ t, σ t (sg z t) (ac z t) (z t).2.1 = ∑ k, μ k * ∏ t, q k t (sg z t) (ac z t) (z t).2.1)
    (τ : LS A I J J T) (Φ : (Fin T → A × (I × J)) → ℝ) : EE ρ σ τ Φ = ∑ k, μ k * EE ρ (q k) τ Φ := by
  simp only [EE, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Finset.prod_mul_distrib, h z, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma EE_mix2 {T : ℕ} (ρ : A → ℝ) {τ : LS A I J J T} {D : Type} [Fintype D] {μ : D → ℝ} {q : D → LS A I J J T}
    (h : ∀ z : Fin T → A × (I × J), ∏ t, τ t (sg z t) (ac z t) (z t).2.2 = ∑ k, μ k * ∏ t, q k t (sg z t) (ac z t) (z t).2.2)
    (σ : LS A I J I T) (Φ : (Fin T → A × (I × J)) → ℝ) : EE ρ σ τ Φ = ∑ k, μ k * EE ρ σ (q k) Φ := by
  simp only [EE, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Finset.prod_mul_distrib, h z, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma EE_mono {T : ℕ} {ρ : A → ℝ} (hρ : IsProb ρ) {σ : LS A I J I T} {τ : LS A I J J T} (hσ : IsLS σ) (hτ : IsLS τ)
    {Φ Ψ : (Fin T → A × (I × J)) → ℝ} (h : ∀ z, Φ z ≤ Ψ z) : EE ρ σ τ Φ ≤ EE ρ σ τ Ψ :=
  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (Finset.prod_nonneg fun t _ =>
    mul_nonneg (hρ.1 _) (mul_nonneg ((hσ _ _ _).1 _) ((hτ _ _ _).1 _)))

lemma EE_abs {T : ℕ} {ρ : A → ℝ} (hρ : IsProb ρ) {σ : LS A I J I T} {τ : LS A I J J T} (hσ : IsLS σ) (hτ : IsLS τ)
    {Φ : (Fin T → A × (I × J)) → ℝ} {c : ℝ} (h : ∀ z, |Φ z| ≤ c) : |EE ρ σ τ Φ| ≤ c :=
  abs_le.2 ⟨(EE_const hρ (-c) σ τ hσ hτ).ge.trans (EE_mono hρ hσ hτ fun z => (abs_le.1 (h z)).1),
    (EE_mono hρ hσ hτ fun z => (abs_le.1 (h z)).2).trans (EE_const hρ c σ τ hσ hτ).le⟩

variable {S K K' : Type} [Fintype S] [Fintype K] [Fintype K'] {p : (T : ℕ) → (Fin (T + 1) → S) → ℝ}

/-- `truncate` for repeated games with `m` stages in which the types are long private histories. -/
theorem truncate_game (hp : Law p) (own : S → K) (own' : S → K') {ρ : A → ℝ} (hρ : IsProb ρ) {m : ℕ}
    {Φ : (ℕ → S) → (Fin m → A × (I × J)) → ℝ} {c : ℝ} (c0 : 0 ≤ c) (hΦ : ∀ ω z, |Φ ω z| ≤ c) {r : ℕ}
    (hr : ∀ ω ω', (∀ i ≤ r, ω i = ω' i) → Φ ω = Φ ω') {ε : ℝ} (hε : 0 < ε) :
    ∃ n, r ≤ n ∧ ∀ T ≥ n, ∀ (σ : (Fin (T + 1) → K) → LS A I J I m) (τ : (Fin (T + 1) → K') → LS A I J J m),
      (∀ x, IsLS (σ x)) → (∀ y, IsLS (τ y)) → ∃ (σ' : (Fin (n + 1) → K) → LS A I J I m) (τ' : (Fin (n + 1) → K') → LS A I J J m),
        (∀ x, IsLS (σ' x)) ∧ (∀ y, IsLS (τ' y)) ∧
        Ex p T (fun ω => EE ρ (σ (Ob own T ω)) (τ' (Ob own' n ω)) (Φ ω)) ≤
          Ex p T (fun ω => EE ρ (σ' (Ob own n ω)) (τ (Ob own' T ω)) (Φ ω)) + ε := by
  classical
  obtain ⟨n, hn, H⟩ := truncate hp own own' (D := Info A I J m → I) (D' := Info A I J m → J)
    (M := fun ω d d' => EE ρ (pr (cur d)) (pr (cur d')) (Φ ω))
    (fun ω d d' => EE_abs hρ (pr_isLS _) (pr_isLS _) (hΦ ω)) c0 (r := r)
    (fun d d' ω ω' h => by simp only [hr ω ω' h]) hε
  refine ⟨n, hn, fun T hT σ τ hσ hτ => ?_⟩
  choose μ μ1 μ2 using fun x => mixture (Prod.fst : I × J → I) (hσ x)
  choose ν ν1 ν2 using fun y => mixture (Prod.snd : I × J → J) (hτ y)
  obtain ⟨σ₁, τ₁, a1, a2, a3⟩ := H T hT μ ν μ1 ν1
  choose σ' s1 s2 using fun x => kuhn (A := A) (Prod.fst : I × J → I) (σ₁ x) (a1 x) cur
  choose τ' t1 t2 using fun y => kuhn (A := A) (Prod.snd : I × J → J) (τ₁ y) (a2 y) cur
  refine ⟨σ', τ', s1, t1, ?_⟩
  have e1 : ∀ ω, EE ρ (σ (Ob own T ω)) (τ' (Ob own' n ω)) (Φ ω) =
      ∑ d, μ (Ob own T ω) d * ∑ d', τ₁ (Ob own' n ω) d' * EE ρ (pr (cur d)) (pr (cur d')) (Φ ω) := fun ω => by
    rw [EE_mix1 ρ (μ2 _)]
    exact Finset.sum_congr rfl fun d _ => by rw [EE_mix2 ρ (t2 _)]
  have e2 : ∀ ω, EE ρ (σ' (Ob own n ω)) (τ (Ob own' T ω)) (Φ ω) =
      ∑ d', ν (Ob own' T ω) d' * ∑ d, σ₁ (Ob own n ω) d * EE ρ (pr (cur d)) (pr (cur d')) (Φ ω) := fun ω => by
    rw [EE_mix2 ρ (ν2 _)]
    exact Finset.sum_congr rfl fun d _ => by rw [EE_mix1 ρ (s2 _)]
  simp only [e1, e2]
  exact a3

end plans

/-! ## The law of the chain; it settles in a recurrence class -/
section chain
variable {S : Type} [Fintype S]

/-- The law of the first `T + 1` states. -/
noncomputable def cl (π : S → ℝ) (P : S → S → ℝ) (T : ℕ) (w : Fin (T + 1) → S) : ℝ :=
  π (w 0) * ∏ t : Fin T, P (w t.castSucc) (w t.succ)

lemma cl_snoc (π : S → ℝ) (P : S → S → ℝ) {T : ℕ} (w : Fin (T + 1) → S) (s : S) :
    cl π P (T + 1) (Fin.snoc (α := fun _ => S) w s) = cl π P T w * P (w (Fin.last T)) s := by
  have h0 : (Fin.snoc (α := fun _ => S) w s : Fin (T + 2) → S) 0 = w 0 := Fin.snoc_castSucc (α := fun _ => S) s w 0
  have h1 : ∀ t : Fin T, (Fin.snoc (α := fun _ => S) w s : Fin (T + 2) → S) t.castSucc.succ = w t.succ := fun t => by
    rw [Fin.succ_castSucc]; exact Fin.snoc_castSucc (α := fun _ => S) s w t.succ
  unfold cl
  rw [Fin.prod_univ_castSucc, h0]
  simp only [Fin.snoc_castSucc, h1, Fin.succ_last, Fin.snoc_last]
  ring

lemma ext_snoc {T : ℕ} (w : Fin (T + 1) → S) (s : S) {i : ℕ} (h : i ≤ T) :
    ext (Fin.snoc (α := fun _ => S) w s : Fin (T + 2) → S) i = ext w i := by
  have : (⟨min i (T + 1), by omega⟩ : Fin (T + 2)) = (⟨min i T, by omega⟩ : Fin (T + 1)).castSucc := by
    apply Fin.ext; simp; omega
  unfold ext
  rw [this, Fin.snoc_castSucc]

lemma ext_snoc_last {T : ℕ} (w : Fin (T + 1) → S) (s : S) :
    ext (Fin.snoc (α := fun _ => S) w s : Fin (T + 2) → S) (T + 1) = s := by
  have : (⟨min (T + 1) (T + 1), by omega⟩ : Fin (T + 2)) = Fin.last (T + 1) := by
    apply Fin.ext; simp
  unfold ext
  rw [this, Fin.snoc_last]

lemma cl_law {π : S → ℝ} {P : S → S → ℝ} (hπ : IsProb π) (hP : ∀ z, IsProb (P z)) : Law (cl π P) := by
  have cy : ∀ n T, n ≤ T → ∀ F, Cyl n F → Ex (cl π P) T F = Ex (cl π P) n F := by
    intro n T h F hF
    induction T, h using Nat.le_induction with
    | base => rfl
    | succ T h ih =>
      rw [← ih]
      unfold Ex
      rw [Permanent.sum_snoc]
      refine Finset.sum_congr rfl fun w _ => ?_
      have : ∀ s, F (ext (Fin.snoc (α := fun _ => S) w s : Fin (T + 2) → S)) = F (ext w) := fun s =>
        hF _ _ fun i hi => ext_snoc w s (hi.trans h)
      simp only [cl_snoc, this]
      rw [← Finset.sum_mul, ← Finset.mul_sum, (hP _).2, mul_one]
  refine ⟨fun T => ⟨fun w => mul_nonneg (hπ.1 _) (Finset.prod_nonneg fun t _ => (hP _).1 _), ?_⟩, cy⟩
  have h1 := cy 0 T (Nat.zero_le _) (fun _ => 1) fun _ _ _ => rfl
  simp only [Ex, mul_one] at h1
  rw [h1, ← hπ.2]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun w => ?_
  simp [cl]

/-- One step backwards. -/
noncomputable def bs (P : S → S → ℝ) (f : S → ℝ) (z : S) : ℝ := ∑ w, P z w * f w

lemma Ex_state {π : S → ℝ} {P : S → S → ℝ} : ∀ (r : ℕ) (f : S → ℝ),
    Ex (cl π P) r (fun ω => f (ω r)) = ∑ z, π z * ((bs P)^[r] f) z
  | 0, f => by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ _ fun w => ?_
    simp only [cl, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rfl
  | r + 1, f => by
    rw [Function.iterate_succ_apply, ← Ex_state r (bs P f)]
    unfold Ex
    rw [Permanent.sum_snoc]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [cl_snoc, ext_snoc_last, bs, Finset.mul_sum]
    have : ext w r = w (Fin.last r) := congrArg w (Fin.ext (by simp))
    rw [this]
    exact Finset.sum_congr rfl fun s _ => by ring

lemma Recurrent.step {P : S → S → ℝ} {z w : S} (h : Recurrent P z) (hw : Reach P z w) : Recurrent P w :=
  fun v hv => (h v (hw.trans hv)).trans hw

/-- From every state of a finite chain a recurrent one can be reached. -/
lemma reach_recurrent (P : S → S → ℝ) (z : S) : ∃ w, Reach P z w ∧ Recurrent P w := by
  classical
  obtain ⟨w, hw, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun w => Reach P z w)
    (fun w => (Finset.univ.filter fun v => Reach P w v).card) ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hm
  refine ⟨w, hw, fun v hv => ?_⟩
  by_contra hn
  refine absurd (hm v (hw.trans hv)) (not_le.2 (Finset.card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hv.trans hx
  · have := h (Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact hn this

open Classical in
/-- `1` on the transient states. -/
noncomputable def bad (P : S → S → ℝ) (z : S) : ℝ := if Recurrent P z then 0 else 1

lemma bad_mem (P : S → S → ℝ) (z : S) : 0 ≤ bad P z ∧ bad P z ≤ 1 := by unfold bad; split_ifs <;> norm_num

/-- The chain leaves the transient states. -/
lemma transient_small {π : S → ℝ} {P : S → S → ℝ} (hP : ∀ z, IsProb (P z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, Ex (cl π P) r (fun ω => bad P (ω r)) ≤ ε := by
  let u : ℕ → S → ℝ := fun r => (bs P)^[r] (bad P)
  have us : ∀ r, u (r + 1) = bs P (u r) := fun r => Function.iterate_succ_apply' _ _ _
  have mono : ∀ f f' : S → ℝ, (∀ z, f z ≤ f' z) → ∀ z, bs P f z ≤ bs P f' z := fun f f' h z =>
    Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) ((hP z).1 w)
  have u0 : ∀ r z, 0 ≤ u r z := by
    intro r
    induction r with
    | zero => exact fun z => (bad_mem P z).1
    | succ r ih => rw [us]; exact fun z => Finset.sum_nonneg fun w _ => mul_nonneg ((hP z).1 w) (ih w)
  have d1 : ∀ z, u 1 z ≤ u 0 z := by
    intro z
    change bs P (bad P) z ≤ bad P z
    by_cases hz : Recurrent P z
    · have : bs P (bad P) z = 0 := Finset.sum_eq_zero fun w _ => by
        rcases ((hP z).1 w).eq_or_lt with h | h
        · rw [← h, zero_mul]
        · rw [bad, if_pos (hz.step (Relation.ReflTransGen.single h)), mul_zero]
      rw [this]; exact (bad_mem P z).1
    · rw [show bad P z = 1 by rw [bad, if_neg hz]]
      exact Permanent.avg_le (hP z) fun w => (bad_mem P w).2
  have dec : ∀ r z, u (r + 1) z ≤ u r z := by
    intro r
    induction r with
    | zero => exact d1
    | succ r ih => rw [us (r + 1), us r]; exact mono _ _ (by rw [← us]; exact ih)
  have conv : ∀ z, ∃ l, Tendsto (fun r => u r z) atTop (nhds l) := fun z =>
    ⟨_, tendsto_atTop_ciInf (antitone_nat_of_succ_le fun r => dec r z) ⟨0, by rintro _ ⟨r, rfl⟩; exact u0 r z⟩⟩
  choose l hl using conv
  have harm : ∀ z, l z = bs P l z := fun z => by
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hl z)) ?_
    simp only [us, bs]
    exact tendsto_sum fun w => (hl w).const_mul _
  have lrec : ∀ z, Recurrent P z → l z = 0 := fun z hz => by
    have h1 : l z ≤ u 0 z := le_of_tendsto' (hl z) fun r => by
      induction r with
      | zero => exact le_rfl
      | succ r ih => exact (dec r z).trans ih
    have h2 : u 0 z = 0 := if_pos hz
    exact le_antisymm (h1.trans h2.le) (ge_of_tendsto' (hl z) fun r => u0 r z)
  have lz : ∀ z, l z ≤ 0 := by
    intro z
    obtain ⟨y, -, hy⟩ := Finset.exists_max_image Finset.univ l ⟨z, Finset.mem_univ z⟩
    have up : ∀ w, Reach P y w → l w = l y := by
      intro w hw
      induction hw with
      | refl => rfl
      | @tail v w _ hs ih =>
        by_contra hne
        have hlt : l w < l y := lt_of_le_of_ne (hy w (Finset.mem_univ w)) hne
        have h3 : bs P l v < ∑ x, P v x * l y := Finset.sum_lt_sum
          (fun x _ => mul_le_mul_of_nonneg_left (hy x (Finset.mem_univ x)) ((hP v).1 x))
          ⟨w, Finset.mem_univ w, mul_lt_mul_of_pos_left hlt hs⟩
        rw [← Finset.sum_mul, (hP v).2, one_mul, ← harm, ih] at h3
        exact lt_irrefl _ h3
    obtain ⟨w, h1, h2⟩ := reach_recurrent P y
    rw [← lrec w h2, up w h1]
    exact hy z (Finset.mem_univ z)
  have l0 : ∀ z, l z = 0 := fun z => le_antisymm (lz z) (ge_of_tendsto' (hl z) fun r => u0 r z)
  have fin : Tendsto (fun r => ∑ z, π z * u r z) atTop (nhds (∑ z, π z * l z)) :=
    tendsto_sum fun z => (hl z).const_mul _
  simp only [l0, mul_zero, Finset.sum_const_zero] at fin
  obtain ⟨r, hr⟩ := (fin.eventually (gt_mem_nhds hε)).exists
  exact ⟨r, by rw [Ex_state]; exact hr.le⟩

/-- Along a possible path every later state is reachable. -/
lemma path_reach {π : S → ℝ} {P : S → S → ℝ} (hP : ∀ z, IsProb (P z)) {T : ℕ} {w : Fin (T + 1) → S} (hw : cl π P T w ≠ 0)
    {r t : ℕ} (hrt : r ≤ t) (ht : t ≤ T) : Reach P (ext w r) (ext w t) := by
  induction t, hrt using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ t hrt ih =>
    refine (ih (by omega)).tail ?_
    have h1 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hw) ⟨t, by omega⟩ (Finset.mem_univ _)
    have h2 : ext w t = w (⟨t, by omega⟩ : Fin T).castSucc := congrArg w (Fin.ext (by simp; omega))
    have h3 : ext w (t + 1) = w (⟨t, by omega⟩ : Fin T).succ := congrArg w (Fin.ext (by simp; omega))
    rw [h2, h3]
    exact lt_of_le_of_ne ((hP _).1 _) (Ne.symm h1)

end chain

/-! ## Waiting until the chain has settled -/
section waiting
open Permanent
variable {I J : Type} [Fintype I] [Fintype J]

/-- There is one public signal, which says nothing. -/
noncomputable def onep : Unit → ℝ := fun _ => 1

lemma onep_prob : IsProb onep := ⟨fun _ => zero_le_one, by simp [onep]⟩

/-- Play `i₀` for `n` stages, then `σ`. -/
noncomputable def wt0 [DecidableEq I] (i₀ : I) {m : ℕ} (σ : LS Unit I J I (m + 1)) : (n : ℕ) → LS Unit I J I (m + n + 1)
  | 0 => σ
  | n + 1 => Fin.cons (α := fun t : Fin (m + n + 1 + 1) => (Fin (t.val + 1) → Unit) → (Fin t.val → I × J) → I → ℝ)
      (fun _ _ => Pi.single i₀ 1) (fun t s h => wt0 i₀ σ n t
        (fun r => s ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩) (fun r => h ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩))

lemma wt0_isLS [DecidableEq I] (i₀ : I) {m : ℕ} {σ : LS Unit I J I (m + 1)} (hσ : IsLS σ) : ∀ n, IsLS (wt0 i₀ σ n)
  | 0 => hσ
  | n + 1 => fun t => by
    refine Fin.cases (fun s h => single_prob i₀) (fun t s h => ?_) t
    exact wt0_isLS i₀ hσ n t _ _

lemma wt0_lt [DecidableEq I] (i₀ : I) {m : ℕ} (σ σ' : LS Unit I J I (m + 1)) : ∀ (n : ℕ) (t : Fin (m + n + 1)), t.val < n →
    ∀ s h, wt0 i₀ σ n t s h = wt0 i₀ σ' n t s h
  | 0, _, ht => absurd ht (Nat.not_lt_zero _)
  | n + 1, t, ht => by
    revert ht
    refine Fin.cases (fun _ s h => rfl) (fun t ht s h => ?_) t
    exact wt0_lt i₀ σ σ' n t (by simpa using ht) _ _

/-- The play after the first `n` stages. -/
def dr {C : Type} {m : ℕ} (n : ℕ) (z : Fin (m + n + 1) → C) : Fin (m + 1) → C := fun t => z ⟨t.val + n, by omega⟩

/-- Player 2's play while Player 1 waits is worth no more than one of its continuations. -/
lemma wait_reply [DecidableEq I] (i₀ : I) {W : Type} [Fintype W] (q : W → ℝ) {m : ℕ} (σ : W → LS Unit I J I (m + 1))
    (Ψ : W → (Fin (m + 1) → Unit × (I × J)) → ℝ) : ∀ (n : ℕ) (τ : LS Unit I J J (m + n + 1)), IsLS τ →
      ∃ τ' : LS Unit I J J (m + 1), IsLS τ' ∧
        ∑ w, q w * EE onep (σ w) τ' (Ψ w) ≤ ∑ w, q w * EE onep (wt0 i₀ (σ w) n) τ fun z => Ψ w (dr n z)
  | 0, τ, hτ => ⟨τ, hτ, le_rfl⟩
  | n + 1, τ, hτ => by
    choose ζ z1 z2 using fun j => wait_reply i₀ q σ Ψ n (sh τ ((), (i₀, j))) (hτ.sh _)
    have hp : IsProb (fst τ ()) := hτ _ _ _
    have hJ : Nonempty J := by
      by_contra h
      rw [not_nonempty_iff] at h
      simpa using hp.2
    obtain ⟨j, hj⟩ := Finite.exists_min fun j => ∑ w, q w * EE onep (σ w) (ζ j) (Ψ w)
    refine ⟨ζ j, z1 j, ?_⟩
    have e : ∀ w, EE onep (wt0 i₀ (σ w) (n + 1)) τ (fun z => Ψ w (dr (n + 1) z)) =
        ∑ j, fst τ () j * EE onep (wt0 i₀ (σ w) n) (sh τ ((), (i₀, j))) fun z => Ψ w (dr n z) := by
      intro w
      refine (EE_succ (T := m + n + 1) onep (wt0 i₀ (σ w) (n + 1)) τ _).trans ?_
      have f1 : fst (wt0 i₀ (σ w) (n + 1)) () = Pi.single i₀ 1 := rfl
      simp only [Fintype.sum_unique, onep, one_mul, PUnit.default_eq_unit]
      rw [Finset.sum_eq_single i₀]
      · rw [f1, Pi.single_eq_same, one_mul]; rfl
      · intro i _ hi; rw [f1, Pi.single_eq_of_ne hi, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ j, ∑ w, q w * (fst τ () j * EE onep (wt0 i₀ (σ w) n) (sh τ ((), (i₀, j))) fun z => Ψ w (dr n z)) =
        fst τ () j * ∑ w, q w * EE onep (wt0 i₀ (σ w) n) (sh τ ((), (i₀, j))) fun z => Ψ w (dr n z) := fun j => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    simp only [e2]
    exact le_avg hp fun j' => (hj j').trans (z2 j')

lemma sum_dr {m : ℕ} : ∀ (n : ℕ) (a : Fin (m + n + 1) → ℝ), (∀ t, |a t| ≤ 1) →
    ∑ t : Fin (m + 1), a ⟨t.val + n, by omega⟩ ≤ ∑ t, a t + n
  | 0, a, _ => by simp
  | n + 1, a, ha => by
    have h1 := sum_dr n (fun t => a t.succ) fun t => ha _
    have h2 : ∑ t, a t = a 0 + ∑ t : Fin (m + n + 1), a t.succ := Fin.sum_univ_succ a
    have h3 := (abs_le.1 (ha 0)).1
    rw [h2]
    push_cast
    refine le_trans (le_of_eq ?_) (h1.trans (by linarith))
    rfl

variable {S K L : Type} [Fintype S] [Fintype K] [Fintype L] {p : (T : ℕ) → (Fin (T + 1) → S) → ℝ}

/-- A strategy of the chain game along a path. -/
def rd {B : Type} (own : S → K) {T : ℕ} (σ : LS K I J B T) (ω : ℕ → S) : LS Unit I J B T := fun t _ h => σ t (Ob own t.val ω) h

/-- Total payoff of a play for one payoff table. -/
def tt (g : I → J → ℝ) {T : ℕ} (z : Fin T → Unit × (I × J)) : ℝ := ∑ t, g (z t).2.1 (z t).2.2

/-- Expected total payoff over `T + 1` stages, when Player 1 observes `own₁` and Player 2 observes `own₂`. -/
noncomputable def CP (p : (T : ℕ) → (Fin (T + 1) → S) → ℝ) (own₁ : S → K) (own₂ : S → L) (G : S → I → J → ℝ) {T : ℕ}
    (σ : LS K I J I (T + 1)) (τ : LS L I J J (T + 1)) : ℝ :=
  Ex p T fun ω => EE onep (rd own₁ σ ω) (rd own₂ τ ω) fun z => ∑ t, G (ω t.val) (z t).2.1 (z t).2.2

lemma tt_abs {g : I → J → ℝ} (hg : ∀ i j, |g i j| ≤ 1) {T : ℕ} (z : Fin T → Unit × (I × J)) : |tt g z| ≤ T := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => hg _ _).trans ?_)
  simp

/-- What Player 1 secures with the first `n + 1` observations against a fully informed opponent, when the payoff table is the one of
the state at stage `r ≤ n`, is secured in the chain game up to the waiting time and the paths that have not settled. -/
theorem wait_bound [DecidableEq I] [Nonempty I] (hp : Law p) (own₁ : S → K) (own₂ : S → L) {G : S → I → J → ℝ}
    (hG : ∀ z i j, |G z i j| ≤ 1) {b : S → ℝ} {r m n : ℕ} (hr : r ≤ n)
    (hset : ∀ w, p (m + n) w ≠ 0 → ∀ t, r ≤ t → t ≤ m + n → ∀ i j, G (ext w r) i j ≤ G (ext w t) i j + 2 * b (ext w r))
    (σ : (Fin (n + 1) → K) → LS Unit I J I (m + 1)) (hσ : ∀ x, IsLS (σ x)) {c : ℝ}
    (H : ∀ τ : (Fin (m + n + 1) → L) → LS Unit I J J (m + 1), (∀ y, IsLS (τ y)) →
      c ≤ Ex p (m + n) fun ω => EE onep (σ (Ob own₁ n ω)) (τ (Ob own₂ (m + n) ω)) (tt (G (ω r)))) :
    ∃ σc : LS K I J I (m + n + 1), IsLS σc ∧ ∀ τc : LS L I J J (m + n + 1), IsLS τc →
      c - n - 2 * (m + 1) * Ex p (m + n) (fun ω => b (ω r)) ≤ CP p own₁ own₂ G (T := m + n) σc τc := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let σc : LS K I J I (m + n + 1) := fun t hk h =>
    wt0 i₀ (σ fun s => hk ⟨min s.val t.val, by omega⟩) n t (fun _ => ()) h
  have rdσ : ∀ ω, rd own₁ σc ω = wt0 i₀ (σ (Ob own₁ n ω)) n := by
    intro ω
    funext t s h
    by_cases ht : t.val < n
    · exact wt0_lt i₀ _ _ n t ht _ _
    · have : (fun s : Fin (n + 1) => Ob own₁ t.val ω ⟨min s.val t.val, by omega⟩) = Ob own₁ n ω := by
        funext s
        have : min s.val t.val = s.val := by omega
        simp only [Ob, this]
      change wt0 i₀ (σ fun s : Fin (n + 1) => Ob own₁ t.val ω ⟨min s.val t.val, by omega⟩) n t (fun _ => ()) h = _
      rw [this]
  refine ⟨σc, fun t hk h => wt0_isLS i₀ (hσ _) n t _ _, fun τc hτc => ?_⟩
  -- the reply type by type
  choose ζ z1 z2 using fun y : Fin (m + n + 1) → L => wait_reply i₀
    (fun w : Fin (m + n + 1) → S => if Ob own₂ (m + n) (ext w) = y then p (m + n) w else 0)
    (fun w => σ (Ob own₁ n (ext w))) (fun w => tt (G (ext w r))) n
    (fun t _ h => τc t (fun i => y ⟨i.val, by omega⟩) h) (fun t _ h => hτc _ _ _)
  have h0 : Ex p (m + n) (fun ω => EE onep (σ (Ob own₁ n ω)) (ζ (Ob own₂ (m + n) ω)) (tt (G (ω r)))) =
      ∑ y, ∑ w : Fin (m + n + 1) → S, (if Ob own₂ (m + n) (ext w) = y then p (m + n) w else 0) *
        EE onep (σ (Ob own₁ n (ext w))) (ζ y) (tt (G (ext w r))) := by
    rw [Finset.sum_comm, Ex]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h1 := H ζ z1
  rw [h0] at h1
  have h2 := h1.trans (Finset.sum_le_sum fun y _ => z2 y)
  rw [Finset.sum_comm] at h2
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
  have h3 : ∀ w : Fin (m + n + 1) → S, p (m + n) w *
      EE onep (wt0 i₀ (σ (Ob own₁ n (ext w))) n) (rd own₂ τc (ext w)) (fun z => tt (G (ext w r)) (dr n z)) ≤
      p (m + n) w * (EE onep (rd own₁ σc (ext w)) (rd own₂ τc (ext w)) (fun z => ∑ t, G (ext w t.val) (z t).2.1 (z t).2.2) +
        (n + 2 * (m + 1) * b (ext w r))) := by
    intro w
    by_cases hw : p (m + n) w = 0
    · rw [hw, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ ((hp.prob _).1 w)
    have l1 : IsLS (rd own₁ σc (ext w)) := fun t s h => wt0_isLS i₀ (hσ _) n t _ _
    have l2 : IsLS (rd own₂ τc (ext w)) := fun t s h => hτc _ _ _
    rw [← rdσ, ← EE_const onep_prob (n + 2 * (m + 1) * b (ext w r)) _ _ l1 l2, ← EE_add]
    refine EE_mono onep_prob l1 l2 fun z => ?_
    have a1 := sum_dr n (fun t => G (ext w t.val) (z t).2.1 (z t).2.2) fun t => hG _ _ _
    have a2 : tt (G (ext w r)) (dr n z) ≤ ∑ t : Fin (m + 1), (G (ext w (t.val + n)) (z ⟨t.val + n, by omega⟩).2.1
        (z ⟨t.val + n, by omega⟩).2.2 + 2 * b (ext w r)) :=
      Finset.sum_le_sum fun t _ => hset w hw _ (by omega) (by omega) _ _
    rw [Finset.sum_add_distrib] at a2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at a2
    refine a2.trans ?_
    have a3 : ((m : ℝ) + 1) * (2 * b (ext w r)) = 2 * (m + 1) * b (ext w r) := by ring
    rw [a3]
    linarith
  have h4 := h2.trans (Finset.sum_le_sum fun w _ => h3 w)
  have h5 : Ex p (m + n) (fun ω => EE onep (rd own₁ σc ω) (rd own₂ τc ω) (fun z => ∑ t, G (ω t.val) (z t).2.1 (z t).2.2) +
        ((n : ℝ) + 2 * (m + 1) * b (ω r))) = CP p own₁ own₂ G (T := m + n) σc τc +
        (n + 2 * (m + 1) * Ex p (m + n) (fun ω => b (ω r))) := by
    rw [Ex_add, Ex_add, Ex_const hp, Ex_smul]; rfl
  have h6 := h4.trans_eq h5
  linarith

/-- The players exchanged. -/
def Gs (G : S → I → J → ℝ) : S → J → I → ℝ := fun z j i => - G z i j

lemma EE_neg {T : ℕ} (σ : LS Unit I J I T) (τ : LS Unit I J J T) (Φ : (Fin T → Unit × (I × J)) → ℝ) :
    EE onep σ τ (fun z => - Φ z) = - EE onep σ τ Φ := by
  simp only [EE, mul_neg, Finset.sum_neg_distrib]

lemma EE_tt_sw (g : I → J → ℝ) {T : ℕ} (σ : LS Unit I J I T) (τ : LS Unit I J J T) :
    EE onep (sw τ) (sw σ) (tt fun j i => - g i j) = - EE onep σ τ (tt g) := by
  rw [← EE_neg, ← EE_sw onep σ τ]
  congr 1; funext z
  simp only [tt, ← Finset.sum_neg_distrib]; rfl

lemma CP_sw (own₁ : S → K) (own₂ : S → L) (G : S → I → J → ℝ) {T : ℕ} (σ : LS K I J I (T + 1)) (τ : LS L I J J (T + 1)) :
    CP p own₂ own₁ (Gs G) (sw τ) (sw σ) = - CP p own₁ own₂ G σ τ := by
  have : ∀ c : ℝ, -c = -1 * c := fun c => by ring
  rw [this, CP, CP, ← Ex_smul]
  congr 1; funext ω
  rw [← this, ← EE_neg, ← EE_sw onep (rd own₁ σ ω) (rd own₂ τ ω)]
  congr 1; funext z
  simp only [← Finset.sum_neg_distrib]; rfl

end waiting

/-! ## The game in which the type is a long private history -/
section assembly
open Permanent
variable {I J S K L : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype K] [Fintype L]
  {p : (T : ℕ) → (Fin (T + 1) → S) → ℝ}

/-- Expected total payoff over `m` stages when the payoff table is the one of the state at stage `r` and the players start with
their first `a + 1` and `b + 1` observations. -/
noncomputable def PE (p : (T : ℕ) → (Fin (T + 1) → S) → ℝ) (own₁ : S → K) (own₂ : S → L) (G : S → I → J → ℝ) (r T a b : ℕ) {m : ℕ}
    (σ : (Fin (a + 1) → K) → LS Unit I J I m) (τ : (Fin (b + 1) → L) → LS Unit I J J m) : ℝ :=
  Ex p T fun ω => EE onep (σ (Ob own₁ a ω)) (τ (Ob own₂ b ω)) (tt (G (ω r)))

lemma PE_cyl (hp : Law p) (own₁ : S → K) (own₂ : S → L) (G : S → I → J → ℝ) {r T a b : ℕ} (hr : r ≤ T) (ha : a ≤ T) (hb : b ≤ T)
    {T' : ℕ} (hT : T ≤ T') {m : ℕ} (σ : (Fin (a + 1) → K) → LS Unit I J I m) (τ : (Fin (b + 1) → L) → LS Unit I J J m) :
    PE p own₁ own₂ G r T' a b σ τ = PE p own₁ own₂ G r T a b σ τ := by
  refine hp.cyl T T' hT _ fun ω ω' h => ?_
  have h1 : Ob own₁ a ω = Ob own₁ a ω' := funext fun i => congrArg own₁ (h i (by omega))
  have h2 : Ob own₂ b ω = Ob own₂ b ω' := funext fun i => congrArg own₂ (h i (by omega))
  simp only [h1, h2, h r hr]

lemma PE_abs (hp : Law p) (own₁ : S → K) (own₂ : S → L) {G : S → I → J → ℝ} (hG : ∀ z i j, |G z i j| ≤ 1) (r T a b : ℕ) {m : ℕ}
    {σ : (Fin (a + 1) → K) → LS Unit I J I m} {τ : (Fin (b + 1) → L) → LS Unit I J J m} (hσ : ∀ x, IsLS (σ x)) (hτ : ∀ y, IsLS (τ y)) :
    |PE p own₁ own₂ G r T a b σ τ| ≤ m :=
  (Ex_abs hp T _).trans ((Ex_mono hp T fun _ => EE_abs onep_prob (hσ _) (hτ _) (tt_abs (hG _))).trans (Ex_const hp T _).le)

lemma PE_sw (own₁ : S → K) (own₂ : S → L) (G : S → I → J → ℝ) (r T a b : ℕ) {m : ℕ}
    (σ : (Fin (a + 1) → K) → LS Unit I J I m) (τ : (Fin (b + 1) → L) → LS Unit I J J m) :
    PE p own₂ own₁ (Gs G) r T b a (fun y => sw (τ y)) (fun x => sw (σ x)) = - PE p own₁ own₂ G r T a b σ τ := by
  have : ∀ c : ℝ, -c = -1 * c := fun c => by ring
  rw [this, PE, PE, ← Ex_smul]
  congr 1; funext ω
  rw [← this]
  exact EE_tt_sw _ _ _

/-- The law of the payoff state and of the two private histories. -/
noncomputable def uu [DecidableEq S] [DecidableEq K] [DecidableEq L] (p : (T : ℕ) → (Fin (T + 1) → S) → ℝ) (own₁ : S → K) (own₂ : S → L)
    (r T a b : ℕ) (q : S × (Fin (a + 1) → K) × (Fin (b + 1) → L)) : ℝ :=
  Ex p T fun ω => if (ω r, Ob own₁ a ω, Ob own₂ b ω) = q then 1 else 0

lemma uu_sum [DecidableEq S] [DecidableEq K] [DecidableEq L] (own₁ : S → K) (own₂ : S → L) (r T a b : ℕ)
    (F : S × (Fin (a + 1) → K) × (Fin (b + 1) → L) → ℝ) :
    ∑ q, uu p own₁ own₂ r T a b q * F q = Ex p T fun ω => F (ω r, Ob own₁ a ω, Ob own₂ b ω) := by
  simp only [uu, Ex, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The value and optimal strategies, with the uniform rate of the theorem on permanent payoffs. -/
theorem saddle [Nonempty I] [Nonempty J] (hp : Law p) (own₁ : S → K) (own₂ : S → L) {G : S → I → J → ℝ} (hG : ∀ z i j, |G z i j| ≤ 1)
    (r T a b : ℕ) : ∃ V : ℕ → ℝ,
      (∀ m, ∃ (σ : (Fin (a + 1) → K) → LS Unit I J I (m + 1)) (τ : (Fin (b + 1) → L) → LS Unit I J J (m + 1)),
        (∀ x, IsLS (σ x)) ∧ (∀ y, IsLS (τ y)) ∧
        (∀ τ', (∀ y, IsLS (τ' y)) → (m + 1 : ℕ) * V m ≤ PE p own₁ own₂ G r T a b σ τ') ∧
        (∀ σ', (∀ x, IsLS (σ' x)) → PE p own₁ own₂ G r T a b σ' τ ≤ (m + 1 : ℕ) * V m)) ∧
      ∃ v, ∀ m : ℕ, |V m - v| ≤ √((Fintype.card I * Fintype.card J : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  classical
  let g : S → Unit → I → J → ℝ := fun z _ => G z
  let u := uu p own₁ own₂ r T a b
  have hu : IsProb u := by
    refine ⟨fun q => ?_, ?_⟩
    · refine (Ex_const hp T 0).ge.trans (Ex_mono hp T fun ω => ?_)
      split_ifs <;> norm_num
    · have := uu_sum (p := p) own₁ own₂ r T a b fun _ => 1
      simp only [mul_one] at this
      exact this.trans (Ex_const hp T 1)
  have hpay : ∀ {m : ℕ} (σ : (Fin (a + 1) → K) → LS Unit I J I m) (τ : (Fin (b + 1) → L) → LS Unit I J J m),
      pay g u onep σ τ = PE p own₁ own₂ G r T a b σ τ := by
    intro m σ τ
    refine Eq.trans ?_ (uu_sum (p := p) own₁ own₂ r T a b fun q => EE onep (σ q.2.1) (τ q.2.2) (tt (G q.1)))
    rw [Fintype.sum_prod_type, pay]
    simp only [FF]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  obtain ⟨-, v, -, hv⟩ := value_rate g u onep (fun θ _ i j => abs_le.1 (hG θ i j)) hu onep_prob
  refine ⟨fun m => lowerValue g u onep m, fun m => ?_, v, fun m => ?_⟩
  · obtain ⟨V, σ, τ, hσ, hτ, h1, h2, e, -⟩ := value_saddle g u onep_prob m
    have e' : ((m + 1 : ℕ) : ℝ) * lowerValue g u onep m = V := by
      rw [e]; field_simp
    refine ⟨σ, τ, hσ, hτ, fun τ' h => ?_, fun σ' h => ?_⟩
    · rw [e', ← hpay]; exact h1 τ' h
    · rw [e', ← hpay]; exact h2 σ' h
  · have := hv m
    simpa using this

/-- From a short game to a long one: Player 1's side. -/
theorem climb [Nonempty I] [Nonempty J] (hp : Law p) (own₁ : S → K) (own₂ : S → L) {G : S → I → J → ℝ} (hG : ∀ z i j, |G z i j| ≤ 1)
    {b : S → ℝ} {r N s m : ℕ} (hrN : r ≤ N) {δ : ℝ} (hs : √((Fintype.card I * Fintype.card J : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤ δ) (hsm : s ≤ m)
    (hset : ∀ w, p (m + N) w ≠ 0 → ∀ t, r ≤ t → t ≤ m + N → ∀ i j, |G (ext w r) i j - G (ext w t) i j| ≤ 2 * b (ext w r))
    (hb : Ex p (m + N) (fun ω => b (ω r)) ≤ δ) {c : ℝ} (σ : (Fin (N + 1) → K) → LS Unit I J I (s + 1)) (hσ : ∀ x, IsLS (σ x))
    (H : ∀ τ, (∀ y, IsLS (τ y)) → (s + 1 : ℕ) * c ≤ PE p own₁ own₂ G r (m + N) N (m + N) σ τ) :
    ∃ σc : LS K I J I (m + N + 1), IsLS σc ∧ ∀ τc : LS L I J J (m + N + 1), IsLS τc →
      ((m : ℝ) + 1) * (c - 4 * δ) - N ≤ CP p own₁ own₂ G (T := m + N) σc τc := by
  classical
  obtain ⟨V, hV, v, hv⟩ := saddle hp own₁ own₂ hG r (m + N) N (m + N)
  have s0 : (0 : ℝ) < (s + 1 : ℕ) := by positivity
  have h1 : c ≤ V s := by
    obtain ⟨-, τ, -, hτ, -, h2⟩ := hV s
    exact le_of_mul_le_mul_left ((H τ hτ).trans (h2 σ hσ)) s0
  have h2 := (abs_le.1 ((hv s).trans hs)).2
  have h3 := (abs_le.1 ((hv m).trans ((Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) s0
    (by exact_mod_cast Nat.succ_le_succ hsm))).trans hs))).1
  obtain ⟨σm, -, hσm, -, h4, -⟩ := hV m
  obtain ⟨σc, hc, h5⟩ := wait_bound hp own₁ own₂ hG hrN (fun w hw t h h' i j => by
    linarith [(abs_le.1 (hset w hw t h h' i j)).2]) σm hσm h4
  refine ⟨σc, hc, fun τc hτc => le_trans ?_ (h5 τc hτc)⟩
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h6 := mul_le_mul_of_nonneg_left hb m0.le
  have h7 := mul_le_mul_of_nonneg_left (show c - 2 * δ ≤ V m by linarith) m0.le
  push_cast
  linarith

/-- Both players secure the same number, up to `ε`, in all long games. -/
theorem long_games [Nonempty I] [Nonempty J] (hp : Law p) (own₁ : S → K) (own₂ : S → L) {G : S → I → J → ℝ} (hG : ∀ z i j, |G z i j| ≤ 1)
    {b : S → ℝ} (hset : ∀ T w, p T w ≠ 0 → ∀ r t, r ≤ t → t ≤ T → ∀ i j, |G (ext w r) i j - G (ext w t) i j| ≤ 2 * b (ext w r))
    (hb : ∀ δ > 0, ∃ r, Ex p r (fun ω => b (ω r)) ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : ℝ) (T₀ : ℕ), ∀ T ≥ T₀,
      (∃ σ : LS K I J I (T + 1), IsLS σ ∧ ∀ τ, IsLS τ → (T + 1 : ℕ) * (v - ε) ≤ CP p own₁ own₂ G σ τ) ∧
      (∃ τ : LS L I J J (T + 1), IsLS τ ∧ ∀ σ, IsLS σ → CP p own₁ own₂ G σ τ ≤ (T + 1 : ℕ) * (v + ε)) := by
  classical
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > 0, 6 * δ = ε := ⟨ε / 6, by positivity, by ring⟩
  obtain ⟨r, hr⟩ := hb δ δ0
  -- a number of stages after which the rate is good
  obtain ⟨s, hs⟩ : ∃ s : ℕ, √((Fintype.card I * Fintype.card J : ℝ) / ((s + 1 : ℕ) : ℝ)) ≤ δ := by
    obtain ⟨s, hs⟩ := exists_nat_gt ((Fintype.card I * Fintype.card J : ℝ) / δ ^ 2)
    refine ⟨s, Real.sqrt_le_iff.2 ⟨δ0.le, ?_⟩⟩
    rw [div_lt_iff₀ (by positivity)] at hs
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [sq_nonneg δ]
  have s0 : (0 : ℝ) < (s + 1 : ℕ) := by positivity
  have s1 : (1 : ℝ) ≤ (s + 1 : ℕ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) s]
  -- a number of observations after which more observations do not matter
  obtain ⟨N, hrN, hN⟩ := truncate_game (I := I) (J := J) hp own₁ own₂ onep_prob (m := s + 1) (Φ := fun ω => tt (G (ω r)))
    (Nat.cast_nonneg (s + 1)) (fun ω z => tt_abs (hG _) z) (r := r) (fun ω ω' h => by simp only [h r le_rfl]) δ0
  obtain ⟨V, hV, -⟩ := saddle hp own₁ own₂ hG r N N N
  obtain ⟨σn, τn, a1, a2, a3, a4⟩ := hV s
  have v1 : |V s| ≤ 1 := by
    have h := PE_abs hp own₁ own₂ hG r N N N a1 a2
    have h' : PE p own₁ own₂ G r N N N σn τn = (s + 1 : ℕ) * V s := le_antisymm (a4 _ a1) (a3 _ a2)
    rw [h', abs_mul, abs_of_pos s0] at h
    exact le_of_mul_le_mul_left (h.trans (mul_one _).ge) s0
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * N / δ)
  rw [div_lt_iff₀ δ0] at hM
  refine ⟨V s, M + (s + N), fun T hT => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, T = m + N := ⟨T - N, by omega⟩
  have hsm : s ≤ m := by omega
  have hNT : N ≤ m + N := Nat.le_add_left _ _
  have hbT : Ex p (m + N) (fun ω => b (ω r)) ≤ δ :=
    (hp.cyl r (m + N) (hrN.trans hNT) (fun ω => b (ω r)) fun ω ω' h => by simp only [h r le_rfl]).le.trans hr
  -- the games in which one player knows only the first observations
  obtain ⟨V₁, hV₁, -⟩ := saddle hp own₁ own₂ hG r (m + N) N (m + N)
  obtain ⟨σ₁, τ₁, b1, b2, b3, b4⟩ := hV₁ s
  obtain ⟨V₂, hV₂, -⟩ := saddle hp own₁ own₂ hG r (m + N) (m + N) N
  obtain ⟨σ₂, τ₂, c1, c2, c3, c4⟩ := hV₂ s
  have k1 : (s + 1 : ℕ) * V s ≤ (s + 1 : ℕ) * V₂ s := by
    refine (a3 τ₂ c2).trans ?_
    rw [← PE_cyl hp own₁ own₂ G hrN le_rfl le_rfl hNT]
    exact c4 (fun x => σn fun i => x ⟨i.val, by omega⟩) fun x => a1 _
  have k2 : (s + 1 : ℕ) * V₁ s ≤ (s + 1 : ℕ) * V s := by
    refine le_trans ?_ (a4 σ₁ b1)
    rw [← PE_cyl hp own₁ own₂ G hrN le_rfl le_rfl hNT]
    exact b3 (fun y => τn fun i => y ⟨i.val, by omega⟩) fun y => a2 _
  have k3 : (s + 1 : ℕ) * V₂ s ≤ (s + 1 : ℕ) * V₁ s + δ := by
    obtain ⟨σ', τ', d1, d2, d3⟩ := hN (m + N) hNT σ₂ τ₁ c1 b2
    exact (c3 τ' d2).trans (d3.trans (add_le_add (b4 σ' d1) le_rfl))
  have k4 : δ ≤ (s + 1 : ℕ) * δ := by nlinarith
  have fin : ∀ x : ℝ, |x| ≤ 1 → ((m + N + 1 : ℕ) : ℝ) * (x - ε) ≤ ((m : ℝ) + 1) * (x - δ - 4 * δ) - N := by
    intro x hx
    have hm : (M : ℝ) * δ ≤ ((m : ℝ) + N + 1) * δ :=
      mul_le_mul_of_nonneg_right (by have : M ≤ m + N + 1 := by omega
                                     exact_mod_cast this) δ0.le
    have h1 : (N : ℝ) * x ≤ N * 1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 (Nat.cast_nonneg N)
    have h2 : 0 ≤ (N : ℝ) * δ := mul_nonneg (Nat.cast_nonneg N) δ0.le
    rw [← hδ]
    push_cast
    nlinarith
  constructor
  · obtain ⟨σc, e1, e2⟩ := climb hp own₁ own₂ hG hrN hs hsm (fun w hw t h h' => hset _ w hw r t h h') hbT (c := V s - δ) σ₁ b1
      fun τ hτ => le_trans (by linarith) (b3 τ hτ)
    exact ⟨σc, e1, fun τ hτ => (fin _ v1).trans (e2 τ hτ)⟩
  · obtain ⟨σc, e1, e2⟩ := climb hp own₂ own₁ (G := Gs G) (fun z j i => by simpa [Gs] using hG z i j) hrN (δ := δ)
      (by rwa [mul_comm]) hsm (fun w hw t h h' j i => by
        have := hset _ w hw r t h h' i j
        rw [abs_sub_comm] at this
        refine le_trans (le_of_eq ?_) this
        simp only [Gs]; congr 1; ring) hbT (c := - V s - δ) (fun y => sw (τ₂ y)) (fun y => isLS_sw (c2 y)) fun σ hσ => by
          have h1 := PE_sw (p := p) own₁ own₂ G r (m + N) (m + N) N (fun x => sw (σ x)) τ₂
          have h2 := c4 (fun x => sw (σ x)) fun x => isLS_sw (hσ x)
          have h3 : (fun x => sw (sw (σ x))) = σ := rfl
          rw [h3] at h1
          rw [h1]
          linarith
    refine ⟨sw σc, isLS_sw e1, fun σ hσ => ?_⟩
    have h1 := (fin (- V s) (by rwa [abs_neg])).trans (e2 (sw σ) (isLS_sw hσ))
    have h2 := CP_sw (p := p) own₁ own₂ G σ (sw σc)
    have h3 : sw (sw σc) = σc := rfl
    rw [h3] at h2
    rw [h2] at h1
    linarith

end assembly

/-! ## The chain game -/
section chainGame

variable {k l m n : ℕ}

lemma payoff_eq (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ) (π : Fin (k + 1) × Fin (l + 1) → ℝ)
    (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ) {T : ℕ} (σ : Strategy1 k m n (T + 1)) (τ : Strategy2 l m n (T + 1)) :
    expectedPayoff g π P σ τ = CP (cl π P) Prod.fst Prod.snd (fun z => g z.1 z.2) σ τ / (T + 1 : ℕ) := by
  let CB : (Fin (T + 1) → Fin (k + 1) × Fin (l + 1)) → ℝ := fun w => ∑ a : Fin (T + 1) → Fin (m + 1) × Fin (n + 1),
    (∏ t : Fin (T + 1), (σ t (fun s => (w ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩).1) (fun s => a ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩) (a t).1 *
      τ t (fun s => (w ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩).2) (fun s => a ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩) (a t).2)) *
      ∑ t, g (w t).1 (w t).2 (a t).1 (a t).2
  have h1 : expectedPayoff g π P σ τ = (∑ w, cl π P T w * CB w) / (T + 1 : ℕ) := by
    rw [Permanent.sum_two, Finset.sum_div]
    refine Finset.sum_congr rfl fun ks _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ls _ => ?_
    simp only [CB]
    rw [Permanent.sum_two, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun is _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun js _ => ?_
    exact (show ∀ a b c d e : ℝ, a * b * c * (d / e) = a * b * (c * d) / e from fun a b c d e => by ring) _ _ _ _ _
  rw [h1, CP, Ex]
  congr 1
  refine Finset.sum_congr rfl fun w _ => congrArg _ ?_
  have hw : ∀ i (h : i < T + 1), ext w i = w ⟨i, h⟩ := fun i h => congrArg w (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ h)))
  rw [Permanent.EE, Permanent.sum_two, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    have h2 : Ob Prod.fst t.val (ext w) = fun s => (w ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩).1 :=
      funext fun s => congrArg Prod.fst (hw _ _)
    have h3 : Ob Prod.snd t.val (ext w) = fun s => (w ⟨s.val, Nat.lt_of_lt_of_le s.isLt t.isLt⟩).2 :=
      funext fun s => congrArg Prod.snd (hw _ _)
    simp only [onep, one_mul, rd, h2, h3]
    rfl
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [hw t.val t.isLt]

/-- **Main theorem.**  If the payoff table is constant on every recurrence class of the chain, the values converge. -/
theorem value_converges :
    ∀ (k l m n : ℕ)
      (g : Fin (k + 1) → Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ)
      (π : Fin (k + 1) × Fin (l + 1) → ℝ)
      (P : Fin (k + 1) × Fin (l + 1) → Fin (k + 1) × Fin (l + 1) → ℝ),
      (∀ a b i j, g a b i j ∈ Set.Icc (-1 : ℝ) 1) →
      IsProb π →
      (∀ z, IsProb (P z)) →
      Settles g P →
      ∃ v : ℝ, Tendsto (fun T : ℕ => gameValue g π P T) atTop (nhds v) := by
  intro k l m n g π P hg hπ hP hS
  have hp := cl_law hπ hP
  let G : Fin (k + 1) × Fin (l + 1) → Fin (m + 1) → Fin (n + 1) → ℝ := fun z => g z.1 z.2
  have hG : ∀ z i j, |G z i j| ≤ 1 := fun z i j => abs_le.2 (hg _ _ i j)
  have hset : ∀ T w, cl π P T w ≠ 0 → ∀ r t, r ≤ t → t ≤ T → ∀ i j, |G (ext w r) i j - G (ext w t) i j| ≤ 2 * bad P (ext w r) := by
    intro T w hw r t h h' i j
    by_cases hR : Recurrent P (ext w r)
    · have e : G (ext w t) = G (ext w r) := hS _ hR _ (path_reach hP hw h h')
      rw [e, sub_self, abs_zero]
      exact mul_nonneg zero_le_two (bad_mem P _).1
    · have e : bad P (ext w r) = 1 := if_neg hR
      rw [e]
      exact (abs_sub _ _).trans (by linarith [hG (ext w r) i j, hG (ext w t) i j])
  have key : ∀ ε > 0, ∃ (v : ℝ) (T₀ : ℕ), ∀ T ≥ T₀, |gameValue g π P T - v| ≤ ε := by
    intro ε hε
    obtain ⟨v, T₀, h⟩ := long_games hp Prod.fst Prod.snd hG hset (fun δ hδ => transient_small hP hδ) hε
    refine ⟨v, T₀, fun T hT => ?_⟩
    obtain ⟨⟨σ, s1, s2⟩, ⟨τ, t1, t2⟩⟩ := h T hT
    have n0 : (0 : ℝ) < (T + 1 : ℕ) := by positivity
    have bd : ∀ (σ : Strategy1 k m n (T + 1)) (τ : Strategy2 l m n (T + 1)), IsStrategy1 σ → IsStrategy2 τ → -1 ≤ expectedPayoff g π P σ τ := by
      intro σ τ hσ hτ
      rw [payoff_eq, le_div_iff₀ n0]
      have : |CP (cl π P) Prod.fst Prod.snd G σ τ| ≤ (T + 1 : ℕ) := by
        refine (Ex_abs hp T _).trans ((Ex_mono hp T fun ω => EE_abs onep_prob (fun t _ h => hσ t _ h) (fun t _ h => hτ t _ h)
          (c := (T + 1 : ℕ)) fun z => ?_).trans (Ex_const hp T _).le)
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => hG _ _ _).trans ?_)
        simp
      linarith [(abs_le.1 this).1]
    let Y : Strategy1 k m n (T + 1) → Set ℝ := fun σ => {y | ∃ τ : Strategy2 l m n (T + 1), IsStrategy2 τ ∧ y = expectedPayoff g π P σ τ}
    have up : ∀ σ, IsStrategy1 σ → sInf (Y σ) ≤ v + ε := by
      intro σ hσ
      refine (csInf_le (s := Y σ) ⟨-1, ?_⟩ ⟨τ, t1, rfl⟩).trans ?_
      · rintro _ ⟨τ', h', rfl⟩; exact bd σ τ' hσ h'
      · rw [payoff_eq, div_le_iff₀ n0, mul_comm]; exact t2 σ hσ
    have lo : v - ε ≤ sInf (Y σ) := by
      refine le_csInf (s := Y σ) ⟨_, τ, t1, rfl⟩ ?_
      rintro _ ⟨τ', h', rfl⟩
      rw [payoff_eq, le_div_iff₀ n0, mul_comm]; exact s2 τ' h'
    have e : gameValue g π P T = sSup {x : ℝ | ∃ σ, IsStrategy1 σ ∧ x = sInf (Y σ)} := rfl
    rw [abs_le, e]
    constructor
    · have := lo.trans (le_csSup (s := {x : ℝ | ∃ σ, IsStrategy1 σ ∧ x = sInf (Y σ)})
        ⟨v + ε, by rintro _ ⟨σ', h', rfl⟩; exact up σ' h'⟩ ⟨σ, s1, rfl⟩)
      linarith
    · have := csSup_le (s := {x : ℝ | ∃ σ, IsStrategy1 σ ∧ x = sInf (Y σ)}) ⟨_, σ, s1, rfl⟩
        (by rintro _ ⟨σ', h', rfl⟩; exact up σ' h')
      linarith
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨v, T₀, h⟩ := key (ε / 3) (by positivity)
  refine ⟨T₀, fun T hT => ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_le.1 (h T hT)
  have h2 := abs_le.1 (h T₀ le_rfl)
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end chainGame

end Settled

end CorrelatedChainGames
