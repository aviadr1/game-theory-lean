module

public import MathlibProblems.CompetingUrns.TiltedCountNA
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

noncomputable section

namespace BrandenHuhULC

/-! ## 1. Symmetric Multilinear Forms (`SymTensor`) -/

/-- A symmetric `d`-tensor on `Fin n`, representing a homogeneous degree-`d` polynomial
    `P(x) = ∑ a : Fin d → Fin n, coeff a * ∏ r, x (a r)`. -/
@[ext]
public structure SymTensor (d n : ℕ) where
  coeff : (Fin d → Fin n) → ℝ
  symm : ∀ (a : Fin d → Fin n) (σ : Equiv.Perm (Fin d)), coeff (a ∘ σ) = coeff a

/-- Multiplicity of index `z` in a tuple `a : Fin d → Fin n`. -/
def cnt {d n : ℕ} (a : Fin d → Fin n) (z : Fin n) : ℕ :=
  (Finset.univ.filter (fun r => a r = z)).card

lemma cnt_comp_perm {d n : ℕ} (a : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) (z : Fin n) :
    cnt (a ∘ σ) z = cnt a z := by
  unfold cnt
  refine Finset.card_bij (fun r _ => σ r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
    exact hr
  · intro r₁ _ r₂ _ h
    exact σ.injective h
  · intro r hr
    refine ⟨σ.symm r, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hr ⊢
    simpa using hr

lemma cnt_cons {d n : ℕ} (k : Fin n) (a : Fin d → Fin n) (z : Fin n) :
    cnt (Fin.cons (α := fun _ => Fin n) k a) z = (if k = z then 1 else 0) + cnt a z := by
  unfold cnt
  have hcard : (Finset.univ.filter (fun r : Fin (d + 1) => Fin.cons (α := fun _ => Fin n) k a r = z)).card =
      ∑ r : Fin (d + 1), if Fin.cons (α := fun _ => Fin n) k a r = z then 1 else 0 := by
    rw [Finset.sum_boole]; simp
  have hcard' : (Finset.univ.filter (fun r : Fin d => a r = z)).card =
      ∑ r : Fin d, if a r = z then 1 else 0 := by
    rw [Finset.sum_boole]; simp
  rw [hcard, hcard', Fin.sum_univ_succ]
  simp

/-- Evaluation of a symmetric `d`-tensor at `z : Fin n → ℂ`. -/
@[expose] public def evalC {d n : ℕ} (T : SymTensor d n) (z : Fin n → ℂ) : ℂ :=
  ∑ a : Fin d → Fin n, (T.coeff a : ℂ) * ∏ r : Fin d, z (a r)

/-- Extend a permutation on `Fin d` to `Fin (d + 1)` by fixing `0`. -/
@[expose] public def permCons {d : ℕ} (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.cases 0 (fun r => (σ r).succ)
  invFun := Fin.cases 0 (fun r => (σ.symm r).succ)
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

public lemma fin_cons_comp_perm {d n : ℕ} (k : Fin n) (a : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    Fin.cons (α := fun _ => Fin n) k (a ∘ σ) = (Fin.cons (α := fun _ => Fin n) k a) ∘ permCons σ := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [permCons]

/-- Partial derivative `∂_k T` (up to positive factor `d + 1`). -/
@[expose] public def deriv {d n : ℕ} (k : Fin n) (T : SymTensor (d + 1) n) : SymTensor d n where
  coeff a := T.coeff (Fin.cons k a)
  symm a σ := by rw [fin_cons_comp_perm, T.symm]

/-- Directional derivative `D_v T` (up to positive factor `d + 1`). -/
def dirDeriv {d n : ℕ} (v : Fin n → ℝ) (T : SymTensor (d + 1) n) : SymTensor d n where
  coeff a := ∑ i : Fin n, v i * T.coeff (Fin.cons i a)
  symm a σ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fin_cons_comp_perm, T.symm]

lemma deriv_comm {d n : ℕ} (k₁ k₂ : Fin n) (T : SymTensor (d + 2) n) :
    deriv k₁ (deriv k₂ T) = deriv k₂ (deriv k₁ T) := by
  ext a
  simp only [deriv]
  have hswap : Fin.cons (α := fun _ => Fin n) k₂ (Fin.cons k₁ a) =
      (Fin.cons (α := fun _ => Fin n) k₁ (Fin.cons k₂ a)) ∘ Equiv.swap (0 : Fin (d + 2)) 1 := by
    funext r
    refine Fin.cases ?_ (fun r' => Fin.cases ?_ (fun r'' => ?_) r') r
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · have h0 : r''.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
      have h1 : r''.succ.succ ≠ (1 : Fin (d + 2)) := by
        intro h; exact Fin.succ_ne_zero r'' (Fin.succ_injective _ h)
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  rw [hswap, T.symm]

lemma deriv_dirDeriv {d n : ℕ} (k : Fin n) (v : Fin n → ℝ) (T : SymTensor (d + 2) n) :
    deriv k (dirDeriv v T) = dirDeriv v (deriv k T) := by
  ext a
  simp only [deriv, dirDeriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact congrFun (congrArg SymTensor.coeff (deriv_comm k i T)) a

lemma dirDeriv_comm {d n : ℕ} (v₁ v₂ : Fin n → ℝ) (T : SymTensor (d + 2) n) :
    dirDeriv v₁ (dirDeriv v₂ T) = dirDeriv v₂ (dirDeriv v₁ T) := by
  ext a
  simp only [dirDeriv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := congrFun (congrArg SymTensor.coeff (deriv_comm i j T)) a
  simp only [deriv] at h
  rw [h]; ring

/-- Symmetric Hessian matrix of a degree-2 `SymTensor`. -/
@[expose] public def hessian {n : ℕ} (T : SymTensor 2 n) : Fin n → Fin n → ℝ :=
  fun i j => T.coeff ![i, j]

/-- Bilinear form `aᵀ H b`. -/
@[expose] public def bilin {n : ℕ} (H : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, a i * H i j * b j

/-- Quadratic form `xᵀ H x`. -/
@[expose] public def qf {n : ℕ} (H : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  bilin H x x

lemma hessian_symm {n : ℕ} (T : SymTensor 2 n) (i j : Fin n) :
    hessian T i j = hessian T j i := by
  unfold hessian
  have h : (![i, j] : Fin 2 → Fin n) = ![j, i] ∘ Equiv.swap (0 : Fin 2) 1 := by
    funext r; fin_cases r <;> simp
  rw [h, T.symm]

lemma hessian_dirDeriv {n : ℕ} (v : Fin n → ℝ) (Q : SymTensor 3 n) (i j : Fin n) :
    hessian (dirDeriv v Q) i j = ∑ k : Fin n, v k * hessian (deriv k Q) i j := rfl

lemma qf_dirDeriv {n : ℕ} (v : Fin n → ℝ) (Q : SymTensor 3 n) (x : Fin n → ℝ) :
    qf (hessian (dirDeriv v Q)) x = ∑ k : Fin n, v k * qf (hessian (deriv k Q)) x := by
  unfold qf bilin
  have hL : ∑ i : Fin n, ∑ j : Fin n, x i * (∑ k : Fin n, v k * hessian (deriv k Q) i j) * x j =
      ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, v k * (x i * hessian (deriv k Q) i j * x j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  change ∑ i : Fin n, ∑ j : Fin n, x i * (∑ k : Fin n, v k * hessian (deriv k Q) i j) * x j = _
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← Finset.mul_sum]

lemma deriv_coeff_pos {d n : ℕ} (k : Fin n) (T : SymTensor (d + 1) n) (hT : ∀ a, 0 < T.coeff a) :
    ∀ a, 0 < (deriv k T).coeff a :=
  fun a => hT (Fin.cons k a)

lemma dirDeriv_coeff_pos {d n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (hvne : ∃ i, 0 < v i)
    (T : SymTensor (d + 1) n) (hT : ∀ a, 0 < T.coeff a) :
    ∀ a, 0 < (dirDeriv v T).coeff a := by
  intro a
  rcases hvne with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hv i) (le_of_lt (hT _)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hT _)⟩

/-- Base symmetrized multilinear product `∏ r, ∑ j, p r j * x j`. -/
def baseTensor {m n : ℕ} (p : Fin m → Fin n → ℝ) : SymTensor m n where
  coeff a := (1 / (Nat.factorial m : ℝ)) * ∑ σ : Equiv.Perm (Fin m), ∏ r : Fin m, p r (a (σ r))
  symm a τ := by
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    rfl

lemma baseTensor_coeff_pos {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ r j, 0 < p r j) :
    ∀ a, 0 < (baseTensor p).coeff a := by
  intro a
  unfold baseTensor; dsimp only
  exact mul_pos (by positivity)
    (Finset.sum_pos (fun σ _ => Finset.prod_pos fun r _ => hp r _) ⟨1, Finset.mem_univ 1⟩)

lemma evalC_baseTensor {m n : ℕ} (p : Fin m → Fin n → ℝ) (z : Fin n → ℂ) :
    evalC (baseTensor p) z = ∏ r : Fin m, ∑ j : Fin n, (p r j : ℂ) * z j := by
  unfold evalC baseTensor; dsimp only
  have hfact : ((Nat.factorial m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hpush :
      ∑ a : Fin m → Fin n,
        (((1 / (Nat.factorial m : ℝ)) * ∑ σ : Equiv.Perm (Fin m), ∏ r : Fin m, p r (a (σ r)) : ℝ) : ℂ) *
          ∏ r : Fin m, z (a r)
      = (1 / ((Nat.factorial m : ℝ) : ℂ)) *
        ∑ σ : Equiv.Perm (Fin m), ∑ a : Fin m → Fin n,
          (∏ r : Fin m, (p r (a (σ r)) : ℂ)) * ∏ r : Fin m, z (a r) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_sum,
      Complex.ofReal_prod, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hpush]
  have hinner : ∀ σ : Equiv.Perm (Fin m),
      ∑ a : Fin m → Fin n, (∏ r : Fin m, (p r (a (σ r)) : ℂ)) * ∏ r : Fin m, z (a r) =
      ∏ r : Fin m, ∑ j : Fin n, (p r j : ℂ) * z j := by
    intro σ
    have hreidx :
        ∑ a : Fin m → Fin n, (∏ r : Fin m, (p r (a (σ r)) : ℂ)) * ∏ r : Fin m, z (a r) =
        ∑ a : Fin m → Fin n, ∏ r : Fin m, ((p r (a r) : ℂ) * z (a r)) := by
      refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) _ _ fun a => ?_
      have hprodz : ∏ r : Fin m, z (a r) = ∏ r : Fin m, z (a (σ r)) :=
        (Fintype.prod_equiv σ _ _ fun _ => rfl).symm
      rw [hprodz, ← Finset.prod_mul_distrib]
      rfl
    rw [hreidx]
    exact (Fintype.prod_sum fun r j => (p r j : ℂ) * z j).symm
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Complex.ofReal_natCast]
  have hfact' : (Nat.factorial m : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hfact']

/-- Simultaneous coordinatewise tilt by `w : Fin n → ℕ → ℝ`. -/
def tiltTensor {d n : ℕ} (w : Fin n → ℕ → ℝ) (T : SymTensor d n) : SymTensor d n where
  coeff a := (∏ z : Fin n, w z (cnt a z)) * T.coeff a
  symm a σ := by
    have hcnt : ∀ z : Fin n, cnt (a ∘ σ) z = cnt a z := fun z => cnt_comp_perm a σ z
    simp only [hcnt, T.symm]

/-- Iterated partial derivative `SymTensor (d + k) n → SymTensor d n` (definitional `d + (k + 1) = (d + k) + 1`, zero casts!). -/
def iterDeriv {d n : ℕ} : ∀ {k : ℕ}, (Fin k → Fin n) → SymTensor (d + k) n → SymTensor d n
  | 0, _, T => T
  | _ + 1, b, T => iterDeriv (fun i => b i.succ) (deriv (b 0) T)

/-- Iterated directional derivative `SymTensor (d + k) n → SymTensor d n` (zero casts!). -/
def iterDirDeriv {d n : ℕ} : ∀ (k : ℕ), (Fin n → ℝ) → SymTensor (d + k) n → SymTensor d n
  | 0, _, T => T
  | k + 1, v, T => iterDirDeriv k v (dirDeriv v T)

/-- Weighted sum of symmetric tensors (named so `rw` matches cleanly without anonymous `symm` proofs). -/
def smulSumTensor {d n : ℕ} (v : Fin n → ℝ) (f : Fin n → SymTensor d n) : SymTensor d n where
  coeff a := ∑ z : Fin n, v z * (f z).coeff a
  symm a σ := Finset.sum_congr rfl fun z _ => by rw [(f z).symm]

lemma dirDeriv_eq_smulSumTensor {d n : ℕ} (v : Fin n → ℝ) (T : SymTensor (d + 1) n) :
    dirDeriv v T = smulSumTensor v (fun z => deriv z T) := rfl

lemma dirDeriv_smulSumTensor {d n : ℕ} (v : Fin n → ℝ) (f : Fin n → SymTensor (d + 1) n) :
    dirDeriv v (smulSumTensor v f) = smulSumTensor v (fun z => dirDeriv v (f z)) := by
  ext a
  simp only [dirDeriv, smulSumTensor, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring

lemma iterDirDeriv_smulSumTensor {d n : ℕ} :
    ∀ {k : ℕ} (v : Fin n → ℝ) (f : Fin n → SymTensor (d + k) n) (a : Fin d → Fin n),
      (iterDirDeriv k v (smulSumTensor v f)).coeff a =
      ∑ z : Fin n, v z * (iterDirDeriv k v (f z)).coeff a
  | 0, _, _, _ => rfl
  | k + 1, v, f, a => by
    change (iterDirDeriv k v (dirDeriv v (smulSumTensor v f))).coeff a = _
    rw [dirDeriv_smulSumTensor, iterDirDeriv_smulSumTensor (k := k) v (fun z => dirDeriv v (f z)) a]
    rfl

/-- Degree cast for `SymTensor`, eliminating all dependent-elimination issues on concrete `Nat` equalities. -/
def SymTensor.cast {d₁ d₂ n : ℕ} (h : d₁ = d₂) (T : SymTensor d₁ n) : SymTensor d₂ n := h ▸ T

lemma SymTensor.cast_rfl {d n : ℕ} (T : SymTensor d n) : T.cast rfl = T := rfl

lemma SymTensor.cast_cast {d₁ d₂ d₃ n : ℕ} (h₁ : d₁ = d₂) (h₂ : d₂ = d₃) (T : SymTensor d₁ n) :
    (T.cast h₁).cast h₂ = T.cast (h₁.trans h₂) := by cases h₁; cases h₂; rfl

lemma SymTensor.cast_coeff_pos {d₁ d₂ n : ℕ} (h : d₁ = d₂) (T : SymTensor d₁ n)
    (hT : ∀ a, 0 < T.coeff a) : ∀ a, 0 < (T.cast h).coeff a := by cases h; exact hT

lemma SymTensor.deriv_cast {d₁ d₂ n : ℕ} (h : d₁ = d₂) (k : Fin n) (T : SymTensor (d₁ + 1) n) :
    (deriv k T).cast h = deriv k (T.cast (congrArg (· + 1) h)) := by cases h; rfl

lemma SymTensor.dirDeriv_cast {d₁ d₂ n : ℕ} (h : d₁ = d₂) (v : Fin n → ℝ) (T : SymTensor (d₁ + 1) n) :
    (dirDeriv v T).cast h = dirDeriv v (T.cast (congrArg (· + 1) h)) := by cases h; rfl

lemma SymTensor.iterDeriv_cast {d₁ d₂ k n : ℕ} (h : d₁ = d₂) (b : Fin k → Fin n) (T : SymTensor (d₁ + k) n) :
    (iterDeriv b T).cast h = iterDeriv b (T.cast (congrArg (· + k) h)) := by cases h; rfl

lemma SymTensor.iterDirDeriv_cast {d₁ d₂ k n : ℕ} (h : d₁ = d₂) (v : Fin n → ℝ) (T : SymTensor (d₁ + k) n) :
    (iterDirDeriv k v T).cast h = iterDirDeriv k v (T.cast (congrArg (· + k) h)) := by cases h; rfl

lemma SymTensor.cast_tiltTensor {d₁ d₂ n : ℕ} (h : d₁ = d₂) (w : Fin n → ℕ → ℝ) (T : SymTensor d₁ n) :
    (tiltTensor w T).cast h = tiltTensor w (T.cast h) := by cases h; rfl

lemma SymTensor.cast_sum_cnt {d₁ d₂ n : ℕ} (h : d₁ = d₂) (T : SymTensor d₁ n) (u : Fin n) (p : ℕ) :
    (∑ a : Fin d₂ → Fin n, if cnt a u = p then (T.cast h).coeff a else 0) =
    ∑ a : Fin d₁ → Fin n, if cnt a u = p then T.coeff a else 0 := by cases h; rfl

lemma SymTensor.iterDeriv_cast_idx {d k₁ k₂ n : ℕ} (hk : k₁ = k₂) (b : Fin k₁ → Fin n)
    (T : SymTensor (d + k₁) n) :
    iterDeriv b T = iterDeriv (fun i : Fin k₂ => b (Fin.cast hk.symm i)) (T.cast (congrArg (d + ·) hk)) := by
  cases hk; rfl

lemma iterDeriv_coeff_pos {d n : ℕ} : ∀ {k : ℕ} (b : Fin k → Fin n) (T : SymTensor (d + k) n),
    (∀ a, 0 < T.coeff a) → ∀ a, 0 < (iterDeriv b T).coeff a
  | 0, _, _, hT, a => hT a
  | _ + 1, b, T, hT, a => iterDeriv_coeff_pos (fun i => b i.succ) (deriv (b 0) T) (deriv_coeff_pos (b 0) T hT) a

lemma iterDeriv_dirDeriv {d n : ℕ} : ∀ {k : ℕ} (b : Fin k → Fin n) (v : Fin n → ℝ) (T : SymTensor ((d + 1) + k) n),
    iterDeriv (d := d) b (dirDeriv v (T.cast (by omega : (d + 1) + k = (d + k) + 1))) =
    dirDeriv v (iterDeriv (d := d + 1) b T) := by
  intro k; induction k with
  | zero => intro _ _ T; rfl
  | succ k ih =>
    intro b v T
    have h2 : (d + 1) + k = (d + k) + 1 := by omega
    change iterDeriv (d := d) (fun i => b i.succ)
      (deriv (b 0) (dirDeriv v (T.cast (by omega : (d + 1) + (k + 1) = (d + (k + 1)) + 1)))) =
      dirDeriv v (iterDeriv (d := d + 1) (fun i => b i.succ) (deriv (b 0) T))
    have hdd : deriv (b 0) (dirDeriv v (T.cast (by omega : (d + 1) + (k + 1) = (d + (k + 1)) + 1))) =
        dirDeriv v ((deriv (b 0) T).cast h2) := by
      have hcomm := deriv_dirDeriv (b 0) v (T.cast (by omega : (d + 1) + (k + 1) = (d + k) + 2))
      have heq : T.cast (by omega : (d + 1) + (k + 1) = (d + (k + 1)) + 1) =
          T.cast (by omega : (d + 1) + (k + 1) = (d + k) + 2) := rfl
      rw [heq, hcomm, SymTensor.deriv_cast h2 (b 0) T]
    rw [hdd]
    exact ih (fun i => b i.succ) v (deriv (b 0) T)

lemma deriv_iterDeriv {d n : ℕ} (c : Fin n) :
    ∀ {k : ℕ} (b : Fin k → Fin n) (T : SymTensor ((d + 1) + k) n),
      deriv c (iterDeriv (d := d + 1) b T) =
      iterDeriv (d := d) (Fin.cons c b) (T.cast (by omega : (d + 1) + k = d + (k + 1))) := by
  intro k; induction k with
  | zero =>
    intro b T
    change deriv c T = deriv (Fin.cons (α := fun _ => Fin n) c b 0) T
    simp
  | succ k ih =>
    intro b T
    have h2 : (d + 1) + k = d + (k + 1) := by omega
    change deriv c (iterDeriv (d := d + 1) (fun i => b i.succ) (deriv (b 0) T)) =
      iterDeriv (d := d) (fun i => Fin.cons (α := fun _ => Fin n) c b i.succ)
        (deriv (Fin.cons (α := fun _ => Fin n) c b 0) (T.cast (by omega : (d + 1) + (k + 1) = d + (k + 2))))
    rw [ih (fun i => b i.succ) (deriv (b 0) T)]
    have hcons0 : Fin.cons (α := fun _ => Fin n) c b 0 = c := rfl
    have hconsS : (fun i : Fin (k + 1) => Fin.cons (α := fun _ => Fin n) c b i.succ) = b := by
      funext i; simp
    rw [hcons0, hconsS]
    change iterDeriv (d := d) (fun i => Fin.cons (α := fun _ => Fin n) c (fun j => b j.succ) i.succ)
        (deriv (Fin.cons (α := fun _ => Fin n) c (fun j => b j.succ) 0) ((deriv (b 0) T).cast h2)) =
      iterDeriv (d := d) (fun i => b i.succ)
        (deriv (b 0) (deriv c (T.cast (by omega : (d + 1) + (k + 1) = d + (k + 2)))))
    have hrest : (fun i : Fin k => Fin.cons (α := fun _ => Fin n) c (fun j => b j.succ) i.succ) =
        fun i => b i.succ := by funext i; simp
    have hfirst : Fin.cons (α := fun _ => Fin n) c (fun j => b j.succ) 0 = c := rfl
    rw [hrest, hfirst]
    congr 1
    rw [SymTensor.deriv_cast h2 (b 0) T]
    exact deriv_comm c (b 0) (T.cast (by omega : (d + 1) + (k + 1) = (d + k) + 2))

/-! ## 2. Real Stability, Gauss–Lucas, and Degree-2 Signature -/

@[expose] public def RealStable {d n : ℕ} (T : SymTensor d n) : Prop :=
  ∀ z : Fin n → ℂ, (∀ j, 0 < (z j).im) → evalC T z ≠ 0

lemma SymTensor.cast_realStable {d₁ d₂ n : ℕ} (h : d₁ = d₂) (T : SymTensor d₁ n) (hRS : RealStable T) :
    RealStable (T.cast h) := by cases h; exact hRS

lemma realStable_baseTensor {m n : ℕ} (hn : 0 < n) (p : Fin m → Fin n → ℝ)
    (hp : ∀ r j, 0 < p r j) : RealStable (baseTensor p) := by
  intro z hz
  rw [evalC_baseTensor, Finset.prod_ne_zero_iff]
  intro r _ h0
  have him : 0 < (∑ j : Fin n, (p r j : ℂ) * z j).im := by
    rw [Complex.im_sum]
    exact Finset.sum_pos (fun j _ => by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (hp r j) (hz j)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [h0] at him; simp at him

private lemma eval_multiset_sum (w : ℂ) (s : Multiset (Polynomial ℂ)) :
    s.sum.eval w = (s.map (Polynomial.eval w)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma multiset_sum_mul (s : Multiset ℂ) (c : ℂ) :
    s.sum * c = (s.map (· * c)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [add_mul, ih]

private lemma eval_finset_sum {ι : Type*} (w : ℂ) (s : Finset ι) (g : ι → Polynomial ℂ) :
    (∑ i ∈ s, g i).eval w = ∑ i ∈ s, (g i).eval w := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coeff_finset_sum {ι : Type*} (k : ℕ) (s : Finset ι) (g : ι → Polynomial ℂ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

lemma gauss_lucas_uhp (f : Polynomial ℂ) (hdeg : 0 < f.natDegree)
    (hno : ∀ w : ℂ, 0 < w.im → f.eval w ≠ 0) :
    ∀ w : ℂ, 0 < w.im → (Polynomial.derivative f).eval w ≠ 0 := by
  intro w hw hderiv0
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hfac : Polynomial.C f.leadingCoeff *
      (f.roots.map fun r => Polynomial.X - Polynomial.C r).prod = f :=
    Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hne0 : f ≠ 0 := by intro hf; rw [hf] at hdeg; simp at hdeg
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne0
  have hfw : f.eval w ≠ 0 := hno w hw
  have hprod_eval : ∀ s : Multiset ℂ,
      (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval w =
      (s.map fun r => w - r).prod := by
    intro s; induction s using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [ih]
  have hfw_eq : f.eval w = f.leadingCoeff * (f.roots.map fun r => w - r).prod := by
    conv_lhs => rw [← hfac]
    simp [Polynomial.eval_mul, Polynomial.eval_C, hprod_eval]
  have hprod_ne : (f.roots.map fun r => w - r).prod ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfw_eq; exact hfw hfw_eq
  have hderiv_eq : (Polynomial.derivative f).eval w =
      f.leadingCoeff * (f.roots.map fun r => ((f.roots.erase r).map fun s => w - s).prod).sum := by
    conv_lhs => rw [← hfac]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_prod, Polynomial.eval_mul, Polynomial.eval_C, eval_multiset_sum]
    congr 2
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ => ?_
    simp only [Function.comp_apply, Polynomial.derivative_X_sub_C, mul_one, hprod_eval]
  have hsum_eq0 : (f.roots.map fun r => ((f.roots.erase r).map fun s => w - s).prod).sum = 0 := by
    rw [hderiv_eq] at hderiv0; exact (mul_eq_zero.mp hderiv0).resolve_left hlc
  have hlog : (f.roots.map fun r => (w - r)⁻¹).sum = 0 := by
    have hmul : (f.roots.map fun r => (w - r)⁻¹).sum * (f.roots.map fun r => w - r).prod =
        (f.roots.map fun r => ((f.roots.erase r).map fun s => w - s).prod).sum := by
      rw [multiset_sum_mul, Multiset.map_map]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr => ?_)
      have hwr : w - r ≠ 0 := by
        intro h0
        have hr_eq : r = w := (sub_eq_zero.mp h0).symm
        subst hr_eq; exact hfw ((Polynomial.mem_roots hne0).mp hr)
      have herase : (f.roots.map fun s => w - s).prod =
          (w - r) * ((f.roots.erase r).map fun s => w - s).prod := by
        conv_lhs => rw [← Multiset.cons_erase hr]; simp
      rw [Function.comp_apply, herase, ← mul_assoc, inv_mul_cancel₀ hwr, one_mul]
    rw [hsum_eq0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hprod_ne
  have him_neg : ∀ r ∈ f.roots, ((w - r)⁻¹).im < 0 := by
    intro r hr
    have hrim : r.im ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hno r hpos ((Polynomial.mem_roots hne0).mp hr)
    have hwrim : 0 < (w - r).im := by rw [Complex.sub_im]; linarith
    have hwrne : w - r ≠ 0 := by intro h0; rw [h0] at hwrim; simp at hwrim
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hwrim) (Complex.normSq_pos.mpr hwrne)
  have hsum_im : ((f.roots.map fun r => (w - r)⁻¹).sum).im < 0 := by
    have him_map : ∀ s : Multiset ℂ, (s.sum).im = (s.map Complex.im).sum := by
      intro s; induction s using Multiset.induction with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [him_map, Multiset.map_map]
    have hnonempty : f.roots ≠ 0 := by
      intro h0; rw [h0] at hcard; simp at hcard; omega
    obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hnonempty
    have hle : ∀ s : Multiset ℂ, (∀ r ∈ s, ((w - r)⁻¹).im < 0) →
        (s.map fun r => ((w - r)⁻¹).im).sum ≤ 0 := by
      intro s hs; induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have ha := hs a (Multiset.mem_cons_self a s)
        have hrest := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))
        linarith
    have hcomp : (f.roots.map (Complex.im ∘ fun r => (w - r)⁻¹)).sum =
        (f.roots.map fun r => ((w - r)⁻¹).im).sum := rfl
    rw [hcomp]
    conv_lhs => rw [← Multiset.cons_erase hr₀]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 := him_neg r₀ hr₀
    have h2 := hle (f.roots.erase r₀) (fun r hr => him_neg r (Multiset.mem_of_mem_erase hr))
    linarith
  rw [hlog] at hsum_im; simp at hsum_im

lemma realStable_deriv {d n : ℕ} (k : Fin n) (T : SymTensor (d + 1) n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T) :
    RealStable (deriv k T) := by
  intro z hz
  let f : Polynomial ℂ :=
    ∑ a : Fin (d + 1) → Fin n,
      Polynomial.C ((T.coeff a : ℂ) * ∏ r ∈ Finset.univ.filter (fun r => a r ≠ k), z (a r)) *
      Polynomial.X ^ (cnt a k)
  have heval : ∀ w : ℂ, f.eval w = evalC T (Function.update z k w) := by
    intro w
    dsimp only [f, evalC]
    rw [eval_finset_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_assoc]; congr 1
    have hsplit := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin (d + 1) => a r = k)
      (fun r => Function.update z k w (a r))).symm
    rw [hsplit]
    have h1 : ∏ r ∈ Finset.univ.filter (fun r => a r = k), Function.update z k w (a r) = w ^ cnt a k := by
      have : ∀ r ∈ Finset.univ.filter (fun r => a r = k), Function.update z k w (a r) = w := by
        intro r hr; simp [(Finset.mem_filter.mp hr).2]
      rw [Finset.prod_congr rfl this, Finset.prod_const]; rfl
    have h2 : ∏ r ∈ Finset.univ.filter (fun r => ¬ a r = k), Function.update z k w (a r) =
        ∏ r ∈ Finset.univ.filter (fun r => a r ≠ k), z (a r) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      simp [(Finset.mem_filter.mp hr).2]
    rw [h1, h2, mul_comm]
  have hno : ∀ w : ℂ, 0 < w.im → f.eval w ≠ 0 := by
    intro w hw
    rw [heval]
    apply hRS; intro j
    by_cases hj : j = k
    · subst hj; simpa using hw
    · simp [hj, hz j]
  have hcoeff_top : f.coeff (d + 1) = (T.coeff (fun _ => k) : ℂ) := by
    dsimp only [f]
    rw [coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single (fun _ : Fin (d + 1) => k)]
    · have hcnt : cnt (fun _ : Fin (d + 1) => k) k = d + 1 := by simp [cnt]
      simp [hcnt]
    · intro a _ hane
      have hlt : cnt a k < d + 1 := by
        have hne : ∃ r, a r ≠ k := by
          by_contra hall; push Not at hall; exact hane (funext hall)
        rcases hne with ⟨r₀, hr₀⟩
        have hss : Finset.univ.filter (fun r => a r = k) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
          have : r₀ ∈ Finset.univ.filter (fun r => a r = k) := h.symm ▸ Finset.mem_univ r₀
          exact hr₀ (Finset.mem_filter.mp this).2
        simpa [cnt] using Finset.card_lt_card hss
      have hne : d + 1 ≠ cnt a k := by omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdeg : 0 < f.natDegree := by
    have hle : d + 1 ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero (by
      rw [hcoeff_top]; exact_mod_cast ne_of_gt (hpos _))
    omega
  have hderiv : (Polynomial.derivative f).eval (z k) = ((d + 1 : ℕ) : ℂ) * evalC (deriv k T) z := by
    dsimp only [f]
    rw [map_sum, eval_finset_sum]
    simp only [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hterm : ∀ a : Fin (d + 1) → Fin n,
        (T.coeff a : ℂ) * (∏ r ∈ Finset.univ.filter (fun r => a r ≠ k), z (a r)) *
          ((cnt a k : ℕ) : ℂ) * z k ^ (cnt a k - 1) =
        ∑ r₀ : Fin (d + 1), if a r₀ = k then
          (T.coeff a : ℂ) * ∏ r ∈ Finset.univ.erase r₀, z (a r) else 0 := by
      intro a
      rw [← Finset.sum_filter]
      have hconst : ∀ r₀ ∈ Finset.univ.filter (fun r => a r = k),
          (T.coeff a : ℂ) * ∏ r ∈ Finset.univ.erase r₀, z (a r) =
          (T.coeff a : ℂ) * (∏ r ∈ Finset.univ.filter (fun r => a r ≠ k), z (a r)) *
            z k ^ (cnt a k - 1) := by
        intro r₀ hr₀
        have hr₀k : a r₀ = k := (Finset.mem_filter.mp hr₀).2
        rw [mul_assoc]; congr 1
        have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase r₀)
          (fun r => a r = k) (fun r => z (a r))).symm
        rw [hsplit]
        have h1 : ∏ r ∈ (Finset.univ.erase r₀).filter (fun r => a r = k), z (a r) =
            z k ^ (cnt a k - 1) := by
          have hset : (Finset.univ.erase r₀).filter (fun r => a r = k) =
              (Finset.univ.filter (fun r => a r = k)).erase r₀ := by ext r; simp [and_comm]
          rw [hset]
          have hval : ∀ r ∈ (Finset.univ.filter (fun r => a r = k)).erase r₀, z (a r) = z k := by
            intro r hr; rw [(Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2]
          rw [Finset.prod_congr rfl hval, Finset.prod_const, Finset.card_erase_of_mem hr₀]; rfl
        have h2 : ∏ r ∈ (Finset.univ.erase r₀).filter (fun r => ¬ a r = k), z (a r) =
            ∏ r ∈ Finset.univ.filter (fun r => a r ≠ k), z (a r) := by
          congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
            and_true, true_and, ne_eq]
          exact ⟨fun h => h.2, fun h => ⟨fun hreq => h (hreq ▸ hr₀k), h⟩⟩
        rw [h1, h2, mul_comm]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_eq : (Finset.univ.filter (fun r => a r = k)).card = cnt a k := rfl
      rw [hcard_eq]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hper : ∀ r₀ : Fin (d + 1),
        (∑ a : Fin (d + 1) → Fin n, if a r₀ = k then
          (T.coeff a : ℂ) * ∏ r ∈ Finset.univ.erase r₀, z (a r) else 0) =
        evalC (deriv k T) z := by
      intro r₀
      let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 r₀
      have hre :
          (∑ a : Fin (d + 1) → Fin n, if a r₀ = k then
            (T.coeff a : ℂ) * ∏ r ∈ Finset.univ.erase r₀, z (a r) else 0) =
          (∑ a : Fin (d + 1) → Fin n, if a 0 = k then
            (T.coeff a : ℂ) * ∏ r ∈ Finset.univ.erase (0 : Fin (d + 1)), z (a r) else 0) := by
        refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin n))) _ _ fun a => ?_
        have hsym : (Equiv.arrowCongr σ (Equiv.refl (Fin n))) a = a ∘ σ := rfl
        rw [hsym]
        have h0 : σ 0 = r₀ := Equiv.swap_apply_left 0 r₀
        simp only [Function.comp_apply, h0]
        split_ifs with h
        · congr 1
          · congr 1; exact (T.symm a σ).symm
          · refine Finset.prod_bij (fun r _ => σ r) ?_ ?_ ?_ ?_
            · intro r hr
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢
              intro h0'; exact hr (by rw [← h0, ← h0']; simp [σ])
            · intro r₁ _ r₂ _ h; exact σ.injective h
            · intro r hr
              refine ⟨σ r, ?_, by simp [σ]⟩
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢
              intro h'; exact hr (σ.injective (h'.trans h0.symm))
            · intro r _; simp [σ]
        · rfl
      rw [hre]
      let e : (Fin n × (Fin d → Fin n)) ≃ (Fin (d + 1) → Fin n) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun a => (a 0, fun i => a i.succ)
          left_inv := fun p => by ext <;> simp
          right_inv := fun a => by funext r; refine Fin.cases ?_ ?_ r <;> simp }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp only [e, Equiv.coe_fn_mk, Fin.cons_zero]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, evalC, deriv]
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        refine Finset.prod_bij (fun r hr => r.pred (Finset.mem_erase.mp hr).1) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_univ _
        · intro r₁ hr₁ r₂ hr₂ h
          have h1 := Fin.succ_pred r₁ (Finset.mem_erase.mp hr₁).1
          have h2 := Fin.succ_pred r₂ (Finset.mem_erase.mp hr₂).1
          rw [← h1, ← h2, h]
        · intro i _
          exact ⟨i.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, Finset.mem_univ _⟩, by simp⟩
        · intro r hr
          have hpred := Fin.succ_pred r (Finset.mem_erase.mp hr).1
          conv_lhs => rw [← hpred]
          rw [Fin.cons_succ]
      · intro x _ hxk; simp [hxk]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hper]
  have hgl := gauss_lucas_uhp f hdeg hno (z k) (hz k)
  rw [hderiv] at hgl
  exact (mul_ne_zero_iff.mp hgl).2

lemma realStable_iterDeriv {d n : ℕ} : ∀ {k : ℕ} (b : Fin k → Fin n) (T : SymTensor (d + k) n),
    (∀ a, 0 < T.coeff a) → RealStable T → RealStable (iterDeriv b T)
  | 0, _, _, _, hRS => hRS
  | _ + 1, b, T, hpos, hRS =>
    realStable_iterDeriv (fun i => b i.succ) (deriv (b 0) T)
      (deriv_coeff_pos (b 0) T hpos) (realStable_deriv (b 0) T hpos hRS)

/-- `AtMostOnePosEig H`: negative semidefinite on some hyperplane `ker w`. -/
@[expose] public def AtMostOnePosEig {n : ℕ} (H : Fin n → Fin n → ℝ) : Prop :=
  ∃ w : Fin n → ℝ, ∀ x : Fin n → ℝ, (∑ i : Fin n, w i * x i = 0) → qf H x ≤ 0

/-- Degree-2 real-stable symmetric tensor with positive entries has `AtMostOnePosEig`. -/
lemma atMostOnePosEig_of_realStable {n : ℕ} (hn : 0 < n) (T : SymTensor 2 n)
    (hpos : ∀ a, 0 < T.coeff a) (hRS : RealStable T) :
    AtMostOnePosEig (hessian T) := by
  let H := hessian T
  have hHpos : ∀ i j, 0 < H i j := fun i j => hpos ![i, j]
  have hHsymm : ∀ i j, H i j = H j i := hessian_symm T
  refine ⟨fun j => ∑ i : Fin n, H i j, ?_⟩
  intro x hwx
  by_contra hgt
  push Not at hgt
  have h1H1 : 0 < ∑ i : Fin n, ∑ j : Fin n, H i j :=
    Finset.sum_pos (fun i _ => Finset.sum_pos (fun j _ => hHpos i j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let t : ℝ := Real.sqrt (qf H x / (∑ i : Fin n, ∑ j : Fin n, H i j))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hgt h1H1)
  have ht_sq : t ^ 2 * (∑ i : Fin n, ∑ j : Fin n, H i j) = qf H x := by
    rw [Real.sq_sqrt (le_of_lt (div_pos hgt h1H1)), div_mul_cancel₀ _ (ne_of_gt h1H1)]
  let z : Fin n → ℂ := fun j => ⟨x j, t⟩
  have hzim : ∀ j, 0 < (z j).im := fun _ => ht_pos
  have heval_zero : evalC T z = 0 := by
    have heq : evalC T z = ∑ i : Fin n, ∑ j : Fin n, (H i j : ℂ) * z i * z j := by
      unfold evalC
      let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
        { toFun := fun p => ![p.1, p.2]
          invFun := fun a => (a 0, a 1)
          left_inv := fun p => by ext <;> simp
          right_inv := fun a => by funext r; fin_cases r <;> simp }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [e, H, hessian, Fin.prod_univ_two, mul_assoc]
    rw [heq]
    apply Complex.ext
    · rw [Complex.re_sum]
      have hre : ∀ i : Fin n, (∑ j : Fin n, (H i j : ℂ) * z i * z j).re =
          ∑ j : Fin n, (x i * H i j * x j - t ^ 2 * H i j) := by
        intro i; rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [z, Complex.mul_re, Complex.mul_im]; ring
      simp_rw [hre, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change qf H x - t ^ 2 * (∑ i : Fin n, ∑ j : Fin n, H i j) = 0
      linarith
    · rw [Complex.im_sum]
      have him : ∀ i : Fin n, (∑ j : Fin n, (H i j : ℂ) * z i * z j).im =
          t * (∑ j : Fin n, H i j * x j) + t * (x i * ∑ j : Fin n, H i j) := by
        intro i; rw [Complex.im_sum]
        have : ∀ j : Fin n, ((H i j : ℂ) * z i * z j).im =
            t * (H i j * x j) + t * (x i * H i j) := by
          intro j; simp [z, Complex.mul_re, Complex.mul_im]; ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [him, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : ∑ i : Fin n, ∑ j : Fin n, H i j * x j = 0 := by
        rw [Finset.sum_comm]
        simpa only [Finset.sum_mul] using hwx
      have h2 : ∑ i : Fin n, x i * ∑ j : Fin n, H i j = 0 := by
        have : ∀ i : Fin n, x i * ∑ j : Fin n, H i j = (∑ j : Fin n, H j i) * x i := by
          intro i; rw [mul_comm]; congr 1
          exact Finset.sum_congr rfl fun j _ => hHsymm i j
        simp_rw [this]; exact hwx
      rw [h1, h2]; simp
  exact hRS z hzim heval_zero

/-! ## 3. Simultaneous Strict Log-Concave Tilt → `StrictNegDefOnHyperplane` -/

/-- Strictly negative definite on some hyperplane `ker w`. -/
def StrictNegDefOnHyperplane {n : ℕ} (H : Fin n → Fin n → ℝ) : Prop :=
  ∃ w : Fin n → ℝ, ∀ x : Fin n → ℝ, x ≠ 0 → (∑ i : Fin n, w i * x i = 0) → qf H x < 0

lemma atMostOnePosEig_of_strictNegDef {n : ℕ} {H : Fin n → Fin n → ℝ}
    (h : StrictNegDefOnHyperplane H) : AtMostOnePosEig H := by
  rcases h with ⟨w, hw⟩
  refine ⟨w, fun x hwx => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [qf, bilin]
  · exact le_of_lt (hw x hx hwx)

lemma strictNegDef_of_v {n : ℕ} (H : Fin n → Fin n → ℝ)
    (hHsymm : ∀ i j, H i j = H j i) (hHpos : ∀ i j, 0 < H i j)
    (hSND : StrictNegDefOnHyperplane H)
    (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (hvne : ∃ i, 0 < v i) :
    ∀ x : Fin n → ℝ, x ≠ 0 → (bilin H v x = 0) → qf H x < 0 := by
  rcases hSND with ⟨w, hw⟩
  intro x hx hvHx
  have hvHv : 0 < qf H v := by
    rcases hvne with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hv i) (le_of_lt (hHpos i j))) (hv j))
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ =>
        mul_nonneg (mul_nonneg (hv i₀) (le_of_lt (hHpos i₀ j))) (hv j))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (mul_pos hi₀ (hHpos i₀ i₀)) hi₀⟩⟩
  have hα_ne : ∑ i : Fin n, w i * v i ≠ 0 := by
    intro h0
    have hv_ne0 : v ≠ 0 := by
      rcases hvne with ⟨i₀, hi₀⟩; intro h; rw [h] at hi₀; simp at hi₀
    linarith [hw v hv_ne0 h0]
  let α : ℝ := ∑ i : Fin n, w i * v i
  let β : ℝ := ∑ i : Fin n, w i * x i
  let y : Fin n → ℝ := fun i => α * x i - β * v i
  have hwy : ∑ i : Fin n, w i * y i = 0 := by
    have : ∀ i, w i * y i = α * (w i * x i) - β * (w i * v i) := fun i => by dsimp [y]; ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change α * β - β * α = 0; ring
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hαx : ∀ i, α * x i = β * v i := fun i => sub_eq_zero.mp (congrFun hy0 i)
    have h0 : β * qf H v = 0 := by
      have : β * qf H v = α * bilin H v x := by
        unfold qf bilin; simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have := hαx j
        calc β * (v i * H i j * v j) = v i * H i j * (β * v j) := by ring
          _ = v i * H i j * (α * x j) := by rw [← this]
          _ = α * (v i * H i j * x j) := by ring
      rw [this, hvHx, mul_zero]
    have hβ0 : β = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hvHv)
    apply hx; funext i
    have hi := hαx i; rw [hβ0, zero_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hα_ne
  have hyHy : qf H y < 0 := hw y hy_ne hwy
  have hexpand : qf H y = α ^ 2 * qf H x - 2 * α * β * bilin H v x + β ^ 2 * qf H v := by
    unfold qf bilin
    have hterm : ∀ i j, y i * H i j * y j =
        α ^ 2 * (x i * H i j * x j) - α * β * (v i * H i j * x j) - α * β * (x i * H i j * v j) +
        β ^ 2 * (v i * H i j * v j) := fun i j => by dsimp [y]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsym_sum : ∑ i : Fin n, ∑ j : Fin n, x i * H i j * v j =
        ∑ i : Fin n, ∑ j : Fin n, v i * H i j * x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hHsymm j i]; ring
    rw [hsym_sum]; ring
  rw [hexpand, hvHx, mul_zero, sub_zero] at hyHy
  have hβv : 0 ≤ β ^ 2 * qf H v := mul_nonneg (sq_nonneg β) (le_of_lt hvHv)
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα_ne
  nlinarith

/-- One-shot simultaneous strict log-concave tilt turns `AtMostOnePosEig H` into
    `StrictNegDefOnHyperplane H'`. -/
lemma strictNegDef_of_simultaneous_tilt {n : ℕ}
    (H : Fin n → Fin n → ℝ) (hHpos : ∀ i j, 0 < H i j) (hAM : AtMostOnePosEig H)
    (w : Fin n → ℕ → ℝ) (t : Fin n → ℕ)
    (hw_pos : ∀ j k, 0 < w j k)
    (hw_slc : ∀ j k, w j k * w j (k + 2) < w j (k + 1) ^ 2) :
    let H' : Fin n → Fin n → ℝ := fun i j =>
      (∏ z : Fin n, w z (t z + (if i = z then 1 else 0) + (if j = z then 1 else 0))) * H i j
    StrictNegDefOnHyperplane H' := by
  intro H'
  rcases hAM with ⟨u, hu⟩
  let C : ℝ := ∏ z : Fin n, w z (t z)
  have hC_pos : 0 < C := Finset.prod_pos fun z _ => hw_pos z (t z)
  let d : Fin n → ℝ := fun j => w j (t j + 1) / w j (t j)
  have hd_pos : ∀ j, 0 < d j := fun j => div_pos (hw_pos j _) (hw_pos j _)
  let c : Fin n → ℝ := fun j =>
    C * H j j * ((w j (t j + 1) ^ 2 - w j (t j) * w j (t j + 2)) / w j (t j) ^ 2)
  have hc_pos : ∀ j, 0 < c j := fun j => by
    apply mul_pos (mul_pos hC_pos (hHpos j j))
    apply div_pos (sub_pos.mpr (hw_slc j (t j))) (sq_pos_of_pos (hw_pos j (t j)))
  have hEntry : ∀ i j, H' i j = C * (d i * H i j * d j) - (if i = j then c i else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, H']
      have hfac : ∀ z : Fin n,
          w z (t z + (if i = z then 1 else 0) + (if i = z then 1 else 0)) =
          w z (t z) * (if z = i then w i (t i + 2) / w i (t i) else 1) := by
        intro z
        by_cases hzi : z = i
        · subst hzi; simp only [↓reduceIte]
          exact (mul_div_cancel₀ _ (ne_of_gt (hw_pos z (t z)))).symm
        · have hiz : i ≠ z := fun h => hzi h.symm
          simp [hzi, hiz]
      simp_rw [hfac, Finset.prod_mul_distrib]
      have h1 : ∏ z : Fin n, (if z = i then w i (t i + 2) / w i (t i) else 1) =
          w i (t i + 2) / w i (t i) := by simp
      rw [h1]
      dsimp only [C, d, c]
      have hwi : w i (t i) ≠ 0 := ne_of_gt (hw_pos i (t i))
      field_simp [hwi]; ring
    · simp only [hij, ↓reduceIte, sub_zero, H']
      have hfac : ∀ z : Fin n,
          w z (t z + (if i = z then 1 else 0) + (if j = z then 1 else 0)) =
          w z (t z) * ((if z = i then d i else 1) * (if z = j then d j else 1)) := by
        intro z
        by_cases hzi : z = i
        · subst hzi
          have hzj : z ≠ j := hij
          have hjz : j ≠ z := fun h => hij h.symm
          simp only [↓reduceIte, hzj, hjz, Nat.add_zero, mul_one, d]
          exact (mul_div_cancel₀ _ (ne_of_gt (hw_pos z (t z)))).symm
        · by_cases hzj : z = j
          · subst hzj
            have hiz : i ≠ z := fun h => hzi h.symm
            simp only [↓reduceIte, hzi, hiz, Nat.add_zero, one_mul, d]
            exact (mul_div_cancel₀ _ (ne_of_gt (hw_pos z (t z)))).symm
          · have hiz : i ≠ z := fun h => hzi h.symm
            have hjz : j ≠ z := fun h => hzj h.symm
            simp [hzi, hzj, hiz, hjz]
      simp_rw [hfac, Finset.prod_mul_distrib]
      have h1 : ∏ z : Fin n, (if z = i then d i else 1) = d i := by simp
      have h2 : ∏ z : Fin n, (if z = j then d j else 1) = d j := by simp
      rw [h1, h2]
      dsimp only [C]; ring
  refine ⟨fun j => u j * d j, ?_⟩
  intro x hx hux
  let y : Fin n → ℝ := fun j => d j * x j
  have huy : ∑ j : Fin n, u j * y j = 0 := by
    have : ∀ j, u j * y j = (u j * d j) * x j := fun j => by dsimp [y]; ring
    simp_rw [this]; exact hux
  have hyHy : qf H y ≤ 0 := hu y huy
  have hqf_eq : qf H' x = C * qf H y - ∑ i : Fin n, c i * x i ^ 2 := by
    unfold qf bilin
    have hterm : ∀ i j, x i * H' i j * x j =
        C * (y i * H i j * y j) - (if i = j then c i * x i ^ 2 else 0) := by
      intro i j; rw [hEntry i j]; dsimp [y]; split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hqf_eq]
  have hsum_pos : 0 < ∑ i : Fin n, c i * x i ^ 2 := by
    have hne : ∃ i, x i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (funext hall)
    rcases hne with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hc_pos i)) (sq_nonneg (x i)))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hc_pos i₀) (sq_pos_of_ne_zero hi₀)⟩
  nlinarith

/-- Helper: `hessian (iterDeriv b (tiltTensor w T))` matches the simultaneous tilt formula! -/
lemma iterDeriv_tiltTensor_hessian {n : ℕ} :
    ∀ {k : ℕ} (b : Fin k → Fin n) (w : Fin n → ℕ → ℝ) (T : SymTensor (2 + k) n) (i j : Fin n),
      hessian (iterDeriv b (tiltTensor w T)) i j =
      (∏ z : Fin n, w z (cnt b z + (if i = z then 1 else 0) + (if j = z then 1 else 0))) *
        hessian (iterDeriv b T) i j
  | 0, b, w, T, i, j => by
    simp only [iterDeriv, hessian, tiltTensor]
    congr 1
    refine Finset.prod_congr rfl fun z _ => ?_
    congr 1
    have h0 : cnt b z = 0 := by simp [cnt]
    have h2 : cnt (![i, j] : Fin 2 → Fin n) z = (if i = z then 1 else 0) + (if j = z then 1 else 0) := by
      unfold cnt
      have : (Finset.univ.filter (fun r : Fin 2 => (![i, j] : Fin 2 → Fin n) r = z)).card =
          ∑ r : Fin 2, if (![i, j] : Fin 2 → Fin n) r = z then 1 else 0 := by
        rw [Finset.sum_boole]; simp
      rw [this, Fin.sum_univ_two]; rfl
    omega
  | k + 1, b, w, T, i, j => by
    change hessian (iterDeriv (fun r => b r.succ) (deriv (b 0) (tiltTensor w T))) i j = _
    -- `deriv (b 0) (tiltTensor w T) = tiltTensor (fun z c => w z (c + if b 0 = z then 1 else 0)) (deriv (b 0) T)`
    let w' : Fin n → ℕ → ℝ := fun z c => w z ((if b 0 = z then 1 else 0) + c)
    have hdt : deriv (b 0) (tiltTensor w T) = tiltTensor w' (deriv (b 0) T) := by
      ext a
      simp only [deriv, tiltTensor, w', cnt_cons]
    rw [hdt, iterDeriv_tiltTensor_hessian (fun r => b r.succ) w' (deriv (b 0) T) i j]
    congr 1
    refine Finset.prod_congr rfl fun z _ => ?_
    dsimp only [w']; congr 1
    have hcntb : cnt b z = (if b 0 = z then 1 else 0) + cnt (fun r : Fin k => b r.succ) z := by
      have hb : b = Fin.cons (α := fun _ => Fin n) (b 0) (fun r => b r.succ) := by
        funext r; refine Fin.cases ?_ ?_ r <;> simp
      conv_lhs => rw [hb]
      exact cnt_cons (b 0) (fun r => b r.succ) z
    omega

/-! ## 4. Clopen Homotopy on `[0, 1]` for Directional Derivatives -/

lemma strictNegDef_dirDeriv_three {n : ℕ} (hn : 0 < n) (Q : SymTensor 3 n)
    (hQpos : ∀ a, 0 < Q.coeff a)
    (hSND : ∀ k : Fin n, StrictNegDefOnHyperplane (hessian (deriv k Q)))
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    StrictNegDefOnHyperplane (hessian (dirDeriv v Q)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℝ := fun i => if i = i₀ then 1 else 0
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  let vt : ℝ → Fin n → ℝ := fun t i => (1 - clamp t) * e₀ i + clamp t * v i
  have hclamp_bounds : ∀ t : ℝ, 0 ≤ clamp t ∧ clamp t ≤ 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hvt_nonneg : ∀ t i, 0 ≤ vt t i := fun t i => by
    have ⟨h0, h1⟩ := hclamp_bounds t
    have he : 0 ≤ e₀ i := by dsimp [e₀]; split_ifs <;> norm_num
    nlinarith [hv i]
  have hvt_pos_ex : ∀ t, ∃ i, 0 < vt t i := fun t => by
    have ⟨h0, h1⟩ := hclamp_bounds t
    refine ⟨i₀, ?_⟩
    have hve : vt t i₀ = (1 - clamp t) + clamp t * v i₀ := by simp [vt, e₀]
    rw [hve]
    rcases eq_or_lt_of_le h0 with hc0 | hc0
    · rw [← hc0]; norm_num
    · have : 0 < clamp t * v i₀ := mul_pos hc0 (hv i₀)
      linarith
  have hvt_cont : ∀ i, Continuous (fun t => vt t i) := fun i => by
    dsimp [vt, clamp]; fun_prop
  let Ht : ℝ → Fin n → Fin n → ℝ := fun t => hessian (dirDeriv (vt t) Q)
  have hHt_symm : ∀ t i j, Ht t i j = Ht t j i := fun t => hessian_symm _
  have hHt_pos : ∀ t i j, 0 < Ht t i j := fun t i j =>
    dirDeriv_coeff_pos (vt t) (hvt_nonneg t) (hvt_pos_ex t) Q hQpos ![i, j]
  have hHt_nonsing : ∀ t : ℝ, ∀ x : Fin n → ℝ, x ≠ 0 →
      ¬ (∀ i : Fin n, ∑ j : Fin n, Ht t i j * x j = 0) := by
    intro t x hx hzero
    have hkx : ∀ k : Fin n, qf (hessian (deriv k Q)) x < 0 := by
      intro k
      apply strictNegDef_of_v (hessian (deriv k Q)) (hessian_symm _)
        (fun i j => hQpos _) (hSND k) (vt t) (hvt_nonneg t) (hvt_pos_ex t) x hx
      unfold bilin
      have hcomm : ∑ i : Fin n, ∑ j : Fin n, vt t i * hessian (deriv k Q) i j * x j =
          ∑ j : Fin n, Ht t k j * x j := by
        simp only [Ht, hessian_dirDeriv, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hswap : hessian (deriv k Q) i j = hessian (deriv i Q) k j := by
          unfold hessian deriv; dsimp only
          have h : (Fin.cons k ![i, j] : Fin 3 → Fin n) =
              (Fin.cons i ![k, j]) ∘ Equiv.swap (0 : Fin 3) 1 := by
            funext r; fin_cases r <;> simp [Equiv.swap_apply_def]
          rw [h, Q.symm]
        rw [hswap]
      rw [hcomm]; exact hzero k
    have hqf0 : qf (Ht t) x = 0 := by
      unfold qf bilin
      have : ∀ i : Fin n, ∑ j : Fin n, x i * Ht t i j * x j = x i * ∑ j : Fin n, Ht t i j * x j := by
        intro i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, hzero, mul_zero, Finset.sum_const_zero]
    have hqf_neg : qf (Ht t) x < 0 := by
      rw [show Ht t = hessian (dirDeriv (vt t) Q) from rfl, qf_dirDeriv]
      rcases hvt_pos_ex t with ⟨k₀, hk₀⟩
      have hle : ∀ k : Fin n, vt t k * qf (hessian (deriv k Q)) x ≤ 0 := fun k =>
        mul_nonpos_of_nonneg_of_nonpos (hvt_nonneg t k) (le_of_lt (hkx k))
      have hlt : vt t k₀ * qf (hessian (deriv k₀ Q)) x < 0 :=
        mul_neg_of_pos_of_neg hk₀ (hkx k₀)
      have hneg_sum : 0 < ∑ k : Fin n, -(vt t k * qf (hessian (deriv k Q)) x) :=
        Finset.sum_pos' (fun k _ => neg_nonneg.mpr (hle k))
          ⟨k₀, Finset.mem_univ k₀, neg_pos.mpr hlt⟩
      rw [Finset.sum_neg_distrib] at hneg_sum; linarith
    linarith
  let U : Set ℝ := {t : ℝ | StrictNegDefOnHyperplane (Ht t)}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    rcases ht₀ with ⟨w, hw⟩
    let K : Set (Fin n → ℝ) := {x | (∑ i : Fin n, x i ^ 2 = 1) ∧ (∑ i : Fin n, w i * x i = 0)}
    by_cases hK : K.Nonempty
    · have hK_closed : IsClosed K :=
        (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
      have hK_bounded : Bornology.IsBounded K := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
        refine ⟨1, fun x hx => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hsq : x i ^ 2 ≤ 1 := by
          have h1 := hx.1
          have hle : x i ^ 2 ≤ ∑ j : Fin n, x j ^ 2 :=
            Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
          linarith
        rw [Real.norm_eq_abs]; nlinarith [sq_abs (x i), abs_nonneg (x i)]
      have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bounded
      have hqf_cont : Continuous (fun x : Fin n → ℝ => qf (Ht t₀) x) := by unfold qf bilin; fun_prop
      obtain ⟨xmax, hxmax_mem, hxmax⟩ := hK_compact.exists_isMaxOn hK hqf_cont.continuousOn
      have hxmax_ne : xmax ≠ 0 := by
        intro h0; have h1 := hxmax_mem.1; rw [h0] at h1; simp at h1
      have hM_neg : qf (Ht t₀) xmax < 0 := hw xmax hxmax_ne hxmax_mem.2
      let L : ℝ := ∑ k : Fin n, (|e₀ k| + |v k|) * ∑ i : Fin n, ∑ j : Fin n, |hessian (deriv k Q) i j|
      have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun _ _ =>
        mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      let ε : ℝ := (-qf (Ht t₀) xmax) / (L + 1)
      have hε_pos : 0 < ε := div_pos (neg_pos.mpr hM_neg) (by linarith)
      refine ⟨ε, hε_pos, fun t ht => ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at ht
      refine ⟨w, fun x hx hwx => ?_⟩
      have hnorm2_pos : 0 < ∑ i : Fin n, x i ^ 2 := by
        have hne : ∃ i, x i ≠ 0 := by by_contra hall; push Not at hall; exact hx (funext hall)
        rcases hne with ⟨i₁, hi₁⟩
        exact Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨i₁, Finset.mem_univ i₁, sq_pos_of_ne_zero hi₁⟩
      let r : ℝ := Real.sqrt (∑ i : Fin n, x i ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm2_pos
      let x' : Fin n → ℝ := fun i => x i / r
      have hx'_mem : x' ∈ K := by
        constructor
        · have : ∀ i, x' i ^ 2 = x i ^ 2 / r ^ 2 := fun i => by dsimp [x']; ring
          simp_rw [this, ← Finset.sum_div]
          have hr2 : r ^ 2 = ∑ i : Fin n, x i ^ 2 := Real.sq_sqrt (le_of_lt hnorm2_pos)
          rw [hr2, div_self (ne_of_gt hnorm2_pos)]
        · have : ∀ i, w i * x' i = (w i * x i) / r := fun i => by dsimp [x']; ring
          simp_rw [this, ← Finset.sum_div, hwx, zero_div]
      have hdiff_le : qf (Ht t) x' - qf (Ht t₀) x' ≤ |t - t₀| * L := by
        have hclamp_lip : |clamp t - clamp t₀| ≤ |t - t₀| := by
          dsimp [clamp]
          have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
            simp only [min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
              linarith [le_abs_self (a - b), neg_le_abs (a - b)]
          have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
            simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
              linarith [le_abs_self (a - b), neg_le_abs (a - b)]
          exact (hmax (min 1 t) (min 1 t₀)).trans (hmin t t₀)
        have hx'_abs : ∀ i, |x' i| ≤ 1 := fun i => by
          have h1 := hx'_mem.1
          have hle : x' i ^ 2 ≤ ∑ j : Fin n, x' j ^ 2 :=
            Finset.single_le_sum (f := fun j => x' j ^ 2) (fun j _ => sq_nonneg (x' j)) (Finset.mem_univ i)
          nlinarith [sq_abs (x' i), abs_nonneg (x' i)]
        calc qf (Ht t) x' - qf (Ht t₀) x'
            = ∑ k : Fin n, (vt t k - vt t₀ k) * qf (hessian (deriv k Q)) x' := by
              simp only [Ht, qf_dirDeriv, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ ∑ k : Fin n, |vt t k - vt t₀ k| * ∑ i : Fin n, ∑ j : Fin n, |hessian (deriv k Q) i j| := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hqf_bound : |qf (hessian (deriv k Q)) x'| ≤
                  ∑ i : Fin n, ∑ j : Fin n, |hessian (deriv k Q) i j| := by
                unfold qf bilin
                calc |∑ i, ∑ j, x' i * hessian (deriv k Q) i j * x' j|
                    ≤ ∑ i, |∑ j, x' i * hessian (deriv k Q) i j * x' j| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ i, ∑ j, |x' i * hessian (deriv k Q) i j * x' j| :=
                      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ i, ∑ j, |hessian (deriv k Q) i j| := by
                      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                      rw [abs_mul, abs_mul]
                      have hi := hx'_abs i; have hj := hx'_abs j
                      have h1 : |x' i| * |hessian (deriv k Q) i j| ≤ 1 * |hessian (deriv k Q) i j| :=
                        mul_le_mul_of_nonneg_right hi (abs_nonneg _)
                      have h2 : |x' i| * |hessian (deriv k Q) i j| * |x' j| ≤
                          |x' i| * |hessian (deriv k Q) i j| * 1 :=
                        mul_le_mul_of_nonneg_left hj (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                      linarith
              calc (vt t k - vt t₀ k) * qf (hessian (deriv k Q)) x'
                  ≤ |(vt t k - vt t₀ k) * qf (hessian (deriv k Q)) x'| := le_abs_self _
                _ = |vt t k - vt t₀ k| * |qf (hessian (deriv k Q)) x'| := abs_mul _ _
                _ ≤ |vt t k - vt t₀ k| * ∑ i, ∑ j, |hessian (deriv k Q) i j| :=
                    mul_le_mul_of_nonneg_left hqf_bound (abs_nonneg _)
          _ ≤ |t - t₀| * L := by
              dsimp only [L]; rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun k _ => ?_
              have hvt_lip : |vt t k - vt t₀ k| ≤ |t - t₀| * (|e₀ k| + |v k|) := by
                have hdiff : vt t k - vt t₀ k = (clamp t - clamp t₀) * (v k - e₀ k) := by
                  dsimp [vt]; ring
                rw [hdiff, abs_mul]
                have hve : |v k - e₀ k| ≤ |e₀ k| + |v k| := by
                  calc |v k - e₀ k| ≤ |v k| + |e₀ k| := abs_sub _ _
                    _ = |e₀ k| + |v k| := add_comm _ _
                calc |clamp t - clamp t₀| * |v k - e₀ k|
                    ≤ |t - t₀| * |v k - e₀ k| := mul_le_mul_of_nonneg_right hclamp_lip (abs_nonneg _)
                  _ ≤ |t - t₀| * (|e₀ k| + |v k|) := mul_le_mul_of_nonneg_left hve (abs_nonneg _)
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hvt_lip
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hqf_x'_neg : qf (Ht t) x' < 0 := by
        have hmax : qf (Ht t₀) x' ≤ qf (Ht t₀) xmax := hxmax hx'_mem
        have hltL : |t - t₀| * L < -qf (Ht t₀) xmax := by
          have : |t - t₀| * (L + 1) < -qf (Ht t₀) xmax := by
            have := (lt_div_iff₀ (by linarith : 0 < L + 1)).mp ht; linarith
          nlinarith [abs_nonneg (t - t₀)]
        linarith
      have hscale : qf (Ht t) x = r ^ 2 * qf (Ht t) x' := by
        unfold qf bilin; simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp [x']; field_simp [ne_of_gt hr_pos]
      rw [hscale]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hr_pos) hqf_x'_neg
    · refine ⟨1, zero_lt_one, fun t _ => ⟨w, fun x hx hwx => ?_⟩⟩
      exfalso
      have hnorm2_pos : 0 < ∑ i : Fin n, x i ^ 2 := by
        have hne : ∃ i, x i ≠ 0 := by by_contra hall; push Not at hall; exact hx (funext hall)
        rcases hne with ⟨i₁, hi₁⟩
        exact Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨i₁, Finset.mem_univ i₁, sq_pos_of_ne_zero hi₁⟩
      let r : ℝ := Real.sqrt (∑ i : Fin n, x i ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm2_pos
      refine hK ⟨fun i => x i / r, ?_, ?_⟩
      · have : ∀ i, (x i / r) ^ 2 = x i ^ 2 / r ^ 2 := fun i => by ring
        simp_rw [this, ← Finset.sum_div]
        have hr2 : r ^ 2 = ∑ i : Fin n, x i ^ 2 := Real.sq_sqrt (le_of_lt hnorm2_pos)
        rw [hr2, div_self (ne_of_gt hnorm2_pos)]
      · have : ∀ i, w i * (x i / r) = (w i * x i) / r := fun i => by ring
        simp_rw [this, ← Finset.sum_div, hwx, zero_div]
  have hUc_open : IsOpen Uᶜ := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    let wt : ℝ → Fin n → ℝ := fun t j => ∑ i : Fin n, vt t i * Ht t i j
    have hwt_v_pos : ∀ t, 0 < ∑ j : Fin n, wt t j * vt t j := fun t => by
      rcases hvt_pos_ex t with ⟨j₀, hj₀⟩
      have hwt_pos : ∀ j, 0 < wt t j := fun j =>
        Finset.sum_pos' (fun i _ => mul_nonneg (hvt_nonneg t i) (le_of_lt (hHt_pos t i j)))
          ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hHt_pos t j₀ j)⟩
      exact Finset.sum_pos' (fun j _ => mul_nonneg (le_of_lt (hwt_pos j)) (hvt_nonneg t j))
        ⟨j₀, Finset.mem_univ j₀, mul_pos (hwt_pos j₀) hj₀⟩
    have hex_pos : ∃ x₀ : Fin n → ℝ, (∑ j : Fin n, wt t₀ j * x₀ j = 0) ∧ 0 < qf (Ht t₀) x₀ := by
      by_contra hno
      push Not at hno
      have hnot_strict : ¬ (∀ x : Fin n → ℝ, x ≠ 0 → (∑ j, wt t₀ j * x j = 0) → qf (Ht t₀) x < 0) :=
        fun h => ht₀ ⟨wt t₀, h⟩
      push Not at hnot_strict
      rcases hnot_strict with ⟨x₀, hx₀_ne, hx₀_ker, hx₀_ge⟩
      have hx₀_eq0 : qf (Ht t₀) x₀ = 0 := le_antisymm (hno x₀ hx₀_ker) hx₀_ge
      have horth_ker : ∀ y : Fin n → ℝ, (∑ j : Fin n, wt t₀ j * y j = 0) →
          bilin (Ht t₀) y x₀ = 0 := by
        intro y hy_ker
        by_contra ha_ne
        let a : ℝ := bilin (Ht t₀) y x₀
        let b : ℝ := qf (Ht t₀) y
        let s : ℝ := a / (|b| + 1)
        let z : Fin n → ℝ := fun i => x₀ i + s * y i
        have hz_ker : ∑ j : Fin n, wt t₀ j * z j = 0 := by
          have : ∀ j, wt t₀ j * z j = wt t₀ j * x₀ j + s * (wt t₀ j * y j) := fun j => by dsimp [z]; ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hx₀_ker, hy_ker]; ring
        have hz_le : qf (Ht t₀) z ≤ 0 := hno z hz_ker
        have hz_exp : qf (Ht t₀) z = qf (Ht t₀) x₀ + 2 * s * a + s ^ 2 * b := by
          unfold qf bilin
          have hterm : ∀ i j, z i * Ht t₀ i j * z j =
              x₀ i * Ht t₀ i j * x₀ j + s * (y i * Ht t₀ i j * x₀ j) +
              s * (x₀ i * Ht t₀ i j * y j) + s ^ 2 * (y i * Ht t₀ i j * y j) := fun i j => by
            dsimp [z]; ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hsym : ∑ i, ∑ j, x₀ i * Ht t₀ i j * y j = a := by
            dsimp only [a, bilin]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hHt_symm t₀ j i]; ring
          rw [hsym]; dsimp only [a, b, qf, bilin]; ring
        rw [hx₀_eq0, zero_add] at hz_exp
        have hpos_val : 0 < 2 * s * a + s ^ 2 * b := by
          have hden : 0 < |b| + 1 := by positivity
          have hnum : 0 < 2 * (|b| + 1) + b := by linarith [neg_le_abs b]
          have heq : 2 * s * a + s ^ 2 * b = a ^ 2 / (|b| + 1) ^ 2 * (2 * (|b| + 1) + b) := by
            dsimp only [s]; field_simp [ne_of_gt hden]
          rw [heq]
          exact mul_pos (div_pos (sq_pos_of_ne_zero ha_ne) (sq_pos_of_pos hden)) hnum
        linarith
      apply hHt_nonsing t₀ x₀ hx₀_ne
      intro i
      let ei : Fin n → ℝ := fun r => if r = i then 1 else 0
      let c : ℝ := (∑ j, wt t₀ j * ei j) / (∑ j, wt t₀ j * vt t₀ j)
      let y : Fin n → ℝ := fun r => ei r - c * vt t₀ r
      have hy_ker : ∑ j : Fin n, wt t₀ j * y j = 0 := by
        have : ∀ j, wt t₀ j * y j = wt t₀ j * ei j - c * (wt t₀ j * vt t₀ j) := fun j => by
          dsimp [y]; ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp only [c]; rw [div_mul_cancel₀ _ (ne_of_gt (hwt_v_pos t₀))]; ring
      have hy0 := horth_ker y hy_ker
      have hv0 : bilin (Ht t₀) (vt t₀) x₀ = 0 := by
        unfold bilin
        have : ∑ r : Fin n, ∑ j : Fin n, vt t₀ r * Ht t₀ r j * x₀ j =
            ∑ j : Fin n, wt t₀ j * x₀ j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [wt]; rw [Finset.sum_mul]
        rw [this, hx₀_ker]
      have hei0 : bilin (Ht t₀) ei x₀ = ∑ j : Fin n, Ht t₀ i j * x₀ j := by
        unfold bilin
        have : ∀ r : Fin n, ∑ j : Fin n, ei r * Ht t₀ r j * x₀ j =
            if r = i then ∑ j : Fin n, Ht t₀ i j * x₀ j else 0 := by
          intro r; dsimp [ei]; split_ifs with h
          · subst h; simp
          · simp
        simp_rw [this]; simp
      have hdecomp : bilin (Ht t₀) y x₀ = bilin (Ht t₀) ei x₀ - c * bilin (Ht t₀) (vt t₀) x₀ := by
        unfold bilin
        have : ∀ r j, y r * Ht t₀ r j * x₀ j =
            ei r * Ht t₀ r j * x₀ j - c * (vt t₀ r * Ht t₀ r j * x₀ j) := fun r j => by
          dsimp [y]; ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hdecomp, hei0, hv0, mul_zero, sub_zero] at hy0
      exact hy0
    rcases hex_pos with ⟨x₀, hx₀_ker, hx₀_pos⟩
    let xt : ℝ → Fin n → ℝ := fun t j =>
      x₀ j - ((∑ r : Fin n, wt t r * x₀ r) / (∑ r : Fin n, wt t r * vt t r)) * vt t j
    have hxt_t0 : xt t₀ = x₀ := by
      funext j; dsimp [xt]; rw [hx₀_ker, zero_div, zero_mul, sub_zero]
    have hxt_ker : ∀ t, ∑ j : Fin n, wt t j * xt t j = 0 := fun t => by
      have : ∀ j, wt t j * xt t j = wt t j * x₀ j -
          ((∑ r, wt t r * x₀ r) / (∑ r, wt t r * vt t r)) * (wt t j * vt t j) := fun j => by
        dsimp [xt]; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [div_mul_cancel₀ _ (ne_of_gt (hwt_v_pos t))]; ring
    have hHt_cont : ∀ i j, Continuous (fun t => Ht t i j) := fun i j => by
      dsimp only [Ht, hessian_dirDeriv]; fun_prop
    have hwt_cont : ∀ j, Continuous (fun t => wt t j) := fun j => by
      dsimp only [wt]; fun_prop
    have hxt_cont : ∀ j, Continuous (fun t => xt t j) := fun j => by
      dsimp only [xt]
      have hden : ∀ t, ∑ r : Fin n, wt t r * vt t r ≠ 0 := fun t => ne_of_gt (hwt_v_pos t)
      fun_prop (disch := assumption)
    have hphi_cont : Continuous (fun t => qf (Ht t) (xt t)) := by
      unfold qf bilin; fun_prop
    have hphi_open : IsOpen {t : ℝ | 0 < qf (Ht t) (xt t)} :=
      isOpen_lt continuous_const hphi_cont
    have ht₀_mem : t₀ ∈ {t : ℝ | 0 < qf (Ht t) (xt t)} := by
      change 0 < qf (Ht t₀) (xt t₀); rw [hxt_t0]; exact hx₀_pos
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hphi_open t₀ ht₀_mem
    refine ⟨ε, hε_pos, fun t ht => ?_⟩
    have hpos_t : 0 < qf (Ht t) (xt t) := hball ht
    intro ht_U
    have hxt_ne : xt t ≠ 0 := by intro h0; rw [h0] at hpos_t; simp [qf, bilin] at hpos_t
    have hneg_t : qf (Ht t) (xt t) < 0 := by
      apply strictNegDef_of_v (Ht t) (hHt_symm t) (hHt_pos t) ht_U (vt t)
        (hvt_nonneg t) (hvt_pos_ex t) (xt t) hxt_ne
      unfold bilin
      have : ∑ i : Fin n, ∑ j : Fin n, vt t i * Ht t i j * xt t j =
          ∑ j : Fin n, wt t j * xt t j := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [wt]; rw [Finset.sum_mul]
      rw [this, hxt_ker t]
    linarith
  have h0_mem : (0 : ℝ) ∈ U := by
    have hvt0 : vt 0 = e₀ := by funext i; dsimp [vt, clamp]; norm_num
    have hH0 : Ht 0 = hessian (deriv i₀ Q) := by
      funext i j; simp only [Ht, hvt0, hessian_dirDeriv, e₀]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    change StrictNegDefOnHyperplane (Ht 0); rw [hH0]; exact hSND i₀
  have h1_mem : (1 : ℝ) ∈ U := by
    by_contra h1_not
    have hconn := isPreconnected_Icc (a := (0 : ℝ)) (b := 1) U Uᶜ hU_open hUc_open
      (fun t _ => by by_cases h : t ∈ U <;> [exact Or.inl h; exact Or.inr h])
      ⟨0, ⟨le_rfl, zero_le_one⟩, h0_mem⟩
      ⟨1, ⟨zero_le_one, le_rfl⟩, h1_not⟩
    rcases hconn with ⟨t, _, htU, htUc⟩
    exact htUc htU
  have hvt1 : vt 1 = v := by funext i; dsimp [vt, clamp]; norm_num
  have hH1 : Ht 1 = hessian (dirDeriv v Q) := by simp only [Ht, hvt1]
  rw [← hH1]; exact h1_mem

lemma strictNegDef_iterDirDeriv {n : ℕ} (hn : 0 < n) :
    ∀ {k : ℕ} (T : SymTensor (2 + k) n),
      (∀ a, 0 < T.coeff a) →
      (∀ b : Fin k → Fin n, StrictNegDefOnHyperplane (hessian (iterDeriv b T))) →
      ∀ (v : Fin n → ℝ), (∀ i, 0 < v i) →
        StrictNegDefOnHyperplane (hessian (iterDirDeriv k v T))
  | 0, T, _, hSND, _, _ => hSND Fin.elim0
  | k + 1, T, hpos, hSND, v, hv => by
      change StrictNegDefOnHyperplane (hessian (iterDirDeriv k v (dirDeriv v T)))
      apply strictNegDef_iterDirDeriv hn (dirDeriv v T)
      · exact dirDeriv_coeff_pos v (fun i => le_of_lt (hv i)) ⟨⟨0, hn⟩, hv ⟨0, hn⟩⟩ T hpos
      · intro b
        have hcast : 3 + k = 2 + (k + 1) := by omega
        let S : SymTensor (3 + k) n := T.cast hcast.symm
        have hdir_eq : dirDeriv v T = dirDeriv v (S.cast (by omega : 3 + k = (2 + k) + 1)) := by
          dsimp only [S]
          rw [SymTensor.cast_cast]
          rfl
        rw [hdir_eq, iterDeriv_dirDeriv (d := 2) b v S]
        apply strictNegDef_dirDeriv_three hn (iterDeriv (d := 3) b S)
        · exact iterDeriv_coeff_pos b S (SymTensor.cast_coeff_pos hcast.symm T hpos)
        · intro c
          rw [deriv_iterDeriv (d := 2) c b S]
          have hback : S.cast (by omega : (2 + 1) + k = 2 + (k + 1)) = T := by
            dsimp only [S]; rw [SymTensor.cast_cast]; rfl
          rw [hback]
          exact hSND (Fin.cons c b)
        · exact hv
      · exact hv

/-! ## 5. Bivariate 2×2 Minor, Pascal Slice Identity, and ULC Limit -/

/-- From `AtMostOnePosEig H` on a positive-entry symmetric matrix `H`, any two nonzero
    nonnegative vectors `a, b` satisfy `(aᵀ H a)(bᵀ H b) ≤ (aᵀ H b)²`. -/
lemma two_by_two_det_nonpos {n : ℕ} (H : Fin n → Fin n → ℝ)
    (hHsymm : ∀ i j, H i j = H j i) (hHpos : ∀ i j, 0 < H i j)
    (hAM : AtMostOnePosEig H)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hane : ∃ i, 0 < a i)
    (hb : ∀ i, 0 ≤ b i) (hbne : ∃ i, 0 < b i) :
    qf H a * qf H b ≤ (bilin H a b) ^ 2 := by
  rcases hAM with ⟨w, hw⟩
  have hpos_qf : ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) → (∃ i, 0 < u i) → 0 < qf H u := by
    intro u hu ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hu i) (le_of_lt (hHpos i j))) (hu j))
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ =>
        mul_nonneg (mul_nonneg (hu i₀) (le_of_lt (hHpos i₀ j))) (hu j))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (mul_pos hi₀ (hHpos i₀ i₀)) hi₀⟩⟩
  have haHa : 0 < qf H a := hpos_qf a ha hane
  have hbHb : 0 < qf H b := hpos_qf b hb hbne
  let α : ℝ := ∑ i : Fin n, w i * a i
  let β : ℝ := ∑ i : Fin n, w i * b i
  have hα_ne : α ≠ 0 := by intro h0; linarith [hw a h0]
  let x : Fin n → ℝ := fun i => β * a i - α * b i
  have hwx : ∑ i : Fin n, w i * x i = 0 := by
    have : ∀ i, w i * x i = β * (w i * a i) - α * (w i * b i) := fun i => by dsimp [x]; ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change β * α - α * β = 0; ring
  have hxHx : qf H x ≤ 0 := hw x hwx
  have hexp : qf H x = β ^ 2 * qf H a - 2 * α * β * bilin H a b + α ^ 2 * qf H b := by
    unfold qf bilin
    have hterm : ∀ i j, x i * H i j * x j =
        β ^ 2 * (a i * H i j * a j) - α * β * (a i * H i j * b j) -
        α * β * (b i * H i j * a j) + α ^ 2 * (b i * H i j * b j) := fun i j => by dsimp [x]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsym : ∑ i, ∑ j, b i * H i j * a j = ∑ i, ∑ j, a i * H i j * b j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hHsymm j i]; ring
    rw [hsym]; ring
  have hsq : (β * qf H a - α * bilin H a b) ^ 2 + α ^ 2 * (qf H a * qf H b - (bilin H a b) ^ 2) =
      qf H a * qf H x := by rw [hexp]; ring
  have hnonpos : qf H a * qf H x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt haHa) hxHx
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα_ne
  nlinarith [sq_nonneg (β * qf H a - α * bilin H a b)]

/-- Exact scalar slice sum: apply `p` copies of `deriv u` and `q` copies of `dirDeriv e_rest`
    to `T : SymTensor (q + p) n` and read off the 0-tensor scalar. -/
def sliceScalar {n : ℕ} (u : Fin n) (q p : ℕ) (T : SymTensor (q + p) n) : ℝ :=
  let e_rest : Fin n → ℝ := fun z => if z = u then 0 else 1
  (iterDirDeriv (d := 0) q e_rest
    ((iterDeriv (d := q) (fun _ : Fin p => u) T).cast (by omega : q = 0 + q))).coeff Fin.elim0

/-- Helper: `iterDeriv` commutes with `smulSumTensor`. -/
lemma iterDeriv_dirDeriv_as_smulSum {d n : ℕ} :
    ∀ {r : ℕ} (b : Fin r → Fin n) (v : Fin n → ℝ) (S : SymTensor ((d + r) + 1) n),
      iterDeriv (d := d) b (dirDeriv v S) =
      smulSumTensor v (fun z => iterDeriv (d := d) b (deriv z S))
  | 0, _, _, _ => rfl
  | r + 1, b, v, S => by
    change iterDeriv (d := d) (fun i => b i.succ) (deriv (b 0) (dirDeriv v S)) =
      smulSumTensor v (fun z => iterDeriv (d := d) (fun i => b i.succ) (deriv (b 0) (deriv z S)))
    rw [deriv_dirDeriv (b 0) v S, iterDeriv_dirDeriv_as_smulSum (fun i => b i.succ) v (deriv (b 0) S)]
    ext a
    simp only [smulSumTensor]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [deriv_comm (b 0) z S]

/-- Helper: merging two consecutive `iterDeriv` calls into `Fin.append`. -/
lemma iterDeriv_append {d n : ℕ} :
    ∀ {k₁ k₂ : ℕ} (c₁ : Fin k₁ → Fin n) (c₂ : Fin k₂ → Fin n) (S : SymTensor ((d + k₁) + k₂) n),
      iterDeriv (d := d) c₁ (iterDeriv (d := d + k₁) c₂ S) =
      iterDeriv (d := d) (Fin.append c₂ c₁) (S.cast (by omega : (d + k₁) + k₂ = d + (k₂ + k₁)))
  | k₁, 0, c₁, c₂, S => by
    have hk : k₁ = 0 + k₁ := (Nat.zero_add k₁).symm
    change iterDeriv (d := d) c₁ S = _
    rw [SymTensor.iterDeriv_cast_idx hk c₁ S]
    have hfun : (fun i : Fin (0 + k₁) => c₁ (Fin.cast hk.symm i)) = Fin.append c₂ c₁ := by
      funext i; simp [Fin.append, Fin.addCases]
    rw [hfun]
  | k₁, k₂ + 1, c₁, c₂, S => by
    change iterDeriv (d := d) c₁ (iterDeriv (d := d + k₁) (fun i => c₂ i.succ) (deriv (c₂ 0) S)) = _
    rw [iterDeriv_append c₁ (fun i => c₂ i.succ) (deriv (c₂ 0) S)]
    have hk : (k₂ + 1) + k₁ = (k₂ + k₁) + 1 := by omega
    rw [SymTensor.iterDeriv_cast_idx hk (Fin.append c₂ c₁)]
    rw [SymTensor.cast_cast]
    change iterDeriv (d := d) (Fin.append (fun i => c₂ i.succ) c₁)
        ((deriv (c₂ 0) S).cast (by omega : (d + k₁) + k₂ = d + (k₂ + k₁))) =
      iterDeriv (d := d) (fun i => Fin.append c₂ c₁ (Fin.cast hk.symm i.succ))
        (deriv (Fin.append c₂ c₁ (Fin.cast hk.symm 0))
          (S.cast (by omega : (d + k₁) + (k₂ + 1) = (d + (k₂ + k₁)) + 1)))
    have h0 : Fin.append c₂ c₁ (Fin.cast hk.symm 0) = c₂ 0 := by
      have hlt : (Fin.cast hk.symm (0 : Fin ((k₂ + k₁) + 1))).val < k₂ + 1 := by simp
      simp only [Fin.append, Fin.addCases, hlt, ↓reduceDIte]
      congr 1
    have hs : (fun i : Fin (k₂ + k₁) => Fin.append c₂ c₁ (Fin.cast hk.symm i.succ)) =
        Fin.append (fun i => c₂ i.succ) c₁ := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have hlt : (Fin.cast hk.symm (Fin.castAdd k₁ j).succ).val < k₂ + 1 := by simp
        simp only [Fin.append, Fin.addCases, Fin.val_castAdd, j.isLt, ↓reduceDIte, hlt]
        congr 1
      · have heq : Fin.cast hk.symm (Fin.natAdd k₂ j).succ = Fin.natAdd (k₂ + 1) j := by
          apply Fin.ext; simp; omega
        rw [heq, Fin.append_right, Fin.append_right]
    rw [h0, hs, SymTensor.deriv_cast (by omega : (d + k₁) + k₂ = d + (k₂ + k₁)) (c₂ 0) S]

/-- Pascal's identity proof that `(q + p).choose p * sliceScalar u q p T = ∑_{cnt a u = p} T.coeff a`. -/
lemma choose_mul_sliceScalar {n : ℕ} (u : Fin n) :
    ∀ (m : ℕ) (q p : ℕ) (_hm : q + p = m) (T : SymTensor (q + p) n),
      (((q + p).choose p : ℕ) : ℝ) * sliceScalar u q p T =
      ∑ a : Fin (q + p) → Fin n, if cnt a u = p then T.coeff a else 0 := by
  intro m; induction m with
  | zero =>
    intro q p hm T
    have hq : q = 0 := by omega
    have hp : p = 0 := by omega
    subst hq; subst hp
    simp only [Nat.choose_self, Nat.cast_one, one_mul, sliceScalar, iterDeriv, iterDirDeriv]
    rw [Finset.sum_eq_single Fin.elim0]
    · have : cnt (Fin.elim0 : Fin 0 → Fin n) u = 0 := by simp [cnt]
      simp [this, SymTensor.cast_rfl]
    · intro a _ hne; exfalso; exact hne (funext fun i => Fin.elim0 i)
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    intro q p hm T
    cases p with
    | zero =>
      have hq : q = m + 1 := by omega
      subst hq
      simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      have hzero : ∀ {r : ℕ} (S : SymTensor r n),
          sliceScalar u r 0 S = ∑ a : Fin r → Fin n, if cnt a u = 0 then S.coeff a else 0 := by
        intro r; induction r with
        | zero =>
          intro S; simp only [sliceScalar, iterDeriv, iterDirDeriv]
          rw [Finset.sum_eq_single Fin.elim0]
          · simp [cnt, SymTensor.cast_rfl]
          · intro a _ hne; exfalso; exact hne (funext fun i => Fin.elim0 i)
          · intro h; exact absurd (Finset.mem_univ _) h
        | succ r ihr =>
          intro S
          let e_rest : Fin n → ℝ := fun z => if z = u then 0 else 1
          have hstep : sliceScalar u (r + 1) 0 S =
              ∑ z : Fin n, e_rest z * sliceScalar u r 0 (deriv z S) := by
            dsimp only [sliceScalar, iterDeriv]
            change (iterDirDeriv (d := 0) r e_rest
              (dirDeriv e_rest (S.cast (by omega : r + 1 = 0 + (r + 1))))).coeff Fin.elim0 = _
            have h0r : r = 0 + r := by omega
            have hdir : dirDeriv e_rest (S.cast (by omega : r + 1 = 0 + (r + 1))) =
                smulSumTensor e_rest (fun z => (deriv z S).cast h0r) := by
              rw [dirDeriv_eq_smulSumTensor]
              congr 1; funext z
              exact (SymTensor.deriv_cast h0r z S).symm
            rw [hdir, iterDirDeriv_smulSumTensor]
          rw [hstep]
          simp_rw [ihr]
          let e : (Fin n × (Fin r → Fin n)) ≃ (Fin (r + 1) → Fin n) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun a => (a 0, fun i => a i.succ)
              left_inv := fun p => by ext <;> simp
              right_inv := fun a => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
          rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hzu : z = u
          · subst hzu
            simp only [e_rest, ↓reduceIte, zero_mul]
            symm; apply Finset.sum_eq_zero; intro b _
            have hcnt : cnt (e (z, b)) z ≠ 0 := by
              change cnt (Fin.cons z b) z ≠ 0; rw [cnt_cons]; simp
            simp [hcnt]
          · simp only [e_rest, hzu, ↓reduceIte, one_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hcnt : cnt (Fin.cons z b) u = cnt b u := by rw [cnt_cons]; simp [hzu]
            simp only [e, Equiv.coe_fn_mk, hcnt, deriv]
      exact hzero T
    | succ p =>
      cases q with
      | zero =>
        simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul]
        have hall : ∀ (k : ℕ) (S : SymTensor (0 + k) n),
            (iterDeriv (d := 0) (fun _ : Fin k => u) S).coeff Fin.elim0 =
            S.coeff (fun _ => u) := by
          intro k; induction k with
          | zero =>
            intro S; change S.coeff Fin.elim0 = S.coeff (fun _ => u)
            congr 1; funext i; exact Fin.elim0 i
          | succ k ihk =>
            intro S
            change (iterDeriv (d := 0) (fun _ : Fin k => u) (deriv u S)).coeff Fin.elim0 = _
            rw [ihk (deriv u S)]
            simp only [deriv]
            congr 1; funext i; refine Fin.cases ?_ ?_ i <;> simp
        have hslice : sliceScalar u 0 (p + 1) T = T.coeff (fun _ => u) := by
          dsimp only [sliceScalar, iterDirDeriv]
          rw [SymTensor.cast_rfl]
          exact hall (p + 1) T
        rw [hslice]
        symm
        rw [Finset.sum_eq_single (fun _ : Fin (0 + (p + 1)) => u)]
        · have hcnt : cnt (fun _ : Fin (0 + (p + 1)) => u) u = p + 1 := by simp [cnt]
          simp [hcnt]
        · intro a _ hane
          have hlt : cnt a u < p + 1 := by
            have hne : ∃ r, a r ≠ u := by by_contra h; push Not at h; exact hane (funext h)
            rcases hne with ⟨r₀, hr₀⟩
            have hss : Finset.univ.filter (fun r => a r = u) ⊂ Finset.univ := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
              have : r₀ ∈ Finset.univ.filter (fun r => a r = u) := h.symm ▸ Finset.mem_univ r₀
              exact hr₀ (Finset.mem_filter.mp this).2
            have := Finset.card_lt_card hss
            simp only [Finset.card_univ, Fintype.card_fin] at this
            unfold cnt; omega
          have hne : cnt a u ≠ p + 1 := by omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ q =>
        let e : (Fin n × (Fin ((q + 1) + p) → Fin n)) ≃ (Fin ((q + 1) + (p + 1)) → Fin n) :=
          { toFun := fun x => Fin.cons x.1 x.2
            invFun := fun a => (a 0, fun i => a i.succ)
            left_inv := fun x => by ext <;> simp
            right_inv := fun a => by funext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
        have hsplit_u :
            ∑ z : Fin n, ∑ b : Fin ((q + 1) + p) → Fin n,
              (if cnt (e (z, b)) u = p + 1 then T.coeff (e (z, b)) else 0) =
            (∑ b : Fin ((q + 1) + p) → Fin n, if cnt b u = p then (deriv u T).coeff b else 0) +
            ∑ z ∈ Finset.univ.filter (fun z => z ≠ u),
              ∑ b : Fin ((q + 1) + p) → Fin n, if cnt b u = p + 1 then (deriv z T).coeff b else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          congr 1
          · refine Finset.sum_congr rfl fun b _ => ?_
            have hcnt : cnt (Fin.cons u b) u = 1 + cnt b u := by rw [cnt_cons]; simp
            have hiff : (cnt (Fin.cons u b) u = p + 1) ↔ (cnt b u = p) := by omega
            simp only [e, Equiv.coe_fn_mk, deriv, hiff]
          · have her : Finset.univ.erase u = Finset.univ.filter (fun z => z ≠ u) := by
              ext z; simp
            rw [her]
            refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun b _ => ?_
            have hzu : z ≠ u := (Finset.mem_filter.mp hz).2
            have hcnt : cnt (Fin.cons z b) u = cnt b u := by rw [cnt_cons]; simp [hzu]
            simp only [e, Equiv.coe_fn_mk, deriv, hcnt]
        rw [hsplit_u]
        have h1 := ih (q + 1) p (by omega) (deriv u T)
        rw [← h1]
        have hcast_qp : (q + 1) + p = q + (p + 1) := by omega
        have h2 : ∀ z : Fin n,
            (∑ b : Fin ((q + 1) + p) → Fin n, if cnt b u = p + 1 then (deriv z T).coeff b else 0) =
            (((q + (p + 1)).choose (p + 1) : ℕ) : ℝ) * sliceScalar u q (p + 1) ((deriv z T).cast hcast_qp) := by
          intro z
          rw [ih q (p + 1) (by omega) ((deriv z T).cast hcast_qp), SymTensor.cast_sum_cnt]
        simp_rw [h2, ← Finset.mul_sum]
        have hsu : sliceScalar u (q + 1) p (deriv u T) = sliceScalar u (q + 1) (p + 1) T := rfl
        have hsz : ∑ z ∈ Finset.univ.filter (fun z => z ≠ u),
            sliceScalar u q (p + 1) ((deriv z T).cast hcast_qp) =
            sliceScalar u (q + 1) (p + 1) T := by
          let e_rest : Fin n → ℝ := fun z => if z = u then 0 else 1
          have hsum_all :
              ∑ z ∈ Finset.univ.filter (fun z => z ≠ u), sliceScalar u q (p + 1) ((deriv z T).cast hcast_qp) =
              ∑ z : Fin n, e_rest z * sliceScalar u q (p + 1) ((deriv z T).cast hcast_qp) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hzu : z = u
            · simp [e_rest, hzu]
            · simp [e_rest, hzu]
          rw [hsum_all]
          dsimp only [sliceScalar]
          have h0q : q = 0 + q := by omega
          have h0q1 : q + 1 = 0 + (q + 1) := by omega
          rw [← iterDirDeriv_smulSumTensor (d := 0) (k := q) e_rest
            (fun z => (iterDeriv (d := q) (fun _ : Fin (p + 1) => u) ((deriv z T).cast hcast_qp)).cast h0q)
            Fin.elim0]
          change (iterDirDeriv (d := 0) q e_rest _).coeff Fin.elim0 =
            (iterDirDeriv (d := 0) q e_rest
              (dirDeriv e_rest ((iterDeriv (d := q + 1) (fun _ : Fin (p + 1) => u) T).cast h0q1))).coeff Fin.elim0
          congr 2
          rw [← SymTensor.dirDeriv_cast h0q e_rest (iterDeriv (d := q + 1) (fun _ : Fin (p + 1) => u) T)]
          rw [← iterDeriv_dirDeriv (d := q) (fun _ : Fin (p + 1) => u) e_rest T]
          rw [iterDeriv_dirDeriv_as_smulSum]
          have hcast_smul : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (v : Fin n → ℝ) (f : Fin n → SymTensor d₁ n),
              (smulSumTensor v f).cast h = smulSumTensor v (fun z => (f z).cast h) := by
            intro d₁ d₂ h _ _; cases h; rfl
          rw [hcast_smul]
          congr 1; funext z
          rw [SymTensor.deriv_cast hcast_qp z T]
        rw [hsu, hsz]
        have hpascal : ((q + 1) + (p + 1)).choose (p + 1) =
            ((q + 1) + p).choose p + (q + (p + 1)).choose (p + 1) := by
          have heq1 : (q + 1) + (p + 1) = ((q + 1) + p) + 1 := by omega
          have heq2 : (q + 1) + p = q + (p + 1) := by omega
          rw [heq1, Nat.choose_succ_succ, heq2]
        rw [hpascal, Nat.cast_add]; ring

/-- Strictly positive & strictly log-concave ULC inequality via bivariate 2×2 projection! -/
theorem strict_ulc_ineq {m n : ℕ} (hn : 2 ≤ n) (p : Fin m → Fin n → ℝ)
    (hp : ∀ r j, 0 < p r j)
    (w : Fin n → ℕ → ℝ) (hw_pos : ∀ j k, 0 < w j k)
    (hw_slc : ∀ j k, w j k * w j (k + 2) < w j (k + 1) ^ 2)
    (u : Fin n) (s : ℕ) (hs : s + 2 ≤ m) :
    let T := tiltTensor w (baseTensor p)
    let M : ℕ → ℝ := fun k => ∑ a : Fin m → Fin n, if cnt a u = k then T.coeff a else 0
    (M s / (m.choose s : ℝ)) * (M (s + 2) / (m.choose (s + 2) : ℝ)) ≤
    (M (s + 1) / (m.choose (s + 1) : ℝ)) ^ 2 := by
  intro T M
  let b : ℕ := m - 2 - s
  have hmb : m = (2 + b) + s := by omega
  let T₀ : SymTensor ((2 + b) + s) n := T.cast hmb
  let Tb : SymTensor (2 + b) n := iterDeriv (d := 2 + b) (fun _ : Fin s => u) T₀
  have hT_pos : ∀ a, 0 < T.coeff a := fun a =>
    mul_pos (Finset.prod_pos fun z _ => hw_pos z _) (baseTensor_coeff_pos p hp a)
  have hT₀_pos : ∀ a, 0 < T₀.coeff a := SymTensor.cast_coeff_pos hmb T hT_pos
  have hTb_pos : ∀ a, 0 < Tb.coeff a := iterDeriv_coeff_pos (fun _ : Fin s => u) T₀ hT₀_pos
  have hTb_SND : ∀ c : Fin b → Fin n, StrictNegDefOnHyperplane (hessian (iterDeriv (d := 2) c Tb)) := by
    intro c
    rw [show Tb = iterDeriv (d := 2 + b) (fun _ : Fin s => u) T₀ from rfl]
    rw [iterDeriv_append c (fun _ : Fin s => u) T₀]
    let d_all : Fin (s + b) → Fin n := Fin.append (fun _ : Fin s => u) c
    have hm_all : m = 2 + (s + b) := by omega
    have hTcast : T₀.cast (by omega : (2 + b) + s = 2 + (s + b)) =
        tiltTensor w ((baseTensor p).cast hm_all) := by
      dsimp only [T₀, T]
      rw [SymTensor.cast_cast, SymTensor.cast_tiltTensor]
    rw [hTcast]
    have hEntry_eq : hessian (iterDeriv (d := 2) d_all (tiltTensor w ((baseTensor p).cast hm_all))) =
        fun i j => (∏ z : Fin n, w z (cnt d_all z + (if i = z then 1 else 0) + (if j = z then 1 else 0))) *
          hessian (iterDeriv (d := 2) d_all ((baseTensor p).cast hm_all)) i j := by
      funext i j; exact iterDeriv_tiltTensor_hessian d_all w ((baseTensor p).cast hm_all) i j
    rw [hEntry_eq]
    have hbase_pos : ∀ a, 0 < ((baseTensor p).cast hm_all).coeff a :=
      SymTensor.cast_coeff_pos hm_all (baseTensor p) (baseTensor_coeff_pos p hp)
    have hbase_RS : RealStable ((baseTensor p).cast hm_all) :=
      SymTensor.cast_realStable hm_all (baseTensor p) (realStable_baseTensor (by omega) p hp)
    have hAM : AtMostOnePosEig (hessian (iterDeriv (d := 2) d_all ((baseTensor p).cast hm_all))) :=
      atMostOnePosEig_of_realStable (by omega) _
        (iterDeriv_coeff_pos d_all _ hbase_pos)
        (realStable_iterDeriv d_all _ hbase_pos hbase_RS)
    exact strictNegDef_of_simultaneous_tilt _ (fun i j => iterDeriv_coeff_pos d_all _ hbase_pos ![i, j])
      hAM w (cnt d_all) hw_pos hw_slc
  -- Now apply `b` times `dirDeriv v_δ` for `v_δ z = if z = u then δ else 1`, and send `δ → 0⁺`!
  let eu : Fin n → ℝ := fun z => if z = u then 1 else 0
  let er : Fin n → ℝ := fun z => if z = u then 0 else 1
  have heu_nn : ∀ i, 0 ≤ eu i := fun i => by dsimp [eu]; split_ifs <;> norm_num
  have heu_ex : ∃ i, 0 < eu i := ⟨u, by simp [eu]⟩
  have her_nn : ∀ i, 0 ≤ er i := fun i => by dsimp [er]; split_ifs <;> norm_num
  have her_ex : ∃ i, 0 < er i := by
    have hne : ∃ j : Fin n, j ≠ u := by
      by_cases hu0 : u = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hu0]; intro h; simp [Fin.ext_iff] at h⟩
      · exact ⟨⟨0, by omega⟩, fun h => hu0 h.symm⟩
    rcases hne with ⟨j, hj⟩
    exact ⟨j, by simp [er, hj]⟩
  let vδ : ℝ → Fin n → ℝ := fun δ z => if z = u then δ else 1
  let Hδ : ℝ → Fin n → Fin n → ℝ := fun δ => hessian (iterDirDeriv b (vδ δ) Tb)
  have hdet_pos : ∀ δ : ℝ, 0 < δ → qf (Hδ δ) eu * qf (Hδ δ) er ≤ (bilin (Hδ δ) eu er) ^ 2 := by
    intro δ hδ
    have hvδ : ∀ i, 0 < vδ δ i := fun i => by dsimp [vδ]; split_ifs; exact hδ; exact zero_lt_one
    have hSND_δ := strictNegDef_iterDirDeriv (by omega) Tb hTb_pos hTb_SND (vδ δ) hvδ
    have hHδ_pos : ∀ i j, 0 < Hδ δ i j := by
      have hiter_pos : ∀ {d k : ℕ} (v : Fin n → ℝ), (∀ i, 0 < v i) → (S : SymTensor (d + k) n) →
          (∀ a, 0 < S.coeff a) → ∀ a, 0 < (iterDirDeriv k v S).coeff a := by
        intro d k; induction k with
        | zero => intro _ _ _ hS a; exact hS a
        | succ k ih =>
          intro v hv S hS a
          exact ih v hv (dirDeriv v S) (dirDeriv_coeff_pos v (fun i => le_of_lt (hv i)) ⟨u, hv u⟩ S hS) a
      exact fun i j => hiter_pos (vδ δ) hvδ Tb hTb_pos ![i, j]
    exact two_by_two_det_nonpos (Hδ δ) (hessian_symm _) hHδ_pos
      (atMostOnePosEig_of_strictNegDef hSND_δ) eu er heu_nn heu_ex her_nn her_ex
  -- Take limit as `δ = 1 / (k + 1 : ℝ) → 0`!
  have hHδ_cont : ∀ i j, Continuous (fun δ => Hδ δ i j) := by
    have hiter_cont : ∀ {d k : ℕ} (S : SymTensor (d + k) n) (a : Fin d → Fin n),
        Continuous (fun δ => (iterDirDeriv k (vδ δ) S).coeff a) := by
      intro d k; induction k with
      | zero => intro S a; change Continuous (fun _ : ℝ => S.coeff a); exact continuous_const
      | succ k ih =>
        intro S a
        change Continuous (fun δ => (iterDirDeriv k (vδ δ) (dirDeriv (vδ δ) S)).coeff a)
        have hstep : ∀ δ, (iterDirDeriv k (vδ δ) (dirDeriv (vδ δ) S)).coeff a =
            ∑ z : Fin n, vδ δ z * (iterDirDeriv k (vδ δ) (deriv z S)).coeff a := fun δ => by
          rw [dirDeriv_eq_smulSumTensor, iterDirDeriv_smulSumTensor]
        simp_rw [hstep]
        have hv_cont : ∀ z, Continuous (fun δ => vδ δ z) := fun z => by
          dsimp [vδ]; split_ifs <;> fun_prop
        have hterm_cont : ∀ z, Continuous (fun δ => vδ δ z * (iterDirDeriv k (vδ δ) (deriv z S)).coeff a) :=
          fun z => (hv_cont z).mul (ih (deriv z S) a)
        fun_prop
    exact fun i j => hiter_cont Tb ![i, j]
  have hdet0 : qf (Hδ 0) eu * qf (Hδ 0) er ≤ (bilin (Hδ 0) eu er) ^ 2 := by
    have hL_cont : Continuous (fun δ => qf (Hδ δ) eu * qf (Hδ δ) er) := by
      unfold qf bilin; fun_prop
    have hR_cont : Continuous (fun δ => (bilin (Hδ δ) eu er) ^ 2) := by
      unfold bilin; fun_prop
    have htend0 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hL_t := (hL_cont.tendsto 0).comp htend0
    have hR_t := (hR_cont.tendsto 0).comp htend0
    refine le_of_tendsto_of_tendsto hL_t hR_t (Filter.Eventually.of_forall fun k => ?_)
    exact hdet_pos ((k : ℝ) + 1)⁻¹ (by positivity)
  -- Identify `qf (Hδ 0) eu`, `bilin (Hδ 0) eu er`, `qf (Hδ 0) er` with `sliceScalar`!
  have hv0 : vδ 0 = er := by funext z; simp [vδ, er]
  have hH0 : Hδ 0 = hessian (iterDirDeriv b er Tb) := by simp only [Hδ, hv0]
  have hcons_u : ∀ {r : ℕ}, Fin.cons (α := fun _ => Fin n) u (fun _ : Fin r => u) = fun _ => u := by
    intro r; funext i; refine Fin.cases ?_ ?_ i <;> simp
  have hqf_eu : qf (Hδ 0) eu = sliceScalar u b (s + 2) (T.cast (by omega : m = b + (s + 2))) := by
    rw [hH0]
    have h1 : qf (hessian (iterDirDeriv b er Tb)) eu = (iterDirDeriv b er Tb).coeff ![u, u] := by
      unfold qf bilin hessian
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single u]
        · simp [eu]
        · intro j _ hj; simp [eu, hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi; simp [eu, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    have hpull : ∀ {k : ℕ} (S : SymTensor (2 + k) n),
        (iterDirDeriv (d := 2) k er S).coeff ![u, u] =
        (iterDirDeriv (d := 0) k er
          ((deriv u (deriv u (S.cast (by omega : 2 + k = k + 2)))).cast (by omega : k = 0 + k))).coeff Fin.elim0 := by
      intro k; induction k with
      | zero =>
        intro S
        simp only [iterDirDeriv, deriv, SymTensor.cast_rfl]
        congr 1
      | succ k ihk =>
        intro S
        change (iterDirDeriv (d := 2) k er (dirDeriv er S)).coeff ![u, u] = _
        rw [ihk (dirDeriv er S)]
        change (iterDirDeriv (d := 0) k er
            ((deriv u (deriv u ((dirDeriv er S).cast (by omega : 2 + k = k + 2)))).cast (by omega : k = 0 + k))).coeff Fin.elim0 =
          (iterDirDeriv (d := 0) k er
            (dirDeriv er ((deriv u (deriv u (S.cast (by omega : 2 + (k + 1) = (k + 1) + 2)))).cast
              (by omega : k + 1 = 0 + (k + 1))))).coeff Fin.elim0
        congr 2
        rw [SymTensor.dirDeriv_cast (by omega : 2 + k = k + 2) er S]
        rw [deriv_dirDeriv u er _, deriv_dirDeriv u er _]
        rw [SymTensor.dirDeriv_cast (by omega : k = 0 + k) er _]
    rw [hpull Tb]
    dsimp only [sliceScalar, Tb, T₀]
    congr 2
    rw [SymTensor.iterDeriv_cast (by omega : 2 + b = (b + 1) + 1) (fun _ : Fin s => u) (T.cast hmb)]
    rw [deriv_iterDeriv (d := b + 1) u (fun _ : Fin s => u) _, hcons_u]
    rw [deriv_iterDeriv (d := b) u (fun _ : Fin (s + 1) => u) _, hcons_u]
    rw [SymTensor.cast_cast, SymTensor.cast_cast, SymTensor.cast_cast]
  have hbilin_euer : bilin (Hδ 0) eu er =
      sliceScalar u (b + 1) (s + 1) (T.cast (by omega : m = (b + 1) + (s + 1))) := by
    rw [hH0]
    have h1 : bilin (hessian (iterDirDeriv b er Tb)) eu er =
        ∑ z : Fin n, er z * (iterDirDeriv b er Tb).coeff ![u, z] := by
      unfold bilin hessian
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun z _ => by simp [eu]; ring
      · intro i _ hi; simp [eu, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    have hpull : ∀ {k : ℕ} (S : SymTensor (2 + k) n),
        (∑ z : Fin n, er z * (iterDirDeriv (d := 2) k er S).coeff ![u, z]) =
        (iterDirDeriv (d := 0) (k + 1) er
          ((deriv u (S.cast (by omega : 2 + k = (k + 1) + 1))).cast (by omega : k + 1 = 0 + (k + 1)))).coeff Fin.elim0 := by
      intro k; induction k with
      | zero =>
        intro S
        simp only [iterDirDeriv, dirDeriv, deriv, SymTensor.cast_rfl]
        refine Finset.sum_congr rfl fun z _ => ?_
        congr 1
      | succ k ihk =>
        intro S
        change (∑ z : Fin n, er z * (iterDirDeriv (d := 2) k er (dirDeriv er S)).coeff ![u, z]) = _
        rw [ihk (dirDeriv er S)]
        change (iterDirDeriv (d := 0) (k + 1) er
            ((deriv u ((dirDeriv er S).cast (by omega : 2 + k = (k + 1) + 1))).cast
              (by omega : k + 1 = 0 + (k + 1)))).coeff Fin.elim0 =
          (iterDirDeriv (d := 0) (k + 1) er
            (dirDeriv er ((deriv u (S.cast (by omega : 2 + (k + 1) = (k + 2) + 1))).cast
              (by omega : k + 2 = 0 + (k + 2))))).coeff Fin.elim0
        congr 2
        rw [SymTensor.dirDeriv_cast (by omega : 2 + k = (k + 1) + 1) er S]
        rw [deriv_dirDeriv u er _]
        rw [SymTensor.dirDeriv_cast (by omega : k + 1 = 0 + (k + 1)) er _]
    rw [hpull Tb]
    dsimp only [sliceScalar, Tb, T₀]
    congr 2
    rw [SymTensor.iterDeriv_cast (by omega : 2 + b = (b + 1) + 1) (fun _ : Fin s => u) (T.cast hmb)]
    rw [deriv_iterDeriv (d := b + 1) u (fun _ : Fin s => u) _, hcons_u]
    rw [SymTensor.cast_cast, SymTensor.cast_cast]
  have hqf_er : qf (Hδ 0) er = sliceScalar u (b + 2) s (T.cast (by omega : m = (b + 2) + s)) := by
    rw [hH0]
    have hpull : ∀ {k : ℕ} (S : SymTensor (2 + k) n),
        qf (hessian (iterDirDeriv (d := 2) k er S)) er =
        (iterDirDeriv (d := 0) (k + 2) er (S.cast (by omega : 2 + k = 0 + (k + 2)))).coeff Fin.elim0 := by
      intro k; induction k with
      | zero =>
        intro S
        simp only [iterDirDeriv, qf, bilin, hessian, dirDeriv, SymTensor.cast_rfl]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h : (![i, j] : Fin 2 → Fin n) = Fin.cons j (Fin.cons i Fin.elim0) ∘ Equiv.swap 0 1 := by
          funext r; fin_cases r <;> rfl
        rw [h, S.symm]; ring
      | succ k ihk =>
        intro S
        change qf (hessian (iterDirDeriv (d := 2) k er (dirDeriv er S))) er = _
        rw [ihk (dirDeriv er S)]
        change (iterDirDeriv (d := 0) (k + 2) er
            ((dirDeriv er S).cast (by omega : 2 + k = 0 + (k + 2)))).coeff Fin.elim0 =
          (iterDirDeriv (d := 0) (k + 2) er
            (dirDeriv er (S.cast (by omega : 2 + (k + 1) = 0 + (k + 3))))).coeff Fin.elim0
        congr 2
        rw [SymTensor.dirDeriv_cast (by omega : 2 + k = 0 + (k + 2)) er S]
    rw [hpull Tb]
    dsimp only [sliceScalar, Tb, T₀]
    congr 2
    rw [SymTensor.iterDeriv_cast (by omega : 2 + b = 0 + (b + 2)) (fun _ : Fin s => u) (T.cast hmb)]
    rw [SymTensor.iterDeriv_cast (by omega : b + 2 = 0 + (b + 2)) (fun _ : Fin s => u) _]
    rw [SymTensor.cast_cast, SymTensor.cast_cast]
  -- Now apply `choose_mul_sliceScalar` to all 3 entries!
  have hslice_eq : ∀ (q' p' : ℕ) (hm' : m = q' + p'),
      sliceScalar u q' p' (T.cast hm') = M p' / (m.choose p' : ℝ) := by
    intro q' p' hm'
    have h := choose_mul_sliceScalar u m q' p' hm'.symm (T.cast hm')
    have hchoose_pos : (0 : ℝ) < (m.choose p' : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : p' ≤ m)
    rw [SymTensor.cast_sum_cnt] at h
    have hch : (q' + p').choose p' = m.choose p' := by rw [← hm']
    rw [hch] at h
    exact eq_div_of_mul_eq (ne_of_gt hchoose_pos) (by rw [mul_comm]; exact h)
  rw [hqf_eu, hqf_er, hbilin_euer, hslice_eq b (s + 2) (by omega),
      hslice_eq (b + 2) s (by omega), hslice_eq (b + 1) (s + 1) (by omega)] at hdet0
  rw [mul_comm]
  exact hdet0

end BrandenHuhULC

end

section PrivateLimit

open BrandenHuhULC Filter Topology

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun t => ∑ i ∈ s, f i t) atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (nhds (g i))) :
    Tendsto (fun t => ∏ i ∈ s, f i t) atTop (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma sum_tiltTensor_eq_mul_rawMarg {m n : ℕ} (p : Fin m → Fin n → ℝ)
    (w : Fin n → ℕ → ℝ) (u : Fin n) (k : ℕ) :
    (∑ a : Fin m → Fin n, if cnt a u = k then
        (tiltTensor w (baseTensor p)).coeff a else 0) =
    w u k * ∑ a : Fin m → Fin n,
      if IntervalUrns.occupancy a u = k then
        (∏ r : Fin m, p r (a r)) * (∏ z ∈ Finset.univ.erase u, w z (IntervalUrns.occupancy a z))
      else 0 := by
  have hfact : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h1 :
      (∑ a : Fin m → Fin n, if cnt a u = k then (tiltTensor w (baseTensor p)).coeff a else 0) =
      (1 / (Nat.factorial m : ℝ)) *
        ∑ σ : Equiv.Perm (Fin m), ∑ a : Fin m → Fin n,
          if cnt a u = k then
            (∏ z : Fin n, w z (cnt a z)) * (∏ r : Fin m, p r (a (σ r)))
          else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hk : cnt a u = k
    · simp only [hk, ite_true, tiltTensor, baseTensor]
      rw [← Finset.mul_sum]
      ring
    · simp [hk]
  rw [h1]
  have hinner : ∀ σ : Equiv.Perm (Fin m),
      (∑ a : Fin m → Fin n,
        if cnt a u = k then
          (∏ z : Fin n, w z (cnt a z)) * (∏ r : Fin m, p r (a (σ r)))
        else 0) =
      ∑ a : Fin m → Fin n,
        if cnt a u = k then
          (∏ z : Fin n, w z (cnt a z)) * (∏ r : Fin m, p r (a r))
        else 0 := by
    intro σ
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) _ _ fun a => ?_
    have happly : Equiv.arrowCongr σ.symm (Equiv.refl (Fin n)) a = a ∘ σ := by
      funext r; simp [Equiv.arrowCongr]
    rw [happly]
    simp only [cnt_comp_perm a σ, Function.comp_apply]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [show (1 / (Nat.factorial m : ℝ)) * ((Nat.factorial m : ℝ) *
      ∑ a : Fin m → Fin n, if cnt a u = k then
        (∏ z : Fin n, w z (cnt a z)) * (∏ r : Fin m, p r (a r)) else 0) =
      ∑ a : Fin m → Fin n, if cnt a u = k then
        (∏ z : Fin n, w z (cnt a z)) * (∏ r : Fin m, p r (a r)) else 0 by
    field_simp [hfact]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hocc : ∀ z : Fin n, cnt a z = IntervalUrns.occupancy a z := fun _ => rfl
  simp only [hocc]
  by_cases hk : IntervalUrns.occupancy a u = k
  · simp only [hk, ite_true]
    rw [← Finset.mul_prod_erase Finset.univ (fun z => w z (IntervalUrns.occupancy a z)) (Finset.mem_univ u), hk]
    ring
  · simp [hk]

private lemma ordered_of_adj_pos_cutoff {m : ℕ} (q : ℕ → ℝ)
    (hpos : ∀ k ≤ m, 0 < q k) (hzero : ∀ k, m < k → q k = 0)
    (hadj : ∀ s, s + 2 ≤ m → q s * q (s + 2) ≤ q (s + 1) ^ 2) :
    IntervalUrns.Ordered q := by
  have hnn : ∀ k, 0 ≤ q k := fun k => by
    by_cases hk : k ≤ m
    · exact le_of_lt (hpos k hk)
    · rw [hzero k (by omega)]
  intro i j hij
  by_cases hj : m < j + 1
  · rw [hzero (j + 1) hj, mul_zero]
    exact mul_nonneg (hnn _) (hnn _)
  · have hjm : j + 1 ≤ m := by omega
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    clear hij hj
    induction d with
    | zero => simp [mul_comm]
    | succ d ih =>
      have h1 : q i * q (i + d + 1) ≤ q (i + 1) * q (i + d) := ih (by omega)
      have h2 : q (i + d) * q (i + d + 2) ≤ q (i + d + 1) ^ 2 := hadj (i + d) (by omega)
      have hp1 : 0 < q (i + d) := hpos (i + d) (by omega)
      have hp2 : 0 < q (i + d + 1) := hpos (i + d + 1) (by omega)
      have hmul : (q i * q (i + d + 1)) * (q (i + d) * q (i + d + 2)) ≤
          (q (i + 1) * q (i + d)) * (q (i + d + 1) ^ 2) :=
        mul_le_mul h1 h2 (mul_nonneg (le_of_lt hp1) (hnn _))
          (mul_nonneg (hnn _) (le_of_lt hp1))
      have hcancel : (q (i + d) * q (i + d + 1)) * (q i * q (i + (d + 1) + 1)) ≤
          (q (i + d) * q (i + d + 1)) * (q (i + 1) * q (i + (d + 1))) := by
        have e1 : i + (d + 1) + 1 = i + d + 2 := by omega
        have e2 : i + (d + 1) = i + d + 1 := by omega
        rw [e1, e2]
        nlinarith [hmul]
      exact le_of_mul_le_mul_left hcancel (mul_pos hp1 hp2)

private lemma ordered_zero_right {w : ℕ → ℝ} (hnn : ∀ k, 0 ≤ w k) (hord : IntervalUrns.Ordered w)
    {a b : ℕ} (ha : 0 < w a) (hab : a ≤ b) (hb : w b = 0) :
    ∀ d, w (b + d) = 0 := by
  intro d
  induction d with
  | zero => simpa using hb
  | succ d ih =>
    have h := hord a (b + d) (by omega)
    rw [ih, mul_zero] at h
    have hle : w (b + d + 1) ≤ 0 := nonpos_of_mul_nonpos_right h ha
    exact le_antisymm hle (hnn _)

private noncomputable def geomExt (w : ℕ → ℝ) (a b : ℕ) (M : ℝ) (k : ℕ) : ℝ :=
  let rL := if a < b then (w a / w (a + 1)) / M else 1 / M
  let rR := if a < b then (w b / w (b - 1)) / M else 1 / M
  if k < a then w a * rL ^ (a - k)
  else if k ≤ b then w k
  else w b * rR ^ (k - b)

private lemma geomExt_pos {w : ℕ → ℝ} {a b : ℕ} {M : ℝ} (hab : a ≤ b)
    (hpos : ∀ t, a ≤ t → t ≤ b → 0 < w t) (hM : 0 < M) (k : ℕ) :
    0 < geomExt w a b M k := by
  unfold geomExt
  set rL : ℝ := if a < b then (w a / w (a + 1)) / M else 1 / M
  set rR : ℝ := if a < b then (w b / w (b - 1)) / M else 1 / M
  have hrL : 0 < rL := by
    dsimp only [rL]
    split_ifs with h
    · exact div_pos (div_pos (hpos a le_rfl hab) (hpos (a + 1) (by omega) (by omega))) hM
    · exact div_pos one_pos hM
  have hrR : 0 < rR := by
    dsimp only [rR]
    split_ifs with h
    · exact div_pos (div_pos (hpos b hab le_rfl) (hpos (b - 1) (by omega) (by omega))) hM
    · exact div_pos one_pos hM
  by_cases h1 : k < a
  · simp only [h1, ite_true]
    exact mul_pos (hpos a le_rfl hab) (pow_pos hrL _)
  · by_cases h2 : k ≤ b
    · simp only [h1, h2, ite_false, ite_true]
      exact hpos k (by omega) h2
    · simp only [h1, h2, ite_false]
      exact mul_pos (hpos b hab le_rfl) (pow_pos hrR _)

private lemma geomExt_lc {w : ℕ → ℝ} {a b : ℕ} {M : ℝ} (hab : a ≤ b)
    (hpos : ∀ t, a ≤ t → t ≤ b → 0 < w t) (hord : IntervalUrns.Ordered w) (hM : 1 ≤ M) (k : ℕ) :
    geomExt w a b M k * geomExt w a b M (k + 2) ≤ geomExt w a b M (k + 1) ^ 2 := by
  unfold geomExt
  set rL : ℝ := if a < b then (w a / w (a + 1)) / M else 1 / M
  set rR : ℝ := if a < b then (w b / w (b - 1)) / M else 1 / M
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM
  have hwa : 0 < w a := hpos a le_rfl hab
  have hwb : 0 < w b := hpos b hab le_rfl
  by_cases h1 : k + 2 ≤ a
  · have hk : k < a := by omega
    have hk1 : k + 1 < a := by omega
    have he1 : a - k = (a - (k + 1)) + 1 := by omega
    have he2 : a - (k + 1) = (a - (k + 2)) + 1 := by omega
    by_cases hk2 : k + 2 < a
    · simp only [hk, hk1, hk2, ite_true]
      rw [he1, he2, pow_succ, pow_succ]
      ring_nf; exact le_rfl
    · have hk2eq : k + 2 = a := by omega
      simp only [hk, hk1, hk2, ite_true, ite_false, show k + 2 ≤ b by omega]
      rw [hk2eq, show a - k = 2 by omega, show a - (k + 1) = 1 by omega]
      ring_nf; exact le_rfl
  · by_cases h2 : k + 1 = a
    · have hk : k < a := by omega
      have hka : a - k = 1 := by omega
      have hk1n : ¬(k + 1 < a) := by omega
      have hk1b : k + 1 ≤ b := by omega
      have hk2n : ¬(k + 2 < a) := by omega
      by_cases halt : a < b
      · have hk2b : k + 2 ≤ b := by omega
        have hwa1 : 0 < w (a + 1) := hpos (a + 1) (by omega) (by omega)
        simp only [hk, hk1n, hk1b, hk2n, hk2b, ite_true, ite_false]
        rw [hka, pow_one, h2, show k + 2 = a + 1 by omega]
        have hrLeq : rL = (w a / w (a + 1)) / M := by simp [rL, halt]
        rw [hrLeq]
        have hcalc : w a * (w a / w (a + 1) / M) * w (a + 1) = w a ^ 2 / M := by
          field_simp [ne_of_gt hwa1, ne_of_gt hMpos]
        rw [hcalc]
        exact div_le_self (sq_nonneg _) hM
      · have heq : a = b := by omega
        have hk2nb : ¬(k + 2 ≤ b) := by omega
        simp only [hk, hk1n, hk1b, hk2n, hk2nb, ite_true, ite_false]
        rw [hka, pow_one, h2, show k + 2 - b = 1 by omega, pow_one, ← heq]
        have hrLeq : rL = 1 / M := by simp [rL, halt]
        have hrReq : rR = 1 / M := by simp [rR, halt]
        rw [hrLeq, hrReq]
        have hinv : 1 / M ≤ 1 := div_le_one_of_le₀ hM (le_of_lt hMpos)
        have hinv_nn : 0 ≤ 1 / M := by positivity
        calc w a * (1 / M) * (w a * (1 / M))
            = w a ^ 2 * ((1 / M) * (1 / M)) := by ring
          _ ≤ w a ^ 2 * (1 * 1) := by
              apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
              exact mul_le_mul hinv hinv hinv_nn zero_le_one
          _ = w a ^ 2 := by ring
    · by_cases h3 : k + 2 ≤ b
      · have hkn : ¬(k < a) := by omega
        have hk1n : ¬(k + 1 < a) := by omega
        have hk2n : ¬(k + 2 < a) := by omega
        have hkb : k ≤ b := by omega
        have hk1b : k + 1 ≤ b := by omega
        simp only [hkn, hk1n, hk2n, hkb, hk1b, h3, ite_true, ite_false]
        have h := hord k (k + 1) (by omega)
        simpa [sq] using h
      · by_cases h4 : k + 1 = b
        · have halt : a < b := by omega
          have hkn : ¬(k < a) := by omega
          have hk1n : ¬(k + 1 < a) := by omega
          have hk2n : ¬(k + 2 < a) := by omega
          have hkb : k ≤ b := by omega
          have hk1b : k + 1 ≤ b := by omega
          have hk2nb : ¬(k + 2 ≤ b) := by omega
          have hwb1 : 0 < w (b - 1) := hpos (b - 1) (by omega) (by omega)
          simp only [hkn, hk1n, hk2n, hkb, hk1b, hk2nb, ite_true, ite_false]
          rw [show k + 2 - b = 1 by omega, pow_one, h4, show k = b - 1 by omega]
          have hrReq : rR = (w b / w (b - 1)) / M := by simp [rR, halt]
          rw [hrReq]
          have hcalc : w (b - 1) * (w b * (w b / w (b - 1) / M)) = w b ^ 2 / M := by
            field_simp [ne_of_gt hwb1, ne_of_gt hMpos]
          rw [hcalc]
          exact div_le_self (sq_nonneg _) hM
        · have hbk : b ≤ k := by omega
          have hkn : ¬(k < a) := by omega
          have hk1n : ¬(k + 1 < a) := by omega
          have hk2n : ¬(k + 2 < a) := by omega
          have hk1nb : ¬(k + 1 ≤ b) := by omega
          have hk2nb : ¬(k + 2 ≤ b) := by omega
          by_cases hkeq : k = b
          · subst k
            simp only [hkn, hk1n, hk2n, le_rfl, hk1nb, hk2nb, ite_true, ite_false]
            rw [show b + 2 - b = 2 by omega, show b + 1 - b = 1 by omega]
            ring_nf; exact le_rfl
          · have hknb : ¬(k ≤ b) := by omega
            simp only [hkn, hk1n, hk2n, hknb, hk1nb, hk2nb, ite_false]
            have he1 : k + 1 - b = (k - b) + 1 := by omega
            have he2 : k + 2 - b = (k - b) + 2 := by omega
            rw [he1, he2, pow_succ, pow_succ, pow_succ]
            ring_nf; exact le_rfl

private lemma tendsto_geomExt {w : ℕ → ℝ} {m a b : ℕ}
    (hzeroL : ∀ k < a, w k = 0) (hzeroR : ∀ k, b < k → k ≤ m → w k = 0)
    (k : ℕ) (hk : k ≤ m) :
    Tendsto (fun t : ℕ => geomExt w a b ((t : ℝ) + 1) k) atTop (nhds (w k)) := by
  unfold geomExt
  have hinv : Tendsto (fun t : ℕ => ((t : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdiv : ∀ c : ℝ, Tendsto (fun t : ℕ => c / ((t : ℝ) + 1)) atTop (nhds (0 : ℝ)) := fun c => by
    have h := hinv.const_mul c
    simpa [div_eq_mul_inv] using h
  by_cases h1 : k < a
  · simp only [h1, ite_true]
    rw [hzeroL k h1]
    have hpow : Tendsto (fun t : ℕ =>
        (if a < b then (w a / w (a + 1)) / ((t : ℝ) + 1) else 1 / ((t : ℝ) + 1)) ^ (a - k))
        atTop (nhds ((0 : ℝ) ^ (a - k))) := by
      split_ifs
      · exact (hdiv _).pow (a - k)
      · exact (hdiv _).pow (a - k)
    have hmul := hpow.const_mul (w a)
    rw [zero_pow (by omega : a - k ≠ 0), mul_zero] at hmul
    exact hmul
  · by_cases h2 : k ≤ b
    · simp only [h1, h2, ite_false, ite_true]
      exact tendsto_const_nhds
    · simp only [h1, h2, ite_false]
      rw [hzeroR k (by omega) hk]
      have hpow : Tendsto (fun t : ℕ =>
          (if a < b then (w b / w (b - 1)) / ((t : ℝ) + 1) else 1 / ((t : ℝ) + 1)) ^ (k - b))
          atTop (nhds ((0 : ℝ) ^ (k - b))) := by
        split_ifs
        · exact (hdiv _).pow (k - b)
        · exact (hdiv _).pow (k - b)
      have hmul := hpow.const_mul (w b)
      rw [zero_pow (by omega : k - b ≠ 0), mul_zero] at hmul
      exact hmul

private noncomputable def strictify (ε : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  v k / (1 + ε) ^ (k * k)

private lemma strictify_pos {ε : ℝ} (hε : 0 < ε) {v : ℕ → ℝ} (hv : ∀ k, 0 < v k) (k : ℕ) :
    0 < strictify ε v k :=
  div_pos (hv k) (pow_pos (by linarith) _)

private lemma strictify_slc {ε : ℝ} (hε : 0 < ε) {v : ℕ → ℝ} (hv : ∀ k, 0 < v k)
    (hlc : ∀ k, v k * v (k + 2) ≤ v (k + 1) ^ 2) (k : ℕ) :
    strictify ε v k * strictify ε v (k + 2) < strictify ε v (k + 1) ^ 2 := by
  unfold strictify
  have hbase : 1 < 1 + ε := by linarith
  have hbase_pos : 0 < 1 + ε := by linarith
  have hexp : k * k + (k + 2) * (k + 2) = 2 * ((k + 1) * (k + 1)) + 2 := by ring
  have hden : (1 + ε) ^ (k * k) * (1 + ε) ^ ((k + 2) * (k + 2)) =
      ((1 + ε) ^ ((k + 1) * (k + 1))) ^ 2 * (1 + ε) ^ 2 := by
    rw [← pow_add, hexp, pow_add, pow_mul']
  rw [div_mul_div_comm, div_pow, hden]
  have hsq_pos : 0 < ((1 + ε) ^ ((k + 1) * (k + 1))) ^ 2 := pow_pos (pow_pos hbase_pos _) 2
  have h1eps2 : 1 < (1 + ε) ^ 2 := one_lt_pow₀ hbase (by decide)
  have hlt : v k * v (k + 2) < v (k + 1) ^ 2 * (1 + ε) ^ 2 :=
    lt_of_le_of_lt (hlc k) (lt_mul_of_one_lt_right (pow_pos (hv (k + 1)) 2) h1eps2)
  rw [div_lt_div_iff₀ (mul_pos hsq_pos (pow_pos hbase_pos 2)) hsq_pos]
  nlinarith [hlt, hsq_pos]

private lemma tendsto_strictify {v : ℕ → ℕ → ℝ} {L : ℝ} {k : ℕ}
    (hv : Tendsto (fun t : ℕ => v t k) atTop (nhds L)) :
    Tendsto (fun t : ℕ => strictify ((t : ℝ) + 1)⁻¹ (v t) k) atTop (nhds L) := by
  unfold strictify
  have hinv : Tendsto (fun t : ℕ => ((t : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hden : Tendsto (fun t : ℕ => (1 + ((t : ℝ) + 1)⁻¹) ^ (k * k)) atTop (nhds (1 : ℝ)) := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds (1 : ℝ)) := tendsto_const_nhds
    have h2 : Tendsto (fun t : ℕ => (1 : ℝ) + ((t : ℝ) + 1)⁻¹) atTop (nhds (1 + 0)) := h1.add hinv
    have h3 := h2.pow (k * k)
    simpa using h3
  have h : Tendsto (fun t : ℕ => v t k / (1 + ((t : ℝ) + 1)⁻¹) ^ (k * k)) atTop (nhds (L / 1)) :=
    hv.div hden one_ne_zero
  rwa [div_one] at h

end PrivateLimit

@[expose] public section

namespace IntervalUrns

/-- The marginal occupancy mass at urn `u` after summing over all ball assignments
weighted by ball-specific probabilities `p` and occupancy tilts `w` on all other
urns `z ≠ u` (leaving urn `u` itself untilted). -/
def rawMarg {m n : ℕ} (p : Fin m → Fin n → ℝ) (w : Fin n → ℕ → ℝ) (u : Fin n) (k : ℕ) : ℝ :=
  ∑ a : Fin m → Fin n,
    if occupancy a u = k then
      (∏ r : Fin m, p r (a r)) * (∏ z ∈ Finset.univ.erase u, w z (occupancy a z))
    else 0

/-- Ultra-log-concavity of the untilt-at-`u` marginal occupancy distribution of
independently assigned balls tilted by arbitrary nonnegative, interval-supported
log-concave weights on all other urns `z ≠ u` (Brändén–Huh 2020). -/
theorem tilted_marginal_ulc {m n : ℕ} (p : Fin m → Fin n → ℝ) (hp : ∀ r j, 0 ≤ p r j)
    (w : Fin n → ℕ → ℝ) (hw : ∀ j k, 0 ≤ w j k) (hord : ∀ j, Ordered (w j)) (u : Fin n) :
    Ordered (fun k => if k ≤ m then rawMarg p w u k / (m.choose k : ℝ) else 0) := by
  have hraw_nn : ∀ k, 0 ≤ rawMarg p w u k := fun k => by
    unfold rawMarg
    refine Finset.sum_nonneg fun a _ => ?_
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun r _ => hp r _)
        (Finset.prod_nonneg fun z _ => hw z _)
    · exact le_rfl
  have hq_nn : ∀ k, 0 ≤ if k ≤ m then rawMarg p w u k / (m.choose k : ℝ) else 0 := fun k => by
    split_ifs
    · exact div_nonneg (hraw_nn k) (Nat.cast_nonneg _)
    · exact le_rfl
  -- Degenerate case 1: m ≤ 1
  by_cases hm : m < 2
  · intro i j hij
    dsimp only
    by_cases hj : j + 1 ≤ m
    · have hij0 : i = 0 ∧ j = 0 := by omega
      rcases hij0 with ⟨rfl, rfl⟩
      simp [mul_comm]
    · simp only [hj, ite_false, mul_zero]
      exact mul_nonneg (hq_nn _) (hq_nn _)
  -- Degenerate case 2: n < 2 (hence n = 1, since u : Fin n)
  by_cases hn : n < 2
  · have hn1 : n = 1 := by have := u.isLt; omega
    have honly : ∀ k, k ≠ m → rawMarg p w u k = 0 := fun k hk => by
      unfold rawMarg
      refine Finset.sum_eq_zero fun a _ => ?_
      have hall : occupancy a u = m := by
        unfold occupancy
        have hfilt : (Finset.univ.filter fun r : Fin m => a r = u) = Finset.univ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have h1 := (a r).isLt
          have h2 := u.isLt
          exact Fin.ext (by omega)
        rw [hfilt, Finset.card_univ, Fintype.card_fin]
      simp [hall, hk.symm]
    intro i j hij
    dsimp only
    by_cases hjm : j + 1 = m
    · have him : i ≠ m := by omega
      have hqi : (if i ≤ m then rawMarg p w u i / (m.choose i : ℝ) else 0) = 0 := by
        split_ifs <;> simp [honly i him]
      rw [hqi, zero_mul]
      exact mul_nonneg (hq_nn _) (hq_nn _)
    · have hqj1 : (if j + 1 ≤ m then rawMarg p w u (j + 1) / (m.choose (j + 1) : ℝ) else 0) = 0 := by
        split_ifs <;> simp [honly (j + 1) hjm]
      rw [hqj1, mul_zero]
      exact mul_nonneg (hq_nn _) (hq_nn _)
  -- Degenerate case 3: some z ≠ u vanishes identically on [0, m]
  by_cases hvan : ∃ z ∈ Finset.univ.erase u, ∀ k ≤ m, w z k = 0
  · rcases hvan with ⟨z₀, hz₀, hwz₀⟩
    have hzero : ∀ k, rawMarg p w u k = 0 := fun k => by
      unfold rawMarg
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs
      · have hle : occupancy a z₀ ≤ m := by
          simpa [occupancy] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun r => a r = z₀)
        have hp0 : (∏ z ∈ Finset.univ.erase u, w z (occupancy a z)) = 0 :=
          Finset.prod_eq_zero hz₀ (hwz₀ _ hle)
        rw [hp0, mul_zero]
      · rfl
    intro i j _
    have hq0 : ∀ k, (if k ≤ m then rawMarg p w u k / (m.choose k : ℝ) else 0) = 0 := fun k => by
      split_ifs <;> simp [hzero]
    simp [hq0]
  -- Main case: 2 ≤ m, 2 ≤ n, and every z ≠ u has a positive entry in [0, m]
  push Not at hm hn hvan
  classical
  have hsup : ∀ z ∈ Finset.univ.erase u,
      ∃ a b : ℕ, a ≤ b ∧ b ≤ m ∧
        (∀ k, a ≤ k → k ≤ b → 0 < w z k) ∧
        (∀ k < a, w z k = 0) ∧
        (∀ k, b < k → k ≤ m → w z k = 0) := by
    intro z hz
    obtain ⟨k₀, hk₀m, hk₀ne⟩ := hvan z hz
    have hk₀pos : 0 < w z k₀ := lt_of_le_of_ne (hw z k₀) (Ne.symm hk₀ne)
    let S : Finset ℕ := (Finset.range (m + 1)).filter (fun k => 0 < w z k)
    have hSne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk₀pos⟩⟩
    let a := S.min' hSne
    let b := S.max' hSne
    have ha_mem : a ∈ S := Finset.min'_mem S hSne
    have hb_mem : b ∈ S := Finset.max'_mem S hSne
    have hab : a ≤ b := Finset.min'_le S b hb_mem
    have hbm : b ≤ m := by
      have := (Finset.mem_filter.mp hb_mem).1
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
    have hapos : 0 < w z a := (Finset.mem_filter.mp ha_mem).2
    have hbpos : 0 < w z b := (Finset.mem_filter.mp hb_mem).2
    refine ⟨a, b, hab, hbm, ?_, ?_, ?_⟩
    · intro k hak hkb
      by_contra hnpos
      have hwk0 : w z k = 0 := le_antisymm (not_lt.mp hnpos) (hw z k)
      have hwb0 : w z b = 0 := by
        have h := ordered_zero_right (hw z) (hord z) hapos hak hwk0 (b - k)
        rwa [Nat.add_sub_cancel' hkb] at h
      linarith
    · intro k hka
      by_contra hne
      have hkpos : 0 < w z k := lt_of_le_of_ne (hw z k) (Ne.symm hne)
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkpos⟩
      exact absurd (Finset.min'_le S k hkS) (by omega)
    · intro k hbk hkm
      by_contra hne
      have hkpos : 0 < w z k := lt_of_le_of_ne (hw z k) (Ne.symm hne)
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkpos⟩
      exact absurd (Finset.le_max' S k hkS) (by omega)
  choose aFun bFun hSpec using hsup
  -- Construct strictly positive, strictly log-concave approximations indexed by t : ℕ
  let ε : ℕ → ℝ := fun t => ((t : ℝ) + 1)⁻¹
  have hε_pos : ∀ t, 0 < ε t := fun t => by dsimp [ε]; positivity
  let pSeq : ℕ → Fin m → Fin n → ℝ := fun t r j => p r j + ε t
  let wBase : ℕ → Fin n → ℕ → ℝ := fun t z k =>
    if hz : z ∈ Finset.univ.erase u then
      geomExt (w z) (aFun z hz) (bFun z hz) ((t : ℝ) + 1) k
    else 1
  let wSeq : ℕ → Fin n → ℕ → ℝ := fun t z => strictify (ε t) (wBase t z)
  let MSeq : ℕ → ℕ → ℝ := fun t k =>
    ∑ a : Fin m → Fin n, if BrandenHuhULC.cnt a u = k then
      (BrandenHuhULC.tiltTensor (wSeq t) (BrandenHuhULC.baseTensor (pSeq t))).coeff a else 0
  let qSeq : ℕ → ℕ → ℝ := fun t k => if k ≤ m then MSeq t k / (m.choose k : ℝ) else 0
  -- For every t : ℕ, qSeq t is Ordered
  have hqSeq_ord : ∀ t : ℕ, Ordered (qSeq t) := by
    intro t
    have hp_pos : ∀ r j, 0 < pSeq t r j := fun r j => add_pos_of_nonneg_of_pos (hp r j) (hε_pos t)
    have hwBase_pos : ∀ z k, 0 < wBase t z k := fun z k => by
      dsimp only [wBase]
      split_ifs with hz
      · exact geomExt_pos (hSpec z hz).1 (hSpec z hz).2.2.1 (by positivity) k
      · exact one_pos
    have hwBase_lc : ∀ z k, wBase t z k * wBase t z (k + 2) ≤ wBase t z (k + 1) ^ 2 := fun z k => by
      dsimp only [wBase]
      split_ifs with hz
      · exact geomExt_lc (hSpec z hz).1 (hSpec z hz).2.2.1 (hord z) (by linarith [Nat.cast_nonneg (α := ℝ) t]) k
      · norm_num
    have hw_pos : ∀ z k, 0 < wSeq t z k := fun z k => strictify_pos (hε_pos t) (hwBase_pos z) k
    have hw_slc : ∀ z k, wSeq t z k * wSeq t z (k + 2) < wSeq t z (k + 1) ^ 2 := fun z k =>
      strictify_slc (hε_pos t) (hwBase_pos z) (hwBase_lc z) k
    apply ordered_of_adj_pos_cutoff (m := m) (qSeq t)
    · intro k hk
      dsimp only [qSeq]; simp only [hk, ite_true]
      have hch_pos : (0 : ℝ) < (m.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
      refine div_pos ?_ hch_pos
      have hex_other : ∃ v : Fin n, v ≠ u := by
        by_cases hu0 : u = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [hu0]; intro h; simp [Fin.ext_iff] at h⟩
        · exact ⟨⟨0, by omega⟩, fun h => hu0 h.symm⟩
      rcases hex_other with ⟨v, hv⟩
      let a₀ : Fin m → Fin n := fun r => if (r : ℕ) < k then u else v
      have ha₀_cnt : BrandenHuhULC.cnt a₀ u = k := by
        unfold BrandenHuhULC.cnt
        have hfilt : (Finset.univ.filter fun r : Fin m => a₀ r = u) =
            Finset.univ.filter (fun r : Fin m => (r : ℕ) < k) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a₀]
          by_cases hr : (r : ℕ) < k
          · simp [hr]
          · simp [hr, hv]
        rw [hfilt]
        have hbij : (Finset.univ.filter (fun r : Fin m => (r : ℕ) < k)).card = (Finset.range k).card := by
          refine Finset.card_bij (fun r _ => (r : ℕ)) ?_ ?_ ?_
          · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
          · intro r₁ _ r₂ _ h; exact Fin.ext h
          · intro x hx
            have hxk : x < k := Finset.mem_range.mp hx
            exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk⟩, rfl⟩
        rw [hbij, Finset.card_range]
      refine Finset.sum_pos' (fun a _ => ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
      · split_ifs
        · exact le_of_lt (mul_pos (Finset.prod_pos fun z _ => hw_pos z _)
            (BrandenHuhULC.baseTensor_coeff_pos (pSeq t) hp_pos a))
        · exact le_rfl
      · simp only [ha₀_cnt, ite_true]
        exact mul_pos (Finset.prod_pos fun z _ => hw_pos z _)
          (BrandenHuhULC.baseTensor_coeff_pos (pSeq t) hp_pos a₀)
    · intro k hk
      dsimp only [qSeq]; simp [show ¬(k ≤ m) by omega]
    · intro s hs
      dsimp only [qSeq]
      simp only [show s ≤ m by omega, show s + 1 ≤ m by omega, show s + 2 ≤ m by omega, ite_true]
      exact BrandenHuhULC.strict_ulc_ineq hn (pSeq t) hp_pos (wSeq t) hw_pos hw_slc u s hs
  -- Pass to the limit t → ∞
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hp_tendsto : ∀ r j, Filter.Tendsto (fun t => pSeq t r j) Filter.atTop (nhds (p r j)) :=
    fun r j => by simpa [pSeq] using tendsto_const_nhds.add hε_tendsto
  have hw_tendsto_other : ∀ z ∈ Finset.univ.erase u, ∀ k ≤ m,
      Filter.Tendsto (fun t => wSeq t z k) Filter.atTop (nhds (w z k)) := by
    intro z hz k hk
    have hbase : Filter.Tendsto (fun t => wBase t z k) Filter.atTop (nhds (w z k)) := by
      simp only [wBase, hz, dite_true]
      exact tendsto_geomExt (hSpec z hz).2.2.2.1 (hSpec z hz).2.2.2.2 k hk
    exact tendsto_strictify hbase
  have hw_tendsto_u : ∀ k, Filter.Tendsto (fun t => wSeq t u k) Filter.atTop (nhds (1 : ℝ)) := by
    intro k
    have hnu : u ∉ Finset.univ.erase u := by simp
    have hbase : Filter.Tendsto (fun t => wBase t u k) Filter.atTop (nhds (1 : ℝ)) := by
      simp only [wBase, hnu, dite_false]
      exact tendsto_const_nhds
    exact tendsto_strictify hbase
  have hM_tendsto : ∀ k, Filter.Tendsto (fun t => MSeq t k) Filter.atTop (nhds (rawMarg p w u k)) := by
    intro k
    have heq : ∀ t, MSeq t k = wSeq t u k * rawMarg (pSeq t) (wSeq t) u k := fun t =>
      sum_tiltTensor_eq_mul_rawMarg (pSeq t) (wSeq t) u k
    simp_rw [heq]
    have hraw_tendsto : Filter.Tendsto (fun t => rawMarg (pSeq t) (wSeq t) u k)
        Filter.atTop (nhds (rawMarg p w u k)) := by
      unfold rawMarg
      refine tendsto_finset_sum' _ _ _ fun a _ => ?_
      by_cases hk : occupancy a u = k
      · simp only [hk, ite_true]
        refine Filter.Tendsto.mul ?_ ?_
        · exact tendsto_finset_prod' _ _ _ fun r _ => hp_tendsto r (a r)
        · refine tendsto_finset_prod' _ _ _ fun z hz => hw_tendsto_other z hz (occupancy a z) ?_
          simpa [occupancy] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun r => a r = z)
      · simp only [hk, ite_false]
        exact tendsto_const_nhds
    simpa using (hw_tendsto_u k).mul hraw_tendsto
  have hq_tendsto : ∀ k, Filter.Tendsto (fun t => qSeq t k) Filter.atTop
      (nhds (if k ≤ m then rawMarg p w u k / (m.choose k : ℝ) else 0)) := by
    intro k
    dsimp only [qSeq]
    by_cases hk : k ≤ m
    · simp only [hk, ite_true]
      exact (hM_tendsto k).div_const _
    · simp only [hk, ite_false]
      exact tendsto_const_nhds
  intro i j hij
  exact le_of_tendsto_of_tendsto ((hq_tendsto i).mul (hq_tendsto (j + 1)))
    ((hq_tendsto (i + 1)).mul (hq_tendsto j))
    (Filter.Eventually.of_forall fun t => hqSeq_ord t i j hij)

end IntervalUrns

