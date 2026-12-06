module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Pillar 2: sufficiency half of the controlled-channel Blackwell theorem

A monitoring technology has a finite signal alphabet, a set `T` of attainable
truthful signal laws (the sender picks one) and a fixed false-claim law `f`.  A
receiver sees a signal and picks an action from a finite set by a randomized rule.
Payoffs depend on whether the claim was true and on the action.

If a Markov kernel `G` from the alphabet of technology 2 to that of technology 1
sends `f₂` to `f₁` and every attainable truthful law of technology 2 into `T₁`,
then for every truthful law the technology-2 sender could use there is one in
technology 1 against which every receiver rule earns the sender exactly what some
technology-2 receiver rule earns.  Hence technology 1 secures at least as much as
technology 2 in every such decision problem.  This is the `if` direction of the
one-shot version of Conjecture 2A; the dynamic extension and the converse remain
open. -/

namespace CommittedCoup.ControlledChannel

variable {S₁ S₂ A : Type*} [Fintype S₁] [Fintype S₂] [Fintype A]

/-- A randomized receiver rule: a probability vector over actions at each signal. -/
def IsRule {S : Type*} (d : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ d s a) ∧ ∀ s, ∑ a, d s a = 1

/-- Sender's expected payoff: a true claim with probability `π true` produces
signals by `τ`, a false claim by `f`. -/
def payoff {S : Type*} [Fintype S] (u : Bool → A → ℝ) (π : Bool → ℝ)
    (τ f : S → ℝ) (d : S → A → ℝ) : ℝ :=
  π true * ∑ s, τ s * ∑ a, d s a * u true a +
  π false * ∑ s, f s * ∑ a, d s a * u false a

/-- Push a signal law through a kernel. -/
def push (G : S₂ → S₁ → ℝ) (μ : S₂ → ℝ) : S₁ → ℝ := fun s₁ => ∑ s₂, μ s₂ * G s₂ s₁

/-- Pull a receiver rule back through a kernel. -/
def pull (G : S₂ → S₁ → ℝ) (d : S₁ → A → ℝ) : S₂ → A → ℝ :=
  fun s₂ a => ∑ s₁, G s₂ s₁ * d s₁ a

omit [Fintype S₂] [Fintype A] in
theorem sum_push (G : S₂ → S₁ → ℝ) (μ : S₂ → ℝ) (g : S₁ → ℝ) [Fintype S₂] :
    ∑ s₁, push G μ s₁ * g s₁ = ∑ s₂, μ s₂ * ∑ s₁, G s₂ s₁ * g s₁ := by
  unfold push
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype S₂] in
theorem pull_isRule {G : S₂ → S₁ → ℝ} (hG0 : ∀ s₂ s₁, 0 ≤ G s₂ s₁)
    (hG1 : ∀ s₂, ∑ s₁, G s₂ s₁ = 1) {d : S₁ → A → ℝ} (hd : IsRule d) :
    IsRule (pull G d) := by
  refine ⟨fun s a => Finset.sum_nonneg fun s₁ _ => mul_nonneg (hG0 _ _) (hd.1 _ _), fun s₂ => ?_⟩
  unfold pull
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hd.2, mul_one, hG1]

/-- Receiving the garbled signal is the same as receiving the raw signal and
applying the pulled-back rule. -/
theorem payoff_push (G : S₂ → S₁ → ℝ) (u : Bool → A → ℝ) (π : Bool → ℝ)
    (τ f : S₂ → ℝ) (d : S₁ → A → ℝ) :
    payoff u π (push G τ) (push G f) d = payoff u π τ f (pull G d) := by
  have key : ∀ (μ : S₂ → ℝ) (b : Bool),
      ∑ s₁, push G μ s₁ * ∑ a, d s₁ a * u b a =
        ∑ s₂, μ s₂ * ∑ a, pull G d s₂ a * u b a := by
    intro μ b
    rw [sum_push G μ (fun s₁ => ∑ a, d s₁ a * u b a)]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    congr 1
    unfold pull
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold payoff
  rw [key τ true, key f false]

/-- **One-shot controlled-channel dominance.**  If `G` is a Markov kernel with
`G f₂ = f₁` and `G` maps every attainable truthful law of technology 2 into the
attainable set `T₁` of technology 1, then technology 1 can match every truthful
law of technology 2 against every receiver rule. -/
theorem dominance (G : S₂ → S₁ → ℝ) (hG0 : ∀ s₂ s₁, 0 ≤ G s₂ s₁)
    (hG1 : ∀ s₂, ∑ s₁, G s₂ s₁ = 1)
    (T₁ : Set (S₁ → ℝ)) (T₂ : Set (S₂ → ℝ)) (f₁ : S₁ → ℝ) (f₂ : S₂ → ℝ)
    (hf : push G f₂ = f₁) (hT : ∀ τ ∈ T₂, push G τ ∈ T₁)
    (u : Bool → A → ℝ) (π : Bool → ℝ) :
    ∀ τ₂ ∈ T₂, ∃ τ₁ ∈ T₁, ∀ d : S₁ → A → ℝ, IsRule d →
      ∃ d' : S₂ → A → ℝ, IsRule d' ∧
        payoff u π τ₁ f₁ d = payoff u π τ₂ f₂ d' := by
  intro τ₂ h₂
  refine ⟨push G τ₂, hT τ₂ h₂, fun d hd => ⟨pull G d, pull_isRule hG0 hG1 hd, ?_⟩⟩
  rw [← hf]
  exact payoff_push G u π τ₂ f₂ d

/-- Security-value form: any payoff the sender can guarantee in technology 2 can
be guaranteed in technology 1. -/
theorem secures (G : S₂ → S₁ → ℝ) (hG0 : ∀ s₂ s₁, 0 ≤ G s₂ s₁)
    (hG1 : ∀ s₂, ∑ s₁, G s₂ s₁ = 1)
    (T₁ : Set (S₁ → ℝ)) (T₂ : Set (S₂ → ℝ)) (f₁ : S₁ → ℝ) (f₂ : S₂ → ℝ)
    (hf : push G f₂ = f₁) (hT : ∀ τ ∈ T₂, push G τ ∈ T₁)
    (u : Bool → A → ℝ) (π : Bool → ℝ) (v : ℝ)
    (h2 : ∃ τ₂ ∈ T₂, ∀ d', IsRule d' → v ≤ payoff u π τ₂ f₂ d') :
    ∃ τ₁ ∈ T₁, ∀ d, IsRule d → v ≤ payoff u π τ₁ f₁ d := by
  obtain ⟨τ₂, h₂, hv⟩ := h2
  obtain ⟨τ₁, h₁, hd⟩ := dominance G hG0 hG1 T₁ T₂ f₁ f₂ hf hT u π τ₂ h₂
  exact ⟨τ₁, h₁, fun d hd0 => by
    obtain ⟨d', hd', e⟩ := hd d hd0
    rw [e]; exact hv d' hd'⟩

/-- **Pointwise version.**  The kernel may depend on the truthful law that
technology 2 uses; the receiver never needs to know it, because the kernel appears
only in the proof, as the pullback of a fixed technology-1 rule. -/
theorem secures_pointwise
    (T₁ : Set (S₁ → ℝ)) (T₂ : Set (S₂ → ℝ)) (f₁ : S₁ → ℝ) (f₂ : S₂ → ℝ)
    (hK : ∀ τ ∈ T₂, ∃ G : S₂ → S₁ → ℝ, (∀ s₂ s₁, 0 ≤ G s₂ s₁) ∧ (∀ s₂, ∑ s₁, G s₂ s₁ = 1) ∧
      push G f₂ = f₁ ∧ push G τ ∈ T₁)
    (u : Bool → A → ℝ) (π : Bool → ℝ) (v : ℝ)
    (h2 : ∃ τ₂ ∈ T₂, ∀ d', IsRule d' → v ≤ payoff u π τ₂ f₂ d') :
    ∃ τ₁ ∈ T₁, ∀ d, IsRule d → v ≤ payoff u π τ₁ f₁ d := by
  obtain ⟨τ₂, h₂, hv⟩ := h2
  obtain ⟨G, hG0, hG1, hf, hτ⟩ := hK τ₂ h₂
  exact secures G hG0 hG1 T₁ {τ₂} f₁ f₂ hf (by rintro τ rfl; exact hτ) u π v ⟨τ₂, rfl, hv⟩

/-! ### The binary case of Result 2 -/

/-- Binary laws with nervous probability `p` (signal `true` is nervous). -/
def bin (p : ℝ) : Bool → ℝ := fun x => if x then p else 1 - p

/-- Keep the input with probability `s`, otherwise redraw nervous with rate `h`. -/
def thinKernel (s h : ℝ) : Bool → Bool → ℝ := fun x y =>
  (if x = y then s else 0) + (1 - s) * bin h y

theorem thinKernel_nonneg {s h : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ∀ x y, 0 ≤ thinKernel s h x y := by
  intro x y
  unfold thinKernel bin
  have : 0 ≤ 1 - s := by linarith
  have : 0 ≤ 1 - h := by linarith
  split_ifs <;> positivity

theorem thinKernel_row (s h : ℝ) (x : Bool) : ∑ y, thinKernel s h x y = 1 := by
  cases x <;> simp [thinKernel, bin] <;> ring

theorem push_thin (s h p : ℝ) : push (thinKernel s h) (bin p) = bin (s * p + (1 - s) * h) := by
  funext y
  cases y <;> simp [push, thinKernel, bin] <;> ring

/-- Result 2 for every one-shot decision problem: with truthful nervous rates in
`[l, h]` and false rates `h ≤ b₁ ≤ b₂`, technology 1 secures whatever technology 2
secures. -/
theorem binary_result_two {l h b₁ b₂ : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ 1)
    (hb : h ≤ b₁) (hle : b₁ ≤ b₂)
    {A : Type*} [Fintype A] (u : Bool → A → ℝ) (π : Bool → ℝ) (v : ℝ)
    (h2 : ∃ τ ∈ {τ : Bool → ℝ | ∃ a, l ≤ a ∧ a ≤ h ∧ τ = bin a}, ∀ d, IsRule d →
      v ≤ payoff u π τ (bin b₂) d) :
    ∃ τ ∈ {τ : Bool → ℝ | ∃ a, l ≤ a ∧ a ≤ h ∧ τ = bin a}, ∀ d, IsRule d →
      v ≤ payoff u π τ (bin b₁) d := by
  obtain ⟨s, hs0, hs1, hsb⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ s * b₂ + (1 - s) * h = b₁ := by
    rcases eq_or_lt_of_le (hb.trans hle) with heq | hlt
    · exact ⟨0, le_rfl, by norm_num, by linarith⟩
    · have hd : 0 < b₂ - h := sub_pos.mpr hlt
      refine ⟨(b₁ - h) / (b₂ - h), div_nonneg (sub_nonneg.mpr hb) hd.le,
        (div_le_one hd).mpr (by linarith), ?_⟩
      field_simp
      ring
  refine secures (thinKernel s h) (thinKernel_nonneg hs0 hs1 (hl.trans hlh) hh)
    (thinKernel_row s h) _ _ (bin b₁) (bin b₂) ?_ ?_ u π v h2
  · rw [push_thin, hsb]
  · rintro τ ⟨a, ha1, ha2, rfl⟩
    refine ⟨s * a + (1 - s) * h, ?_, ?_, push_thin s h a⟩ <;> nlinarith

/-! ### A binary counterexample to the single-kernel "only if"

Truthful rates `[111/200, 237/250]` with bluff rate `53/500` (technology 2) against
truthful rates `[14/25, 367/500]` with bluff rate `277/1000` (technology 1).  For
each truthful rate of technology 2 some binary kernel works, but no one kernel does
for the whole interval. -/

/-- The general binary Markov kernel with `P(nervous | nervous) = v`,
`P(nervous | steady) = u`. -/
def bk (u v : ℝ) : Bool → Bool → ℝ := fun x y =>
  if x then (if y then v else 1 - v) else (if y then u else 1 - u)

theorem push_bk (u v a : ℝ) : push (bk u v) (bin a) = bin (u + (v - u) * a) := by
  funext y; cases y <;> simp [push, bk, bin] <;> ring

theorem bk_row (u v : ℝ) (x : Bool) : ∑ y, bk u v x y = 1 := by
  cases x <;> simp [bk]

theorem bin_injective {p q : ℝ} (h : bin p = bin q) : p = q := by
  have := congrFun h true; simpa [bin] using this

/-- No single binary kernel maps the bluff law to `277/1000` and the whole truthful
interval of technology 2 into the truthful interval of technology 1. -/
theorem no_single_kernel :
    ¬ ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      u + (v - u) * (53 / 500) = 277 / 1000 ∧
      ∀ a : ℝ, 111 / 200 ≤ a → a ≤ 237 / 250 →
        14 / 25 ≤ u + (v - u) * a ∧ u + (v - u) * a ≤ 367 / 500 := by
  rintro ⟨u, v, hu0, hu1, hv0, hv1, hf, h⟩
  have h1 := h (111 / 200) (by norm_num) (by norm_num)
  have h2 := h (237 / 250) (by norm_num) (by norm_num)
  nlinarith [h1.1, h2.2]

/-- For every truthful rate of technology 2 a binary kernel works. -/
theorem pointwise_kernel (a : ℝ) (h1 : 111 / 200 ≤ a) (_h2 : a ≤ 237 / 250) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      u + (v - u) * (53 / 500) = 277 / 1000 ∧
      14 / 25 ≤ u + (v - u) * a ∧ u + (v - u) * a ≤ 367 / 500 := by
  -- slope s = v - u, u = 277/1000 - s * 53/500
  have hpos : 0 < a - 53 / 500 := by linarith
  refine ⟨277 / 1000 - min (4 / 5) (37 / 100 / (a - 53 / 500)) * (53 / 500),
    277 / 1000 + min (4 / 5) (37 / 100 / (a - 53 / 500)) * (447 / 500), ?_⟩
  set s := min (4 / 5) (37 / 100 / (a - 53 / 500)) with hs
  have hs1 : s ≤ 4 / 5 := min_le_left _ _
  have hs2 : s ≤ 37 / 100 / (a - 53 / 500) := min_le_right _ _
  have hs2' : s * (a - 53 / 500) ≤ 37 / 100 := by
    rwa [le_div_iff₀ hpos] at hs2
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos (by norm_num) hpos)
  have hlow : 283 / 1000 ≤ s * (a - 53 / 500) := by
    rcases le_total (4 / 5) (37 / 100 / (a - 53 / 500)) with hc | hc
    · have : s = 4 / 5 := min_eq_left hc
      rw [this]; nlinarith
    · have : s = 37 / 100 / (a - 53 / 500) := min_eq_right hc
      rw [this, div_mul_cancel₀ _ hpos.ne']; norm_num
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring, by nlinarith, by nlinarith⟩

end CommittedCoup.ControlledChannel
