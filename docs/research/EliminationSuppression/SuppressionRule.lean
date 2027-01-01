import Mathlib
open scoped Classical BigOperators

namespace ThirdPartyRetaliationSuppression

noncomputable section

def stage3Payoff {n : ℕ} (hn : 4 ≤ n) (c : ℝ) (A T : Finset (Fin n)) (i : Fin n) : ℝ :=
  let p1 : Fin n := ⟨1, by omega⟩
  if p1 ∈ A then
    let Afin := A \ T
    let share : ℝ := 1 / (Afin.card : ℝ)
    if i = p1 then share - (T.card : ℝ) * c
    else if i ∈ Afin then share
    else 0
  else
    if i ∈ A then 1 / (A.card : ℝ) else 0

def Stage3Outcome {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (c : ℝ)
    (A : Finset (Fin n)) (v : Fin n → ℝ) : Prop :=
  let p1 : Fin n := ⟨1, by omega⟩
  if p1 ∈ A then
    ∃ T : Finset (Fin n),
      T ⊆ A.erase p1 ∧
      T.card ≤ k ∧
      (∀ j : ℕ, j ≤ min k (A.card - 1) →
        1 / ((A.card - j : ℕ) : ℝ) - (j : ℝ) * c ≤
        1 / ((A.card - T.card : ℕ) : ℝ) - (T.card : ℝ) * c) ∧
      v = stage3Payoff hn c A T
  else
    v = stage3Payoff hn c A ∅

def shiftPayoff {n : ℕ} (i : Fin n) (cr : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun q => if q = i then v q - cr else v q

def Stage2Outcome {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (c cr : ℝ) :
    ℕ → Finset (Fin n) → (Fin n → ℝ) → Prop
  | 0, A, v => Stage3Outcome hn k c A v
  | d + 1, A, v =>
    if hlt : n - (d + 1) < n then
      let idx : Fin n := ⟨n - (d + 1), hlt⟩
      if idx ∈ A then
        (Stage2Outcome hn k c cr d A v ∧
          ∀ t ∈ A.erase idx, ∃ w : Fin n → ℝ,
            Stage2Outcome hn k c cr d (A.erase t) w ∧
            w idx - cr ≤ v idx)
        ∨
        (∃ t ∈ A.erase idx, ∃ v0 : Fin n → ℝ,
          Stage2Outcome hn k c cr d (A.erase t) v0 ∧
          v = shiftPayoff idx cr v0 ∧
          (∃ wPass : Fin n → ℝ,
            Stage2Outcome hn k c cr d A wPass ∧
            wPass idx ≤ v idx) ∧
          (∀ t' ∈ A.erase idx, ∃ w : Fin n → ℝ,
            Stage2Outcome hn k c cr d (A.erase t') w ∧
            w idx - cr ≤ v idx))
      else
        Stage2Outcome hn k c cr d A v
    else
      Stage3Outcome hn k c A v

def PassSet (n : ℕ) : Finset (Fin n) := Finset.univ

def ChallengeSet {n : ℕ} (hn : 4 ≤ n) : Finset (Fin n) :=
  Finset.univ.erase ⟨0, by omega⟩

def UniversalSuppression (n k : ℕ) (hn : 4 ≤ n) : Prop :=
  let p1 : Fin n := ⟨1, by omega⟩
  ∃ c cr : ℝ, 0 < c ∧ 0 < cr ∧
    ∀ u v : Fin n → ℝ,
      Stage2Outcome hn k c cr (n - 2) (PassSet n) u →
      Stage2Outcome hn k c cr (n - 2) (ChallengeSet hn) v →
      v p1 < u p1

end

end ThirdPartyRetaliationSuppression

namespace ThirdPartyRetaliationSuppression

/-! Counterexample at n = 8, k = 3 first reported by drdedge (review of 22 Dec 2026). The definitions above are
copied from docs/lefttosolve/statements/third-party-retaliation-suppression-characterization.lean. -/

/-! ### Symmetric reduction
State: `r` alive bystanders still to move, `e` = "player 1 is alive", `m` alive players other than 1
that have no Stage-2 move left. -/

/-- Outcome: is 1 alive, number of Stage-3 kills, survivors among the `m`, survivors among the `r`. -/
structure Out where
  al : Bool
  j : ℕ
  x : ℕ
  y : ℕ

def Out.s (o : Out) : ℕ := (if o.al then 1 else 0) + o.x + o.y

noncomputable def pay (c : ℝ) (o : Out) : ℝ :=
  if o.al then 1 / (o.s : ℝ) - (o.j : ℝ) * c else 0

/-- payoff of the mover, who survives iff `b`, and paid iff `q` -/
noncomputable def val (cr : ℝ) (z : Out) (b q : Bool) : ℝ :=
  (if b then 1 / (z.s : ℝ) else 0) - (if q then cr else 0)

def ok (M : ℕ) (z : Out) (b : Bool) : Prop :=
  z.x ≤ M ∧ (if b then 1 ≤ z.x else z.x + 1 ≤ M)

def par (z : Out) (b : Bool) : Out :=
  if b then ⟨z.al, z.j, z.x - 1, z.y + 1⟩ else z

abbrev Act := (Out → Prop) × ℕ × Bool

def Step (cr : ℝ) (acts : Act → Prop) (o : Out) : Prop :=
  ∃ a, acts a ∧ ∃ z b, a.1 z ∧ ok a.2.1 z b ∧ o = par z b ∧
    ∀ a', acts a' → ∃ z' b', a'.1 z' ∧ ok a'.2.1 z' b' ∧ val cr z' b' a'.2.2 ≤ val cr z b a.2.2

/-- The mover's actions: pass, kill 1, kill a player with no move left, kill a later mover. -/
def Acts (r : ℕ) (P Q : Bool → ℕ → Out → Prop) (e : Bool) (m : ℕ) (a : Act) : Prop :=
  a = (P e (m+1), m+1, false) ∨ (e = true ∧ a = (P false (m+1), m+1, true)) ∨
  (1 ≤ m ∧ a = (P e m, m, true)) ∨ (1 ≤ r ∧ a = (Q e (m+1), m+1, true))

def Term (k : ℕ) (c : ℝ) (e : Bool) (m : ℕ) (o : Out) : Prop :=
  if e then ∃ T, T ≤ min k m ∧
      (∀ j : ℕ, j ≤ min k m → 1 / ((m + 1 - j : ℕ) : ℝ) - (j : ℝ) * c ≤
        1 / ((m + 1 - T : ℕ) : ℝ) - (T : ℝ) * c) ∧ o = ⟨true, T, m - T, 0⟩
  else o = ⟨false, 0, m, 0⟩

def Red (k : ℕ) (c cr : ℝ) : ℕ → Bool → ℕ → Out → Prop
  | 0 => Term k c
  | 1 => fun e m => Step cr (Acts 0 (Term k c) (Term k c) e m)
  | r + 2 => fun e m => Step cr (Acts (r+1) (Red k c cr (r+1)) (Red k c cr r) e m)

theorem Red_succ (k : ℕ) (c cr : ℝ) (r : ℕ) (e : Bool) (m : ℕ) :
    Red k c cr (r+1) e m = Step cr (Acts r (Red k c cr r) (Red k c cr (r-1)) e m) := by
  cases r <;> simp [Red]

section Bridge
variable {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (c cr : ℝ)

def one : Fin n := ⟨1, by omega⟩

/-- alive, not 1, no move left -/
def Dd (d : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  A.filter (fun i => i ≠ one hn ∧ i.val < n - d)
/-- alive, still to move -/
def Rr (d : ℕ) (A : Finset (Fin n)) : Finset (Fin n) := A.filter (fun i => n - d ≤ i.val)

noncomputable def al (A : Finset (Fin n)) : Bool := decide (one hn ∈ A)

def Desc (d : ℕ) (A : Finset (Fin n)) (v : Fin n → ℝ) (o : Out) (X : Finset (Fin n)) : Prop :=
  X ⊆ Dd hn d A ∧ X.card = o.x ∧ v (one hn) = pay c o ∧
  ∀ i, i ≠ one hn → i.val < n - d → v i = if i ∈ X then 1 / (o.s : ℝ) else 0

abbrev St (d : ℕ) (A : Finset (Fin n)) : Out → Prop :=
  Red k c cr (Rr d A).card (al hn A) (Dd hn d A).card

def RAct (idx : Fin n) (A B : Finset (Fin n)) (q : Bool) : Prop :=
  (B = A ∧ q = false) ∨ (∃ t ∈ A.erase idx, B = A.erase t ∧ q = true)

theorem stage2_step (d : ℕ) (hd : d + 1 ≤ n - 2) (A : Finset (Fin n)) (v : Fin n → ℝ)
    (idx : Fin n) (hidx : idx.val = n - (d+1)) (hA : idx ∈ A) :
    Stage2Outcome hn k c cr (d+1) A v ↔
    ∃ B q v0, RAct idx A B q ∧ Stage2Outcome hn k c cr d B v0 ∧
      v = (if q then shiftPayoff idx cr v0 else v0) ∧
      ∀ B' q', RAct idx A B' q' → ∃ w, Stage2Outcome hn k c cr d B' w ∧
        w idx - (if q' then cr else 0) ≤ v0 idx - (if q then cr else 0) := by
  have hlt : n - (d+1) < n := by omega
  have e : (⟨n - (d+1), hlt⟩ : Fin n) = idx := Fin.ext hidx.symm
  rw [Stage2Outcome]
  simp only [hlt, dif_pos, e, hA, if_true]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨t, ht, v0, h1, rfl, ⟨w, hw, hw'⟩, h3⟩)
    · refine ⟨A, false, v, Or.inl ⟨rfl, rfl⟩, h1, by simp, ?_⟩
      rintro B' q' (⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩)
      · exact ⟨v, h1, le_refl _⟩
      · obtain ⟨w, hw, hw'⟩ := h2 t ht
        exact ⟨w, hw, by simpa using hw'⟩
    · refine ⟨A.erase t, true, v0, Or.inr ⟨t, ht, rfl, rfl⟩, h1, by simp, ?_⟩
      rintro B' q' (⟨rfl, rfl⟩ | ⟨t', ht', rfl, rfl⟩)
      · exact ⟨w, hw, by simpa [shiftPayoff] using hw'⟩
      · obtain ⟨w, hw, hw'⟩ := h3 t' ht'
        exact ⟨w, hw, by simpa [shiftPayoff] using hw'⟩
  · rintro ⟨B, q, v0, (⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩), h1, rfl, h3⟩
    · left
      refine ⟨by simpa using h1, fun t ht => ?_⟩
      obtain ⟨w, hw, hw'⟩ := h3 _ _ (Or.inr ⟨t, ht, rfl, rfl⟩)
      exact ⟨w, hw, by simpa using hw'⟩
    · right
      refine ⟨t, ht, v0, h1, by simp, ?_, fun t' ht' => ?_⟩
      · obtain ⟨w, hw, hw'⟩ := h3 _ _ (Or.inl ⟨rfl, rfl⟩)
        exact ⟨w, hw, by simpa [shiftPayoff] using hw'⟩
      · obtain ⟨w, hw, hw'⟩ := h3 _ _ (Or.inr ⟨t', ht', rfl, rfl⟩)
        exact ⟨w, hw, by simpa [shiftPayoff] using hw'⟩

theorem Dd_erase (d) (A : Finset (Fin n)) (t) : Dd hn d (A.erase t) = (Dd hn d A).erase t := by
  ext i; simp only [Dd, Finset.mem_filter, Finset.mem_erase]; tauto
theorem Rr_erase (d) (A : Finset (Fin n)) (t) : Rr d (A.erase t) = (Rr d A).erase t := by
  ext i; simp only [Rr, Finset.mem_filter, Finset.mem_erase]; tauto

variable {d : ℕ} (hd : d + 1 ≤ n - 2) {A : Finset (Fin n)} {idx : Fin n}
  (hidx : idx.val = n - (d+1))
include hd hidx

theorem idx_ne : idx ≠ one hn := by
  intro h; rw [h] at hidx; simp only [one] at hidx; omega

theorem Dd_succ (hA : idx ∈ A) : Dd hn d A = insert idx (Dd hn (d+1) A) := by
  have h1 := idx_ne hn hd hidx
  ext i
  simp only [Dd, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨a, b, h⟩
    by_cases hi : i = idx
    · exact Or.inl hi
    · have : i.val ≠ idx.val := fun h => hi (Fin.ext h)
      exact Or.inr ⟨a, b, by omega⟩
  · rintro (rfl | ⟨a, b, h⟩)
    · exact ⟨hA, h1, by omega⟩
    · exact ⟨a, b, by omega⟩

theorem idx_notMem : idx ∉ Dd hn (d+1) A := by
  simp only [Dd, Finset.mem_filter]; rintro ⟨_, _, h⟩; omega

theorem Rr_succ (hA : idx ∈ A) : Rr (d+1) A = insert idx (Rr d A) := by
  ext i
  simp only [Rr, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨a, h⟩
    by_cases hi : i = idx
    · exact Or.inl hi
    · have : i.val ≠ idx.val := fun h => hi (Fin.ext h)
      exact Or.inr ⟨a, by omega⟩
  · rintro (rfl | ⟨a, h⟩)
    · exact ⟨hA, by omega⟩
    · exact ⟨a, by omega⟩

theorem idx_notMemR : idx ∉ Rr d A := by
  simp only [Rr, Finset.mem_filter]; rintro ⟨_, h⟩; omega

theorem same_of_notMem (hA : idx ∉ A) : Dd hn (d+1) A = Dd hn d A ∧ Rr (d+1) A = Rr d A := by
  constructor
  · ext i
    simp only [Dd, Finset.mem_filter]
    refine and_congr_right fun a => and_congr_right fun b => ?_
    have : i.val ≠ idx.val := fun h => hA (Fin.ext h ▸ a)
    omega
  · ext i
    simp only [Rr, Finset.mem_filter]
    refine and_congr_right fun a => ?_
    have : i.val ≠ idx.val := fun h => hA (Fin.ext h ▸ a)
    omega

theorem act_of_ract (hA : idx ∈ A) {B : Finset (Fin n)} {q : Bool} (h : RAct idx A B q) :
    idx ∈ Dd hn d B ∧
    Acts (Rr d A).card (Red k c cr (Rr d A).card) (Red k c cr ((Rr d A).card - 1)) (al hn A)
      (Dd hn (d+1) A).card (St hn k c cr d B, (Dd hn d B).card, q) := by
  have hD := Dd_succ hn hd hidx hA
  have hn1 := idx_notMem hn hd hidx (A := A)
  have hc : (Dd hn d A).card = (Dd hn (d+1) A).card + 1 := by
    rw [hD, Finset.card_insert_of_notMem hn1]
  have hm : idx ∈ Dd hn d A := by rw [hD]; exact Finset.mem_insert_self _ _
  rcases h with ⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩
  · exact ⟨hm, Or.inl (by simp only [St, hc])⟩
  · obtain ⟨hti, htA⟩ := Finset.mem_erase.1 ht
    refine ⟨by rw [Dd_erase]; exact Finset.mem_erase.2 ⟨fun h => hti h.symm, hm⟩, Or.inr ?_⟩
    simp only [St, Dd_erase, Rr_erase]
    by_cases h1 : t = one hn
    · subst h1
      have a1 : one hn ∉ Dd hn d A := by simp [Dd]
      have a2 : one hn ∉ Rr d A := by
        simp only [Rr, Finset.mem_filter, one]; rintro ⟨_, h⟩; omega
      left
      rw [Finset.erase_eq_of_notMem a1, Finset.erase_eq_of_notMem a2, hc]
      refine ⟨by simp [al, htA], ?_⟩
      have : al hn (A.erase (one hn)) = false := by simp [al]
      rw [this]
    · have hal : al hn (A.erase t) = al hn A := by
        have : one hn ≠ t := fun h => h1 h.symm
        simp [al, this]
      right
      rw [hal]
      by_cases h2 : n - d ≤ t.val
      · right
        have a1 : t ∉ Dd hn d A := by simp only [Dd, Finset.mem_filter]; rintro ⟨_, _, h⟩; omega
        have a2 : t ∈ Rr d A := by simp only [Rr, Finset.mem_filter]; exact ⟨htA, h2⟩
        rw [Finset.erase_eq_of_notMem a1, Finset.card_erase_of_mem a2, hc]
        exact ⟨Finset.card_pos.2 ⟨t, a2⟩, rfl⟩
      · left
        have a1 : t ∈ Dd hn d A := by
          simp only [Dd, Finset.mem_filter]; exact ⟨htA, h1, by omega⟩
        have a2 : t ∉ Rr d A := by simp only [Rr, Finset.mem_filter]; rintro ⟨_, h⟩; omega
        have a3 : t ∈ Dd hn (d+1) A := by
          rw [hD] at a1; exact (Finset.mem_insert.1 a1).resolve_left hti
        rw [Finset.erase_eq_of_notMem a2, Finset.card_erase_of_mem a1, hc]
        exact ⟨Finset.card_pos.2 ⟨t, a3⟩, rfl⟩

theorem ract_of_act (hA : idx ∈ A) {a : Act} (X : Finset (Fin n)) (hX : X ⊆ Dd hn (d+1) A)
    (hXc : X.card + 1 ≤ a.2.1)
    (h : Acts (Rr d A).card (Red k c cr (Rr d A).card) (Red k c cr ((Rr d A).card - 1)) (al hn A)
      (Dd hn (d+1) A).card a) :
    ∃ B q, RAct idx A B q ∧ X ⊆ Dd hn d B ∧ a = (St hn k c cr d B, (Dd hn d B).card, q) := by
  have hD := Dd_succ hn hd hidx hA
  have hn1 := idx_notMem hn hd hidx (A := A)
  have hc : (Dd hn d A).card = (Dd hn (d+1) A).card + 1 := by
    rw [hD, Finset.card_insert_of_notMem hn1]
  have hX' : X ⊆ Dd hn d A := by rw [hD]; exact hX.trans (Finset.subset_insert _ _)
  rcases h with rfl | ⟨he, rfl⟩ | ⟨hm, rfl⟩ | ⟨hr, rfl⟩
  · exact ⟨A, false, Or.inl ⟨rfl, rfl⟩, hX', by simp only [St, hc]⟩
  · have htA : one hn ∈ A := by simpa [al] using he
    have a1 : one hn ∉ Dd hn d A := by simp [Dd]
    have a2 : one hn ∉ Rr d A := by
      simp only [Rr, Finset.mem_filter, one]; rintro ⟨_, h⟩; omega
    have : al hn (A.erase (one hn)) = false := by simp [al]
    refine ⟨A.erase (one hn), true,
      Or.inr ⟨_, Finset.mem_erase.2 ⟨(idx_ne hn hd hidx).symm, htA⟩, rfl, rfl⟩, ?_, ?_⟩
    · rwa [Dd_erase, Finset.erase_eq_of_notMem a1]
    · simp only [St, Dd_erase, Rr_erase]
      rw [Finset.erase_eq_of_notMem a1, Finset.erase_eq_of_notMem a2, hc, this]
  · obtain ⟨t, ht, htX⟩ : ∃ t ∈ Dd hn (d+1) A, t ∉ X :=
      Finset.exists_mem_notMem_of_card_lt_card (by simpa using hXc)
    have hti : t ≠ idx := fun h => hn1 (h ▸ ht)
    have a1 : t ∈ Dd hn d A := by rw [hD]; exact Finset.mem_insert_of_mem ht
    obtain ⟨htA, h1, h2⟩ : t ∈ A ∧ t ≠ one hn ∧ t.val < n - d := by
      simpa only [Dd, Finset.mem_filter] using a1
    have a2 : t ∉ Rr d A := by simp only [Rr, Finset.mem_filter]; rintro ⟨_, h⟩; omega
    have hal : al hn (A.erase t) = al hn A := by
      have : one hn ≠ t := fun h => h1 h.symm
      simp [al, this]
    refine ⟨A.erase t, true, Or.inr ⟨t, Finset.mem_erase.2 ⟨hti, htA⟩, rfl, rfl⟩, ?_, ?_⟩
    · rw [Dd_erase]
      exact fun i hi => Finset.mem_erase.2 ⟨fun h => htX (h ▸ hi), hX' hi⟩
    · simp only [St, Dd_erase, Rr_erase]
      rw [Finset.erase_eq_of_notMem a2, Finset.card_erase_of_mem a1, hc, hal]; rfl
  · obtain ⟨t, a2⟩ := Finset.card_pos.1 hr
    obtain ⟨htA, h2⟩ : t ∈ A ∧ n - d ≤ t.val := by simpa only [Rr, Finset.mem_filter] using a2
    have a1 : t ∉ Dd hn d A := by simp only [Dd, Finset.mem_filter]; rintro ⟨_, _, h⟩; omega
    have hti : t ≠ idx := fun h => idx_notMemR hd hidx (h ▸ a2)
    have hal : al hn (A.erase t) = al hn A := by
      have : one hn ≠ t := fun h => by rw [← h] at h2; simp only [one] at h2; omega
      simp [al, this]
    refine ⟨A.erase t, true, Or.inr ⟨t, Finset.mem_erase.2 ⟨hti, htA⟩, rfl, rfl⟩, ?_, ?_⟩
    · rwa [Dd_erase, Finset.erase_eq_of_notMem a1]
    · simp only [St, Dd_erase, Rr_erase]
      rw [Finset.erase_eq_of_notMem a1, Finset.card_erase_of_mem a2, hc, hal]
omit hd hidx

theorem pick {D : Finset (Fin n)} (hi : idx ∈ D) {z : Out} {b : Bool} (h : ok D.card z b) :
    ∃ X ⊆ D, X.card = z.x ∧ (idx ∈ X ↔ b = true) := by
  have hc := Finset.card_erase_of_mem hi
  have hp := Finset.card_pos.2 ⟨idx, hi⟩
  cases b
  · obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (s := D.erase idx) (n := z.x)
      (by have := h.2; simp at this; omega)
    exact ⟨X, hX.trans (Finset.erase_subset _ _), hXc,
      by simpa using fun h => (Finset.mem_erase.1 (hX h)).1 rfl⟩
  · obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (s := D.erase idx) (n := z.x - 1)
      (by have := h.1; omega)
    have hni : idx ∉ X := fun h => (Finset.mem_erase.1 (hX h)).1 rfl
    refine ⟨insert idx X, Finset.insert_subset hi (hX.trans (Finset.erase_subset _ _)), ?_, by simp⟩
    rw [Finset.card_insert_of_notMem hni, hXc]
    have := h.2; simp at this; omega

theorem par_s {M : ℕ} {z : Out} {b : Bool} (h : ok M z b) : (par z b).s = z.s := by
  cases b
  · rfl
  · have := h.2; simp at this; simp only [par, Out.s, if_true]; omega

theorem par_pay {M : ℕ} {z : Out} {b : Bool} (h : ok M z b) : pay c (par z b) = pay c z := by
  unfold pay; rw [par_s h]; cases b <;> rfl

theorem Dd_zero_card (A : Finset (Fin n)) (h : one hn ∈ A) : (Dd hn 0 A).card + 1 = A.card := by
  have : Dd hn 0 A = A.erase (one hn) := by
    ext i; simp only [Dd, Finset.mem_filter, Finset.mem_erase]
    have := i.isLt
    constructor
    · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, by omega⟩
  rw [this, Finset.card_erase_add_one h]

theorem Rr_zero (A : Finset (Fin n)) : Rr 0 A = ∅ := by
  ext i; simp only [Rr, Finset.mem_filter, Finset.notMem_empty, iff_false]
  have := i.isLt; rintro ⟨_, h⟩; omega

theorem Dd_zero (A : Finset (Fin n)) : Dd hn 0 A = A.erase (one hn) := by
  ext i; simp only [Dd, Finset.mem_filter, Finset.mem_erase]
  have := i.isLt
  constructor
  · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
  · rintro ⟨a, b⟩; exact ⟨b, a, by omega⟩

theorem lift0 (A : Finset (Fin n)) (o : Out) (X : Finset (Fin n)) (h : St hn k c cr 0 A o)
    (hX : X ⊆ Dd hn 0 A) (hXc : X.card = o.x) :
    ∃ v, Stage3Outcome hn k c A v ∧ Desc hn c 0 A v o X := by
  simp only [St, Rr_zero, Finset.card_empty, Red, Term] at h
  by_cases h1 : one hn ∈ A
  · have hc := Dd_zero_card hn A h1
    simp only [al, h1, decide_true, if_true] at h
    obtain ⟨T, hT, hopt, rfl⟩ := h
    have hTX : ((Dd hn 0 A) \ X).card = T := by
      rw [Finset.card_sdiff_of_subset hX, hXc]; simp only; omega
    have hs1 : one hn ∉ Dd hn 0 A \ X := by simp [Dd]
    have hAX : A \ (Dd hn 0 A \ X) = insert (one hn) X := by
      ext i
      rw [Dd_zero] at hX ⊢
      have := @hX i
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert] at this ⊢
      by_cases hi : i = one hn
      · subst hi; simp [h1]
      · by_cases hiX : i ∈ X
        · simp [hiX, (this hiX).2]
        · simp [hi, hiX]
    have h1X : one hn ∉ X := fun h => by simpa [Dd] using hX h
    have hcard : (A \ (Dd hn 0 A \ X)).card = 1 + (Dd hn 0 A).card - T := by
      rw [hAX, Finset.card_insert_of_notMem h1X, hXc]; simp only; omega
    refine ⟨stage3Payoff hn c A (Dd hn 0 A \ X), ?_, hX, hXc, ?_, ?_⟩
    · unfold Stage3Outcome
      have h1' : (⟨1, by omega⟩ : Fin n) ∈ A := h1
      simp only [h1', if_true]
      refine ⟨_, ?_, by rw [hTX]; omega, ?_, rfl⟩
      · rw [Dd_zero]; exact Finset.sdiff_subset
      · intro j hj
        have := hopt j (by omega)
        rw [hTX]
        rwa [hc] at this
    · have h1' : (⟨1, by omega⟩ : Fin n) ∈ A := h1
      simp only [stage3Payoff, h1', if_true, one, pay, Out.s]
      have hcard' := hcard
      rw [hTX, hcard']
      congr 3
      push_cast [Nat.add_sub_assoc (show T ≤ (Dd hn 0 A).card by omega)]
      ring
    · intro i hi _
      have h1' : (⟨1, by omega⟩ : Fin n) ∈ A := h1
      have hi' : i ≠ (⟨1, by omega⟩ : Fin n) := hi
      simp only [stage3Payoff, h1', if_true, hi', if_false, hAX, Finset.mem_insert]
      have hi'' : i ≠ one hn := hi
      have hcx : (insert (one hn) X).card = 1 + ((Dd hn 0 A).card - T) + 0 := by
        rw [Finset.card_insert_of_notMem h1X, hXc]; simp only; omega
      simp only [hi'', false_or, hcx, Out.s, if_true]
  · simp only [al, h1, decide_false] at h
    simp only [Bool.false_eq_true, if_false] at h
    subst h
    have hDA : Dd hn 0 A = A := by rw [Dd_zero, Finset.erase_eq_of_notMem h1]
    have hXA : X = A := by
      rw [hDA] at hX hXc
      exact Finset.eq_of_subset_of_card_le hX (by simp only at hXc; omega)
    subst hXA
    have h1' : (⟨1, by omega⟩ : Fin n) ∉ X := h1
    refine ⟨stage3Payoff hn c X ∅, ?_, hX, hXc, ?_, ?_⟩
    · unfold Stage3Outcome; simp only [h1', if_false]
    · simp [stage3Payoff, h1', one, pay]
    · intro i hi _
      simp [stage3Payoff, h1', Out.s, hDA]

theorem drop0 (A : Finset (Fin n)) (v : Fin n → ℝ) (h : Stage3Outcome hn k c A v) :
    ∃ o X, St hn k c cr 0 A o ∧ Desc hn c 0 A v o X := by
  unfold Stage3Outcome at h
  by_cases h1 : one hn ∈ A
  · have hc := Dd_zero_card hn A h1
    have h1' : (⟨1, by omega⟩ : Fin n) ∈ A := h1
    simp only [h1', if_true] at h
    obtain ⟨T, hT, hTk, hopt, rfl⟩ := h
    have hT' : T ⊆ Dd hn 0 A := by rw [Dd_zero]; exact hT
    have hTc := Finset.card_le_card hT'
    have hr : St hn k c cr 0 A ⟨true, T.card, (Dd hn 0 A).card - T.card, 0⟩ := by
      simp only [St, Rr_zero, Finset.card_empty, Red, Term, al, h1, decide_true, if_true]
      refine ⟨T.card, by omega, ?_, rfl⟩
      intro j hj
      have := hopt j (by omega)
      rwa [← hc] at this
    have hXc : (Dd hn 0 A \ T).card = (Dd hn 0 A).card - T.card :=
      Finset.card_sdiff_of_subset hT'
    refine ⟨_, Dd hn 0 A \ T, hr, Finset.sdiff_subset, hXc, ?_, ?_⟩
    · have hAT : (A \ T).card = 1 + ((Dd hn 0 A).card - T.card) + 0 := by
        rw [Finset.card_sdiff_of_subset (hT.trans (Finset.erase_subset _ _))]; omega
      simp only [stage3Payoff, h1', if_true, one, pay, Out.s, hAT]
    · intro i hi _
      have hi' : i ≠ (⟨1, by omega⟩ : Fin n) := hi
      have hAT : (A \ T).card = 1 + ((Dd hn 0 A).card - T.card) + 0 := by
        rw [Finset.card_sdiff_of_subset (hT.trans (Finset.erase_subset _ _))]; omega
      have : i ∈ A \ T ↔ i ∈ Dd hn 0 A \ T := by
        rw [Dd_zero]; simp only [Finset.mem_sdiff, Finset.mem_erase]
        have hi2 : i ≠ one hn := hi
        tauto
      simp only [stage3Payoff, h1', if_true, hi', if_false, this, Out.s, hAT]
  · have h1' : (⟨1, by omega⟩ : Fin n) ∉ A := h1
    simp only [h1', if_false] at h
    subst h
    have hDA : Dd hn 0 A = A := by rw [Dd_zero, Finset.erase_eq_of_notMem h1]
    refine ⟨⟨false, 0, (Dd hn 0 A).card, 0⟩, Dd hn 0 A, ?_, subset_rfl, rfl, ?_, ?_⟩
    · simp [St, Rr_zero, Red, Term, al, h1]
    · simp [stage3Payoff, h1', one, pay]
    · intro i hi _
      simp [stage3Payoff, h1', Out.s, hDA]

/-- Every symmetric outcome is realised by a real Stage-2 outcome, with any choice of survivors. -/
theorem lift : ∀ d, d ≤ n - 2 → ∀ (A : Finset (Fin n)) (o : Out) (X : Finset (Fin n)),
    St hn k c cr d A o → X ⊆ Dd hn d A → X.card = o.x →
    ∃ v, Stage2Outcome hn k c cr d A v ∧ Desc hn c d A v o X := by
  intro d
  induction d with
  | zero => intro _ A o X h hX hXc; simpa only [Stage2Outcome] using lift0 hn k c cr A o X h hX hXc
  | succ d ih =>
    intro hd A o X h hX hXc
    have hlt : n - (d+1) < n := by omega
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin n, idx.val = n - (d+1) := ⟨⟨_, hlt⟩, rfl⟩
    by_cases hA : idx ∈ A
    · have hR : (Rr (d+1) A).card = (Rr d A).card + 1 := by
        rw [Rr_succ hd hidx hA, Finset.card_insert_of_notMem (idx_notMemR hd hidx)]
      simp only [St, hR, Red_succ] at h
      obtain ⟨a, ha, z, b, hz, hok, rfl, hdev⟩ := h
      have hiX : idx ∉ X := fun h => idx_notMem hn hd hidx (hX h)
      have hXM : X.card + 1 ≤ a.2.1 := by
        rw [hXc]; have h1 := hok.1; have h2 := hok.2
        cases b <;> simp [par] at h2 ⊢ <;> omega
      obtain ⟨B, q, hB, hXB, rfl⟩ := ract_of_act hn k c cr hd hidx hA X hX hXM ha
      have hiB := (act_of_ract hn k c cr hd hidx hA hB).1
      obtain ⟨X', hX', hXc', hbX, hXX⟩ : ∃ X' ⊆ Dd hn d B, X'.card = z.x ∧
          (idx ∈ X' ↔ b = true) ∧ ∀ i, i ≠ idx → (i ∈ X' ↔ i ∈ X) := by
        cases b
        · exact ⟨X, hXB, by simpa [par] using hXc, by simpa using hiX, fun _ _ => Iff.rfl⟩
        · refine ⟨insert idx X, Finset.insert_subset hiB hXB, ?_, by simp, ?_⟩
          · have h2 := hok.2
            simp [par] at h2 hXc
            rw [Finset.card_insert_of_notMem hiX, hXc]; omega
          · intro i hi; simp [hi]
      obtain ⟨v0, hv0, hD0⟩ := ih (by omega) B z X' hz hX' hXc'
      have hival : ∀ {B' : Finset (Fin n)} {z' : Out} {b' : Bool} {w : Fin n → ℝ} {Y},
          Desc hn c d B' w z' Y → (idx ∈ Y ↔ b' = true) →
          w idx = if b' then 1 / (z'.s : ℝ) else 0 := by
        intro B' z' b' w Y hw hY
        rw [hw.2.2.2 idx (idx_ne hn hd hidx) (by omega)]
        simp only [hY]
      refine ⟨if q then shiftPayoff idx cr v0 else v0, ?_, hX, hXc, ?_, ?_⟩
      · rw [stage2_step hn k c cr d hd A _ idx hidx hA]
        refine ⟨B, q, v0, hB, hv0, rfl, ?_⟩
        intro B' q' hB'
        obtain ⟨hiB', hact⟩ := act_of_ract hn k c cr hd hidx hA hB'
        obtain ⟨z', b', hz', hok', hle⟩ := hdev _ hact
        obtain ⟨Y, hY, hYc, hYb⟩ := pick hiB' hok'
        obtain ⟨w, hw, hDw⟩ := ih (by omega) B' z' Y hz' hY hYc
        refine ⟨w, hw, ?_⟩
        rw [hival hDw hYb, hival hD0 hbX]
        exact hle
      · rw [par_pay c hok, ← hD0.2.2.1]
        cases q
        · simp
        · simp [shiftPayoff, (idx_ne hn hd hidx).symm]
      · intro i hi hid
        have hii : i ≠ idx := fun h => by rw [h] at hid; omega
        have := hD0.2.2.2 i hi (by omega)
        simp only [hXX i hii] at this
        rw [par_s hok, ← this]
        cases q
        · simp
        · simp [shiftPayoff, hii]
    · obtain ⟨h1, h2⟩ := same_of_notMem hn hd hidx hA
      simp only [St, h1, h2] at h hX
      obtain ⟨v, hv, hDv⟩ := ih (by omega) A o X h hX hXc
      refine ⟨v, ?_, by rw [h1]; exact hX, hXc, hDv.2.2.1, fun i hi hid => hDv.2.2.2 i hi (by omega)⟩
      have e : (⟨n - (d+1), hlt⟩ : Fin n) = idx := Fin.ext hidx.symm
      rw [Stage2Outcome]
      simp only [hlt, dif_pos, e, hA, if_false]
      exact hv

/-- Every real Stage-2 outcome comes from a symmetric outcome. -/
theorem drop : ∀ d, d ≤ n - 2 → ∀ (A : Finset (Fin n)) (v : Fin n → ℝ),
    Stage2Outcome hn k c cr d A v → ∃ o X, St hn k c cr d A o ∧ Desc hn c d A v o X := by
  intro d
  induction d with
  | zero => intro _ A v h; exact drop0 hn k c cr A v (by simpa only [Stage2Outcome] using h)
  | succ d ih =>
    intro hd A v h
    have hlt : n - (d+1) < n := by omega
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin n, idx.val = n - (d+1) := ⟨⟨_, hlt⟩, rfl⟩
    by_cases hA : idx ∈ A
    · have hR : (Rr (d+1) A).card = (Rr d A).card + 1 := by
        rw [Rr_succ hd hidx hA, Finset.card_insert_of_notMem (idx_notMemR hd hidx)]
      rw [stage2_step hn k c cr d hd A _ idx hidx hA] at h
      obtain ⟨B, q, v0, hB, hv0, rfl, hdev⟩ := h
      have key : ∀ {B' : Finset (Fin n)} {q' : Bool} {w : Fin n → ℝ}, RAct idx A B' q' →
          Stage2Outcome hn k c cr d B' w → ∃ z b X, St hn k c cr d B' z ∧
            ok (Dd hn d B').card z b ∧ Desc hn c d B' w z X ∧ (idx ∈ X ↔ b = true) ∧
            w idx = if b then 1 / (z.s : ℝ) else 0 := by
        intro B' q' w hB' hw
        obtain ⟨z, X, hz, hDz⟩ := ih (by omega) B' w hw
        have hiB := (act_of_ract hn k c cr hd hidx hA hB').1
        refine ⟨z, decide (idx ∈ X), X, hz, ⟨?_, ?_⟩, hDz, by simp, ?_⟩
        · rw [← hDz.2.1]; exact Finset.card_le_card hDz.1
        · by_cases hiX : idx ∈ X
          · simp only [hiX, decide_true, if_true, ← hDz.2.1]
            exact Finset.card_pos.2 ⟨_, hiX⟩
          · simp only [hiX, decide_false, ← hDz.2.1]
            have : X.card < (Dd hn d B').card :=
              Finset.card_lt_card ⟨hDz.1, fun h => hiX (h hiB)⟩
            simpa using this
        · rw [hDz.2.2.2 idx (idx_ne hn hd hidx) (by omega)]; simp
      obtain ⟨z, b, X, hz, hok, hDz, hb, hvz⟩ := key hB hv0
      have hact := (act_of_ract hn k c cr hd hidx hA hB).2
      refine ⟨par z b, X.erase idx, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [St, hR, Red_succ]
        refine ⟨_, hact, z, b, hz, hok, rfl, ?_⟩
        intro a' ha'
        have hpos : (∅ : Finset (Fin n)).card + 1 ≤ a'.2.1 := by
          rcases ha' with rfl | ⟨_, rfl⟩ | ⟨h, rfl⟩ | ⟨_, rfl⟩ <;> simp <;> simpa using h
        obtain ⟨B', q', hB', -, rfl⟩ :=
          ract_of_act hn k c cr hd hidx hA ∅ (Finset.empty_subset _) hpos ha'
        obtain ⟨w, hw, hle⟩ := hdev B' q' hB'
        obtain ⟨z', b', X', hz', hok', -, -, hvz'⟩ := key hB' hw
        refine ⟨z', b', hz', hok', ?_⟩
        rw [hvz, hvz'] at hle
        exact hle
      · intro i hi
        obtain ⟨hii, hiX⟩ := Finset.mem_erase.1 hi
        have h2 : i ∈ Dd hn d A := by
          have := hDz.1 hiX
          rcases hB with ⟨rfl, _⟩ | ⟨t, _, rfl, _⟩
          · exact this
          · rw [Dd_erase] at this; exact Finset.mem_of_mem_erase this
        rw [Dd_succ hn hd hidx hA] at h2
        exact (Finset.mem_insert.1 h2).resolve_left hii
      · cases b
        · have : idx ∉ X := by simpa using hb
          rw [Finset.erase_eq_of_notMem this, hDz.2.1]; rfl
        · have : idx ∈ X := by simpa using hb
          rw [Finset.card_erase_of_mem this, hDz.2.1]; rfl
      · rw [par_pay c hok, ← hDz.2.2.1]
        cases q
        · simp
        · simp [shiftPayoff, (idx_ne hn hd hidx).symm]
      · intro i hi hid
        have hii : i ≠ idx := fun h => by rw [h] at hid; omega
        have := hDz.2.2.2 i hi (by omega)
        rw [par_s hok]
        simp only [Finset.mem_erase, hii, ne_eq, not_false_eq_true, true_and]
        rw [← this]
        cases q
        · simp
        · simp [shiftPayoff, hii]
    · obtain ⟨h1, h2⟩ := same_of_notMem hn hd hidx hA
      have e : (⟨n - (d+1), hlt⟩ : Fin n) = idx := Fin.ext hidx.symm
      rw [Stage2Outcome] at h
      simp only [hlt, dif_pos, e, hA, if_false] at h
      obtain ⟨o, X, ho, hDv⟩ := ih (by omega) A v h
      exact ⟨o, X, by simpa only [St, h1, h2] using ho, by rw [h1]; exact hDv.1, hDv.2.1, hDv.2.2.1,
        fun i hi hid => hDv.2.2.2 i hi (by omega)⟩

include hn in
theorem card_low : (Finset.univ.filter (fun i : Fin n => n - (n-2) ≤ i.val)).card = n - 2 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => n - (n-2) ≤ i.val)
  have h2 : Finset.univ.filter (fun i : Fin n => ¬ n - (n-2) ≤ i.val)
      = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [h2, Finset.card_pair (by simp)] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Suppression in the source statement is the same as suppression in the symmetric game. -/
theorem suppression_iff_red : UniversalSuppression n k hn ↔
    ∃ c cr : ℝ, 0 < c ∧ 0 < cr ∧ ∀ u v : Out,
      Red k c cr (n-2) true 1 u → Red k c cr (n-2) true 0 v → pay c v < pay c u := by
  have z0 : (⟨0, by omega⟩ : Fin n) ≠ one hn := by simp [one]
  have hP : (Rr (n-2) (PassSet n)).card = n - 2 := card_low hn
  have hC : (Rr (n-2) (ChallengeSet hn)).card = n - 2 := by
    unfold ChallengeSet
    rw [Rr_erase, Finset.erase_eq_of_notMem]
    · exact card_low hn
    · simp only [Rr, Finset.mem_filter]; rintro ⟨_, h⟩; omega
  have hPD : Dd hn (n-2) (PassSet n) = {⟨0, by omega⟩} := by
    ext i; simp only [Dd, PassSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, one, ne_eq]; omega
  have hCD : Dd hn (n-2) (ChallengeSet hn) = ∅ := by
    unfold ChallengeSet
    have := Dd_erase hn (n-2) (PassSet n) ⟨0, by omega⟩
    rw [hPD] at this
    simpa [PassSet] using this
  have aP : al hn (PassSet n) = true := by simp [al, PassSet]
  have aC : al hn (ChallengeSet hn) = true := by simp [al, ChallengeSet, z0.symm]
  unfold UniversalSuppression
  refine exists_congr fun c => exists_congr fun cr => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  constructor
  · intro H u v hu hv
    have hu' : St hn k c cr (n-2) (PassSet n) u := by
      simpa only [St, hP, hPD, aP, Finset.card_singleton] using hu
    have hv' : St hn k c cr (n-2) (ChallengeSet hn) v := by
      simpa only [St, hC, hCD, aC, Finset.card_empty] using hv
    have xle : ∀ (r : ℕ) (e : Bool) (m : ℕ) (o : Out), Red k c cr r e m o → o.x ≤ m := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r ihr =>
      intro e m o ho
      cases r with
      | zero =>
        cases e
        · simp only [Red, Term, Bool.false_eq_true, if_false] at ho; subst ho; exact le_rfl
        · simp only [Red, Term, if_true] at ho; obtain ⟨T, _, _, rfl⟩ := ho; exact Nat.sub_le _ _
      | succ r =>
        rw [Red_succ] at ho
        obtain ⟨a, ha, z, b, hz, hok, rfl, -⟩ := ho
        have hM : a.2.1 ≤ m + 1 := by
          rcases ha with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
        have h1 := hok.1; have h2 := hok.2
        cases b <;> simp [par] at h2 ⊢ <;> omega
    obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq
      (s := Dd hn (n-2) (PassSet n)) (n := u.x) (by rw [hPD]; exact xle _ _ _ _ hu)
    obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq
      (s := Dd hn (n-2) (ChallengeSet hn)) (n := v.x) (by rw [hCD]; exact xle _ _ _ _ hv)
    obtain ⟨u', hu1, hu2⟩ := lift hn k c cr _ le_rfl _ _ X hu' hX hXc
    obtain ⟨v', hv1, hv2⟩ := lift hn k c cr _ le_rfl _ _ Y hv' hY hYc
    rw [← hu2.2.2.1, ← hv2.2.2.1]
    exact H u' v' hu1 hv1
  · intro H u v hu hv
    obtain ⟨o, X, ho, hDo⟩ := drop hn k c cr _ le_rfl _ _ hu
    obtain ⟨p, Y, hp, hDp⟩ := drop hn k c cr _ le_rfl _ _ hv
    have := H o p (by simpa only [St, hP, hPD, aP, Finset.card_singleton] using ho)
      (by simpa only [St, hC, hCD, aC, Finset.card_empty] using hp)
    rw [← hDo.2.2.1, ← hDp.2.2.1] at this
    exact this

end Bridge
end ThirdPartyRetaliationSuppression

namespace ThirdPartyRetaliationSuppression

/-! ### Working rules for the symmetric game -/

/-- states reached by an attack of the mover; `r` movers remain after him -/
def Kid (r : ℕ) (e : Bool) (m : ℕ) (e' : Bool) (m' r' : ℕ) : Prop :=
  (e = true ∧ e' = false ∧ m' = m+1 ∧ r' = r) ∨ (1 ≤ m ∧ e' = e ∧ m' = m ∧ r' = r) ∨
  (1 ≤ r ∧ e' = e ∧ m' = m+1 ∧ r' = r-1)

noncomputable def fate (z : Out) (b : Bool) : ℝ := if b then 1 / (z.s : ℝ) else 0

/-- passing and each attack can be worth at most `v` to the mover -/
def Dev (k : ℕ) (c cr : ℝ) (r : ℕ) (e : Bool) (m : ℕ) (v : ℝ) : Prop :=
  (∃ z b, Red k c cr r e (m+1) z ∧ ok (m+1) z b ∧ fate z b ≤ v) ∧
  ∀ e' m' r', Kid r e m e' m' r' → ∃ z b, Red k c cr r' e' m' z ∧ ok m' z b ∧ fate z b - cr ≤ v

variable {k : ℕ} {c cr : ℝ}

theorem fate_nonneg (z b) : 0 ≤ fate z b := by unfold fate; split_ifs <;> positivity

theorem dev_iff {r e m v} : Dev k c cr r e m v ↔
    ∀ a', Acts r (Red k c cr r) (Red k c cr (r-1)) e m a' →
      ∃ z' b', a'.1 z' ∧ ok a'.2.1 z' b' ∧ val cr z' b' a'.2.2 ≤ v := by
  constructor
  · rintro ⟨⟨z, b, h1, h2, h3⟩, h⟩ a' (rfl | ⟨he, rfl⟩ | ⟨hm, rfl⟩ | ⟨hr, rfl⟩)
    · exact ⟨z, b, h1, h2, by simpa [val, fate] using h3⟩
    · obtain ⟨z, b, h1, h2, h3⟩ := h _ _ _ (Or.inl ⟨he, rfl, rfl, rfl⟩)
      exact ⟨z, b, h1, h2, by simpa [val, fate] using h3⟩
    · obtain ⟨z, b, h1, h2, h3⟩ := h _ _ _ (Or.inr (Or.inl ⟨hm, rfl, rfl, rfl⟩))
      exact ⟨z, b, h1, h2, by simpa [val, fate] using h3⟩
    · obtain ⟨z, b, h1, h2, h3⟩ := h _ _ _ (Or.inr (Or.inr ⟨hr, rfl, rfl, rfl⟩))
      exact ⟨z, b, h1, h2, by simpa [val, fate] using h3⟩
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨z, b, h1, h2, h3⟩ := h _ (Or.inl rfl)
      exact ⟨z, b, h1, h2, by simpa [val, fate] using h3⟩
    · rintro e' m' r' (⟨he, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩)
      · obtain ⟨z, b, h1, h2, h3⟩ := h _ (Or.inr (Or.inl ⟨he, rfl⟩))
        exact ⟨z, b, h1, h2, by simpa [val, fate] using h3⟩
      · obtain ⟨z, b, h1, h2, h3⟩ := h _ (Or.inr (Or.inr (Or.inl ⟨hm, rfl⟩)))
        exact ⟨z, b, h1, h2, by simpa [val, fate] using h3⟩
      · obtain ⟨z, b, h1, h2, h3⟩ := h _ (Or.inr (Or.inr (Or.inr ⟨hr, rfl⟩)))
        exact ⟨z, b, h1, h2, by simpa [val, fate] using h3⟩

theorem red_pass {r e m z b} (hz : Red k c cr r e (m+1) z) (hb : ok (m+1) z b)
    (hd : Dev k c cr r e m (fate z b)) : Red k c cr (r+1) e m (par z b) := by
  rw [Red_succ]
  refine ⟨_, Or.inl rfl, z, b, hz, hb, rfl, ?_⟩
  have := dev_iff.1 hd
  simpa [val, fate] using this

theorem red_atk {r e m e' m' r' z b} (hK : Kid r e m e' m' r') (hz : Red k c cr r' e' m' z)
    (hb : ok m' z b) (hd : Dev k c cr r e m (fate z b - cr)) :
    Red k c cr (r+1) e m (par z b) := by
  rw [Red_succ]
  have hd := dev_iff.1 hd
  rcases hK with ⟨he, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩
  · exact ⟨_, Or.inr (Or.inl ⟨he, rfl⟩), z, b, hz, hb, rfl, by simpa [val, fate] using hd⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨hm, rfl⟩)), z, b, hz, hb, rfl, by simpa [val, fate] using hd⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨hr, rfl⟩)), z, b, hz, hb, rfl, by simpa [val, fate] using hd⟩

/-- An outcome comes from a pass, or from an attack that the attacker survives. -/
theorem red_inv (hcr : 0 < cr) {r e m o} (h : Red k c cr (r+1) e m o) :
    (∃ z b, Red k c cr r e (m+1) z ∧ ok (m+1) z b ∧ o = par z b ∧ Dev k c cr r e m (fate z b)) ∨
    (∃ e' m' r' z, Kid r e m e' m' r' ∧ Red k c cr r' e' m' z ∧ ok m' z true ∧
      o = par z true ∧ Dev k c cr r e m (1 / (z.s : ℝ) - cr)) := by
  rw [Red_succ] at h
  obtain ⟨a, ha, z, b, hz, hb, rfl, hd⟩ := h
  have hd' := dev_iff.2 hd
  have key : a.2.2 = true → b = true := by
    intro hq
    obtain ⟨⟨z', b', -, -, h3⟩, -⟩ := hd'
    by_contra hbf
    have hbf : b = false := by simpa using hbf
    have := fate_nonneg z' b'
    rw [hq, hbf] at h3; simp [val] at h3; linarith
  rcases ha with rfl | ⟨he, rfl⟩ | ⟨hm, rfl⟩ | ⟨hr, rfl⟩
  · exact Or.inl ⟨z, b, hz, hb, rfl, by simpa [val, fate] using hd'⟩
  · have hbt := key rfl; subst hbt
    exact Or.inr ⟨_, _, _, z, Or.inl ⟨he, rfl, rfl, rfl⟩, hz, hb, rfl, by simpa [val] using hd'⟩
  · have hbt := key rfl; subst hbt
    exact Or.inr ⟨_, _, _, z, Or.inr (Or.inl ⟨hm, rfl, rfl, rfl⟩), hz, hb, rfl,
      by simpa [val] using hd'⟩
  · have hbt := key rfl; subst hbt
    exact Or.inr ⟨_, _, _, z, Or.inr (Or.inr ⟨hr, rfl, rfl, rfl⟩), hz, hb, rfl,
      by simpa [val] using hd'⟩

def en (e : Bool) : ℕ := if e then 1 else 0

theorem s_eq (o : Out) : o.s = en o.al + o.x + o.y := rfl

/-- Counting: each attacker survives, so the table is at most survivors + surviving movers + checker kills. -/
theorem count (hcr : 0 < cr) : ∀ r e m o, Red k c cr r e m o →
    en e + m + r ≤ o.s + o.y + o.j ∧ (o.al = false → o.j = 0) ∧ (e = false → o.al = false) ∧
    o.j ≤ k ∧ o.x ≤ m ∧ o.y ≤ r ∧ o.s + o.j ≤ en e + m + r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro e m o h
  cases r with
  | zero =>
    cases e
    · simp only [Red, Term, Bool.false_eq_true, if_false] at h; subst h; simp [Out.s, en]
    · simp only [Red, Term, if_true] at h; obtain ⟨T, hT, -, rfl⟩ := h
      simp [Out.s, en]; omega
  | succ r =>
    rcases red_inv hcr h with ⟨z, b, hz, hb, rfl, -⟩ | ⟨e', m', r', z, hK, hz, hb, rfl, -⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih r (by omega) _ _ _ hz
      rw [par_s hb]
      cases b
      · have := hb.2; simp at this
        simp only [par, Bool.false_eq_true, if_false]
        refine ⟨by omega, h2, h3, h4, by omega, by omega, by omega⟩
      · have := hb.2; simp at this
        simp only [par, if_true]
        refine ⟨by omega, h2, h3, h4, by omega, by omega, by omega⟩
    · have hr' : r' < r+1 := by rcases hK with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih r' hr' _ _ _ hz
      rw [par_s hb]
      have := hb.2; simp at this
      simp only [par, if_true]
      rcases hK with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩
      · have e1 : en true = 1 := rfl
        have e2 : en false = 0 := rfl
        rw [e2] at h1 h7
        rw [e1]
        exact ⟨by omega, h2, fun h => (by cases h), h4, by omega, by omega, by omega⟩
      · refine ⟨by omega, h2, h3, h4, by omega, by omega, by omega⟩
      · refine ⟨by omega, h2, h3, h4, by omega, by omega, by omega⟩

/-- `q` = largest table at which a last mover gains by an attack (up to ties) -/
structure IsQ (cr : ℝ) (q : ℕ) : Prop where
  pos : 1 ≤ q
  le : (q : ℝ) * (q - 1) * cr ≤ 1
  gt : 1 < (q : ℝ) * (q + 1) * cr

theorem exists_q (hcr : 0 < cr) (h1 : cr ≤ 1/2) : ∃ q, IsQ cr q := by
  have hex : ∃ q : ℕ, 1 < ((q:ℝ)+1) * ((q+1) + 1) * cr := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1/cr)
    refine ⟨N, ?_⟩
    have h0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have : 1 < N * cr := by rwa [div_lt_iff₀ hcr] at hN
    nlinarith [mul_nonneg h0 hcr.le, mul_nonneg (mul_nonneg h0 h0) hcr.le]
  classical
  refine ⟨Nat.find hex + 1, by omega, ?_, by exact_mod_cast Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; simp
  · have := Nat.find_min hex (Nat.sub_lt h one_pos)
    rw [not_lt] at this
    have hc : ((Nat.find hex - 1 : ℕ) : ℝ) = (Nat.find hex : ℝ) - 1 := by
      rw [Nat.cast_sub h]; simp
    rw [hc] at this
    push_cast
    nlinarith

/-- above `q`, a single kill does not pay -/
theorem single_loss {q M : ℕ} (hq : IsQ cr q) (hcr : 0 < cr) (hM : q < M) :
    1 / ((M - 1 : ℕ) : ℝ) - cr < 1 / (M : ℝ) := by
  have h1 := hq.pos
  have hM1 : (q:ℝ) + 1 ≤ M := by exact_mod_cast hM
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast h1
  rw [Nat.cast_sub (by omega)]
  push_cast
  have h2 : (0:ℝ) < M - 1 := by linarith
  have h3 : (0:ℝ) < M := by linarith
  have h4 : 1 < (M:ℝ) * (M-1) * cr := by
    refine lt_of_lt_of_le hq.gt (mul_le_mul_of_nonneg_right ?_ hcr.le); nlinarith
  have : 1 / ((M:ℝ)-1) - 1/M = 1 / (M * (M-1)) := by field_simp; ring
  have h5 : 1 / ((M:ℝ) * (M-1)) < cr := by rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-- Attacks at a table above `q` need many movers. -/
theorem theta {q : ℕ} (hq : IsQ cr q) (hcr : 0 < cr) : ∀ r m o, Red k c cr r false m o →
    q < m + r → o.s < m + r → m + r + 1 ≤ r + q ∧ (m + r + 1 = r + q → o.s + 1 ≤ q) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m o h hM hs
  cases r with
  | zero =>
    simp only [Red, Term, Bool.false_eq_true, if_false] at h; subst h; simp [Out.s] at hs
  | succ r =>
    rcases red_inv hcr h with ⟨z, b, hz, hb, rfl, -⟩ | ⟨e', m', r', z, hK, hz, hb, rfl, hd⟩
    · rw [par_s hb] at hs ⊢
      have := ih r (by omega) _ _ hz (by omega) (by omega)
      omega
    · rw [par_s hb] at hs ⊢
      obtain ⟨⟨z1, b1, hz1, hb1, hv1⟩, -⟩ := hd
      have C := count hcr _ _ _ _ hz
      by_cases hf : z1.s < m + (r+1)
      · have := ih r (by omega) _ _ hz1 (by omega) (by omega); omega
      · have C1 := count hcr _ _ _ _ hz1
        simp [en] at C1
        have e1 : z1.s = m + (r+1) := by omega
        have hb1t : b1 = true := by
          by_contra hbf
          have := hb1.2; simp [hbf] at this
          have := s_eq z1; rw [C1.2.2.1] at this; simp [en] at this; omega
        rw [hb1t] at hv1; simp only [fate, if_true, e1] at hv1
        have hfull : z.s ≠ m + r := by
          intro h
          have := single_loss hq hcr hM
          rw [show m + (r+1) - 1 = m + r by omega, ← h] at this
          linarith
        rcases hK with ⟨h0, -⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩
        · simp at h0
        · simp [en] at C
          by_cases hM' : q < m' + r'
          · have := ih r' (by omega) _ _ hz hM' (by omega); omega
          · have hr0 : r' ≠ 0 := by
              rintro rfl
              simp only [Red, Term, Bool.false_eq_true, if_false] at hz
              subst hz; simp [Out.s] at hfull
            omega
        · simp [en] at C
          by_cases hM' : q < m + 1 + (r - 1)
          · have := ih (r-1) (by omega) _ _ hz hM' (by omega); omega
          · omega

theorem lambda {q : ℕ} (hq : IsQ cr q) (hcr : 0 < cr) : ∀ r m o, Red k c cr r false m o →
    o.s < m + r → q ≤ o.s → m + r + 1 ≤ o.y + q := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m o h hs hsq
  cases r with
  | zero =>
    simp only [Red, Term, Bool.false_eq_true, if_false] at h; subst h; simp [Out.s] at hs
  | succ r =>
    rcases red_inv hcr h with ⟨z, b, hz, hb, rfl, -⟩ | ⟨e', m', r', z, hK, hz, hb, rfl, hd⟩
    · rw [par_s hb] at hs hsq
      have := ih r (by omega) _ _ hz (by omega) hsq
      cases b <;> simp [par] <;> omega
    · rw [par_s hb] at hs hsq
      have C := count hcr _ _ _ _ hz
      simp only [par, if_true]
      have hy : ∀ {a t}, Red k c cr t false a z → z.s = a + t → z.y = t := by
        intro a t h1 h2
        have := count hcr _ _ _ _ h1
        have h3 := s_eq z; rw [this.2.2.1 rfl] at h3; simp [en] at h3; omega
      by_cases hf : z.s = m + r
      · obtain ⟨⟨z1, b1, hz1, hb1, hv1⟩, -⟩ := hd
        have C1 := count hcr _ _ _ _ hz1
        simp [en] at C1
        have hn : z1.s < m + (r+1) := by
          by_contra hf1
          have e1 : z1.s = m + (r+1) := by omega
          have hb1t : b1 = true := by
            by_contra hbf
            have := hb1.2; simp [hbf] at this
            have := s_eq z1; rw [C1.2.2.1] at this; simp [en] at this; omega
          rw [hb1t] at hv1; simp only [fate, if_true, e1] at hv1
          have := single_loss (M := m + (r+1)) hq hcr (by omega)
          rw [show m + (r+1) - 1 = m + r by omega, ← hf] at this
          linarith
        have := theta hq hcr _ _ _ hz1 (by omega) (by omega)
        rcases hK with ⟨h0, -⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩
        · simp at h0
        · have := hy hz hf; omega
        · have := hy hz (by omega); omega
      · rcases hK with ⟨h0, -⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩
        · simp at h0
        · simp [en] at C
          have := ih r' (by omega) _ _ hz (by omega) hsq; omega
        · simp [en] at C
          have := ih (r-1) (by omega) _ _ hz (by omega) hsq; omega

theorem quad_ineq {q w : ℕ} (hq : 1 ≤ q) (hw : 3 ≤ w) (h : (q:ℝ) * (q-1) ≤ w) :
    ((q:ℝ) - 1) * (w+1) ≤ (w + 3 - 2*q) * (w + 2 - q) := by
  have a4 : (3:ℝ) ≤ w := by exact_mod_cast hw
  rcases Nat.lt_or_ge q 3 with h3 | h3
  · interval_cases q <;> push_cast <;> nlinarith
  · have h' : (3:ℝ) ≤ q := by exact_mod_cast h3
    have h5 : (0:ℝ) ≤ w + 6 - 4*q := by nlinarith
    have h6 := mul_nonneg (by linarith : (0:ℝ) ≤ w) h5
    nlinarith

/-- With 1 dead and `1/(w+1) < c_r < 1/w`, nobody attacks at a table of at least `w+2-q`. -/
theorem psi {q w : ℕ} (hw : 3 ≤ w) (hq : IsQ cr q) (hcr : 0 < cr) (h1 : 1 < (w+1) * cr)
    (h2 : w * cr < 1) : ∀ r m o, Red k c cr r false m o → w + 2 ≤ m + r + q → o.s = m + r := by
  have hqw : q * (q-1) ≤ w := by
    have hqp := hq.pos
    have hle := hq.le
    by_contra hh
    have h3 : w + 1 ≤ q * (q-1) := by omega
    have h3 : ((w:ℝ) + 1) ≤ q * (q - 1) := by
      have : ((w + 1 : ℕ) : ℝ) ≤ ((q * (q-1) : ℕ) : ℝ) := by exact_mod_cast h3
      rw [Nat.cast_mul, Nat.cast_sub hqp] at this; push_cast at this; exact this
    nlinarith
  have hqw' : q + q ≤ w + 1 := by
    have hqp := hq.pos
    rcases Nat.lt_or_ge q 3 with h | h
    · omega
    · obtain ⟨p, rfl⟩ : ∃ p, q = p + 3 := ⟨q-3, by omega⟩
      simp only [show p + 3 - 1 = p + 2 by omega] at hqw; nlinarith
  have hqM : ∀ M, w + 2 ≤ M + q → q < M := fun M h => by omega
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m o h hM
  by_contra hne
  have C0 := count hcr _ _ _ _ h
  simp [en] at C0
  have hlt : o.s < m + r := by omega
  cases r with
  | zero =>
    simp only [Red, Term, Bool.false_eq_true, if_false] at h; subst h; simp [Out.s] at hlt
  | succ r =>
    rcases red_inv hcr h with ⟨z, b, hz, hb, rfl, -⟩ | ⟨e', m', r', z, hK, hz, hb, rfl, hd⟩
    · rw [par_s hb] at hlt
      have := ih r (by omega) _ _ hz (by omega); omega
    · obtain ⟨⟨z1, b1, hz1, hb1, hv1⟩, -⟩ := hd
      have C1 := count hcr _ _ _ _ hz1
      have e1 := ih r (by omega) _ _ hz1 (by omega)
      simp [en] at C1
      have hb1t : b1 = true := by
        by_contra hbf
        have := hb1.2; simp [hbf] at this
        have := s_eq z1; rw [C1.2.2.1] at this; simp [en] at this; omega
      rw [hb1t] at hv1
      simp only [fate, if_true, e1] at hv1
      set M := m + (r+1) with hMd
      have e1' : m + 1 + r = M := by omega
      rw [e1'] at hv1
      have L := lambda hq hcr _ _ _ h (by omega)
      have hs2 : 2 * z.s ≥ M ∧ 1 ≤ z.s := by
        have C := count hcr _ _ _ _ hz
        have := hb.2; simp at this
        have hse := s_eq z
        rcases hK with ⟨h0, -⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩
        · simp at h0
        · have hj := C.2.1 (C.2.2.1 rfl)
          rw [C.2.2.1 rfl] at hse; simp [en] at hse C; omega
        · have hj := C.2.1 (C.2.2.1 rfl)
          rw [C.2.2.1 rfl] at hse; simp [en] at hse C; omega
      rw [par_s hb] at L hlt
      have hyx : (par z true).y ≤ z.s := by
        have := hb.2; simp at this
        have := s_eq z; simp [par]; omega
      have hsq : q ≤ z.s := by
        by_contra hh
        have hqp := hq.pos
        have h3 : w + 4 ≤ 3 * q := by omega
        obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q-1, by omega⟩
        simp only [Nat.add_sub_cancel] at hqw
        rcases Nat.lt_or_ge p 2 with h | h
        · omega
        · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p-2, by omega⟩
          have h5 : (p'+2+1)*(p'+2) = p'*p' + 5*p' + 6 := by ring
          rw [h5] at hqw
          clear * - hqw h3
          have := Nat.zero_le (p'*p')
          omega
      have L := L hsq
      have hsM : M + 1 ≤ z.s + q := by omega
      -- value inequality
      have s0 : (0:ℝ) < z.s := by exact_mod_cast hs2.2
      have M0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have hv : (z.s : ℝ) * M * cr ≤ M - z.s := by
        have : cr ≤ 1/(z.s:ℝ) - 1/M := by linarith
        have h5 : 1/(z.s:ℝ) - 1/M = (M - z.s) / (z.s * M) := by field_simp
        rw [h5, le_div_iff₀ (by positivity)] at this; linarith
      have hsm : (z.s:ℝ) * M < (M - z.s) * (w+1) := by
        have hpos := mul_pos s0 M0
        have : (z.s:ℝ) * M * 1 < z.s * M * ((w+1) * cr) := mul_lt_mul_of_pos_left h1 hpos
        have w0 : (0:ℝ) < w + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hv w0.le]
      have a1 : (M:ℝ) + 1 ≤ z.s + q := by exact_mod_cast hsM
      have a2 : (w:ℝ) + 2 ≤ M + q := by exact_mod_cast hM
      have a3 : (q:ℝ) * (q-1) ≤ w := by
        have : ((q * (q-1) : ℕ) : ℝ) ≤ w := by exact_mod_cast hqw
        rwa [Nat.cast_mul, Nat.cast_sub hq.pos, Nat.cast_one] at this
      have a4 : (3:ℝ) ≤ w := by exact_mod_cast hw
      have a5 : (q:ℝ) + q ≤ w + 1 := by exact_mod_cast hqw'
      have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq.pos
      have b1 : (z.s:ℝ) * M < (q - 1) * (w+1) := by nlinarith
      have b2 : ((w:ℝ) + 3 - 2*q) * (w + 2 - q) ≤ z.s * M := by
        apply mul_le_mul <;> linarith
      have b3 : ((q:ℝ) - 1) * (w+1) ≤ (w + 3 - 2*q) * (w + 2 - q) := by
        exact quad_ineq hq.pos hw a3
      linarith


/-! ### The suppression half -/

/-- What the choice of `c` gives: no Stage-3 attack at `n`, at least one at smaller tables. -/
structure GoodC (n k : ℕ) (c : ℝ) : Prop where
  top : ∀ T, T ≤ min k (n-1) → (∀ j : ℕ, j ≤ min k (n-1) →
      1 / ((n - 1 + 1 - j : ℕ) : ℝ) - (j : ℝ) * c ≤ 1 / ((n - 1 + 1 - T : ℕ) : ℝ) - (T : ℝ) * c) → T = 0
  low : ∀ m T, 1 ≤ m → m + 2 ≤ n → T ≤ min k m → (∀ j : ℕ, j ≤ min k m →
      1 / ((m + 1 - j : ℕ) : ℝ) - (j : ℝ) * c ≤ 1 / ((m + 1 - T : ℕ) : ℝ) - (T : ℝ) * c) →
      1 ≤ T ∧ (k = n - 2 → T = m)

/-- checker alive at a table below `n`: he attacks; for `k = n-2` he kills everybody -/
theorem alive_low {n : ℕ} (hc : GoodC n k c) (hcr : 0 < cr) : ∀ r m o, Red k c cr r true m o →
    1 ≤ m + r → m + r + 2 ≤ n → o.al = true → 1 ≤ o.j ∧ (k = n - 2 → o.s = 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m o h h1 h2 hal
  cases r with
  | zero =>
    simp only [Red, Term, if_true] at h
    obtain ⟨T, hT, hopt, rfl⟩ := h
    have := hc.low m T (by omega) (by omega) hT hopt
    refine ⟨this.1, fun hk => ?_⟩
    simp [Out.s, this.2 hk]
  | succ r =>
    rcases red_inv hcr h with ⟨z, b, hz, hb, rfl, -⟩ | ⟨e', m', r', z, hK, hz, hb, rfl, -⟩
    · rw [par_s hb]
      have hz' : z.al = true := by cases b <;> simpa [par] using hal
      have := ih r (by omega) _ _ hz (by omega) (by omega) hz'
      cases b <;> simpa [par] using this
    · rw [par_s hb]
      have hz' : z.al = true := by simpa [par] using hal
      have hzj : (par z true).j = z.j := by simp [par]
      rw [hzj]
      rcases hK with ⟨-, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩
      · have := (count hcr _ _ _ _ hz).2.2.1 rfl; rw [this] at hz'; cases hz'
      · exact ih _ (by omega) _ _ hz (by omega) (by omega) hz'
      · exact ih _ (by omega) _ _ hz (by omega) (by omega) hz'

/-- After Pass nobody attacks. -/
theorem pass_full {n : ℕ} (hn : 5 ≤ n) (hk : k ≤ 2 ∨ k = n - 2 ∨ (k = 3 ∧ n % 2 = 1))
    (hc : GoodC n k c) (hcr : 0 < cr) (h1 : 2 / ((n:ℝ) - 1) - 1 / n < cr) :
    ∀ r m o, Red k c cr r true m o → 1 + m + r = n → o.al = true ∧ o.j = 0 ∧ o.s = n := by
  intro r
  induction r with
  | zero =>
    intro m o h hN
    simp only [Red, Term, if_true] at h
    obtain ⟨T, hT, hopt, rfl⟩ := h
    obtain rfl : m = n - 1 := by omega
    have := hc.top T hT hopt
    subst this
    refine ⟨rfl, rfl, ?_⟩
    simp [Out.s]; omega
  | succ r ih =>
    intro m o h hN
    rcases red_inv hcr h with ⟨z, b, hz, hb, rfl, -⟩ | ⟨e', m', r', z, hK, hz, hb, rfl, hd⟩
    · rw [par_s hb]
      have := ih _ _ hz (by omega)
      cases b <;> simpa [par] using this
    · exfalso
      obtain ⟨⟨z1, b1, hz1, hb1, hv1⟩, -⟩ := hd
      obtain ⟨-, hj, hs⟩ := ih _ _ hz1 (by omega)
      have C1 := count hcr _ _ _ _ hz1
      have hb1t : b1 = true := by
        by_contra hbf
        have := hb1.2; simp [hbf] at this
        have h3 := s_eq z1
        have : en z1.al ≤ 1 := by cases z1.al <;> simp [en]
        omega
      rw [hb1t] at hv1; simp only [fate, if_true, hs] at hv1
      have C := count hcr _ _ _ _ hz
      have hx := hb.2; simp at hx
      have hse := s_eq z
      have hkid : en e' + m' + r' + 1 = n ∧ m' + r' + 2 ≤ n + 1 - en e' ∧ (e' = true → 1 ≤ m' + r') := by
        rcases hK with ⟨-, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩ <;>
          simp [en] <;> omega
      have h2s : n ≤ 2 * z.s + 1 := by
        cases hal : z.al
        · have := C.2.1 hal
          rw [hal] at hse; simp [en] at hse; omega
        · have he' : e' = true := by
            by_contra hh
            have := C.2.2.1 (by simpa using hh); rw [hal] at this; cases this
          subst he'
          have A := alive_low hc hcr _ _ _ hz (by omega) (by simp [en] at hkid; omega) hal
          rw [hal] at hse; simp [en] at hse
          have := C.2.2.2.1
          rcases hk with hk | hk | ⟨hk, hodd⟩
          · omega
          · have := A.2 hk; omega
          · omega
      have s0 : (0:ℝ) < z.s := by
        have : 0 < z.s := by omega
        exact_mod_cast this
      have h2s' : (n:ℝ) ≤ 2 * z.s + 1 := by exact_mod_cast h2s
      have n5 : (5:ℝ) ≤ n := by exact_mod_cast hn
      have : 1/(z.s:ℝ) ≤ 2/((n:ℝ)-1) := by
        rw [div_le_div_iff₀ s0 (by linarith)]; linarith
      linarith

/-- With 1 alive after a kill he can only have won against early players; at the start this is impossible. -/
theorem alive_bound {n q : ℕ} (hn : 5 ≤ n) (hc : GoodC n k c) (hq : IsQ cr q) (hcr : 0 < cr)
    (h1 : 1 < ((n:ℝ) - 1) * cr) (h2 : ((n:ℝ) - 2) * cr < 1) : ∀ r m o, Red k c cr r true m o →
    1 ≤ m + r → m + r + 2 ≤ n → o.al = true → o.x + o.j ≤ m ∨ 1 + m + r + o.x + 2 ≤ n := by
  obtain ⟨w, rfl⟩ : ∃ w, n = w + 2 := ⟨n-2, by omega⟩
  push_cast at h1 h2
  have h1 : 1 < ((w:ℝ) + 1) * cr := by linarith
  have h2 : (w:ℝ) * cr < 1 := by linarith
  have hqw : q + q ≤ w + 1 := by
    have hqp := hq.pos
    have hle := hq.le
    by_contra hh
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q-1, by omega⟩
    have h3 : (w:ℝ) ≤ 2*p := by exact_mod_cast (by omega : w ≤ 2*p)
    have h4 : (2:ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    push_cast at hle
    have h5 : ((w:ℝ)+1) ≤ (p+1) * p := by nlinarith
    nlinarith
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m o h hN hN2 hal
  cases r with
  | zero =>
    simp only [Red, Term, if_true] at h
    obtain ⟨T, hT, hopt, rfl⟩ := h
    left; simp only; omega
  | succ r =>
    rcases red_inv hcr h with ⟨z, b, hz, hb, rfl, hd⟩ | ⟨e', m', r', z, hK, hz, hb, rfl, -⟩
    · have hz' : z.al = true := by cases b <;> simpa [par] using hal
      have I := ih r (by omega) _ _ hz (by omega) (by omega) hz'
      cases b
      · simp only [par, Bool.false_eq_true, if_false]
        have hx := hb.2; simp at hx
        have hj1 := (alive_low hc hcr _ _ _ hz (by omega) (by omega) hz').1
        rcases I with I | I
        swap
        · right; omega
        by_cases hm : z.x + z.j ≤ m
        · exact Or.inl hm
        right
        obtain ⟨-, hk⟩ := hd
        obtain ⟨z', b', hz1, hb1, hv⟩ := hk _ _ _ (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        simp only [fate, Bool.false_eq_true, if_false] at hv
        have C := count hcr _ _ _ _ hz1
        have hse := s_eq z'
        rw [C.2.2.1 rfl] at hse; simp [en] at hse C
        have hb'f : b' = false := by
          by_contra hh
          have hh : b' = true := by simpa using hh
          subst hh
          have hx1 := hb1.2; simp at hx1
          simp only [if_true] at hv
          have s0 : (0:ℝ) < z'.s := by exact_mod_cast (by omega : 0 < z'.s)
          have : (z'.s:ℝ) ≤ w := by exact_mod_cast (by omega : z'.s ≤ w)
          have h7 : 1/(z'.s:ℝ) ≤ cr := by linarith
          rw [div_le_iff₀ s0] at h7
          nlinarith
        subst hb'f
        have hx1 := hb1.2; simp at hx1
        have hnf : z'.s < m + 1 + r := by omega
        by_cases hMq : q < m + 1 + r
        · have T := theta hq hcr _ _ _ hz1 hMq hnf
          have P : ¬ (w + 2 ≤ m + 1 + r + q) := fun hh => by
            have := psi (by omega) hq hcr h1 h2 _ _ _ hz1 hh; omega
          omega
        · have hr : r ≠ 0 := by
            rintro rfl
            simp only [Red, Term, Bool.false_eq_true, if_false] at hz1
            subst hz1; simp [Out.s] at hnf
          omega
      · have hx := hb.2; simp at hx
        simp only [par, if_true]
        omega
    · have hz' : z.al = true := by simpa [par] using hal
      have hx := hb.2; simp at hx
      simp only [par, if_true]
      rcases hK with ⟨-, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩
      · have := (count hcr _ _ _ _ hz).2.2.1 rfl; rw [this] at hz'; cases hz'
      · have := ih _ (by omega) _ _ hz (by omega) (by omega) hz'; omega
      · have := ih _ (by omega) _ _ hz (by omega) (by omega) hz'; omega

theorem exists_goodC {n k : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hk : k ≤ n - 2) :
    ∃ c : ℝ, 0 < c ∧ GoodC n k c := by
  obtain ⟨p, rfl⟩ : ∃ p, n = k + p + 2 := ⟨n - 2 - k, by omega⟩
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have hlt : 1 / (((k:ℝ)+p+2) * (p+2)) < 1 / (((k:ℝ)+p+1) * (p+1)) := by
    apply one_div_lt_one_div_of_lt <;> nlinarith [mul_nonneg p0 p0]
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hc0 : 0 < c := lt_trans (by positivity) hc1
  rw [div_lt_iff₀ (by positivity)] at hc1
  rw [lt_div_iff₀ (by positivity)] at hc2
  refine ⟨c, hc0, ?_, ?_⟩
  · intro T hT hopt
    by_contra hT0
    have h0 := hopt 0 (by omega)
    obtain ⟨u, hu⟩ : ∃ u, k = T + u := ⟨k - T, by omega⟩
    have T1 : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    have u0 : (0:ℝ) ≤ u := Nat.cast_nonneg u
    have hku : (k:ℝ) = T + u := by exact_mod_cast hu
    rw [show k + p + 2 - 1 + 1 - 0 = k + p + 2 by omega,
      show k + p + 2 - 1 + 1 - T = u + p + 2 by omega] at h0
    push_cast at h0
    have e : 1/((u:ℝ)+p+2) - 1/(k+p+2) = T / ((u+p+2) * (k+p+2)) := by
      rw [hku]; field_simp; ring
    have h3 : (T:ℝ) * c ≤ T / ((u+p+2) * (k+p+2)) := by linarith
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : c * ((u+p+2) * (k+p+2)) ≤ 1 := by nlinarith
    have h5 : ((k:ℝ)+p+2) * (p+2) ≤ (u+p+2) * (k+p+2) := by nlinarith
    nlinarith
  · intro m T hm hmn hT hopt
    have hbase : ∀ J, J ≤ min k m → T < J → c * (((m:ℝ) + 1 - T) * (m + 1 - J)) < 1 → False := by
      intro J hJ hTJ hcc
      have h0 := hopt J hJ
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h0
      push_cast at h0
      have hT' : (T:ℝ) + 1 ≤ J := by exact_mod_cast hTJ
      have hJ' : (J:ℝ) ≤ m := by exact_mod_cast (by omega : J ≤ m)
      have a1 : (0:ℝ) < m + 1 - J := by linarith
      have a2 : (0:ℝ) < m + 1 - T := by linarith
      have e : 1/((m:ℝ)+1-J) - 1/(m+1-T) = (J - T) / ((m+1-T) * (m+1-J)) := by field_simp; ring
      have h3 : (J - T : ℝ) / ((m+1-T) * (m+1-J)) ≤ (J - T) * c := by linarith
      rw [div_le_iff₀ (by positivity)] at h3
      nlinarith
    refine ⟨?_, ?_⟩
    · by_contra hT0
      obtain rfl : T = 0 := by omega
      refine hbase (min k m) le_rfl (by omega) ?_
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc0.le) hc2
      push_cast
      rcases le_total k m with h | h
      · obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m-k, by omega⟩
        have : (d:ℝ) ≤ p := by exact_mod_cast (by omega : d ≤ p)
        have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
        have hmin : min (k:ℝ) ((k:ℝ) + d) = k := min_eq_left (by linarith)
        push_cast; rw [hmin]; nlinarith
      · have h' : (m:ℝ) ≤ k := by exact_mod_cast h
        rw [min_eq_right h']; nlinarith
    · intro hkn
      by_contra hTm
      obtain rfl : p = 0 := by omega
      refine hbase m (by omega) (by omega) ?_
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc0.le) hc2
      have : (m:ℝ) ≤ k := by exact_mod_cast (by omega : m ≤ k)
      have T0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
      push_cast; nlinarith

/-- Suppression holds for `k ≤ 2`, for `k = n-2`, and for `k = 3` when `n` is odd (`n ≥ 5`). -/
theorem suppression_holds {n k : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2)
    (hk : k ≤ 2 ∨ k = n - 2 ∨ (k = 3 ∧ n % 2 = 1)) :
    UniversalSuppression n k (by omega) := by
  rw [suppression_iff_red]
  obtain ⟨c, hc0, hc⟩ := exists_goodC hn hk1 hkn
  have n5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hlt : 2/((n:ℝ)-1) - 1/n < 1/((n:ℝ)-2) := by
    have : 1/((n:ℝ)-2) - (2/((n:ℝ)-1) - 1/n) = 2 / (n * (n-1) * (n-2)) := by
      have a1 : (n:ℝ) - 1 ≠ 0 := by linarith
      have a2 : (n:ℝ) - 2 ≠ 0 := by linarith
      field_simp; ring
    have : 0 < 2 / ((n:ℝ) * (n-1) * (n-2)) := by
      have a1 : 0 < (n:ℝ) - 1 := by linarith
      have a2 : 0 < (n:ℝ) - 2 := by linarith
      positivity
    linarith
  obtain ⟨cr, h1, h2⟩ := exists_between hlt
  have a1 : 0 < (n:ℝ) - 1 := by linarith
  have a2 : 0 < (n:ℝ) - 2 := by linarith
  have h3 : 1/((n:ℝ)-1) < cr := by
    have : 1/((n:ℝ)-1) < 2/((n:ℝ)-1) - 1/n := by
      have : 2/((n:ℝ)-1) - 1/n - 1/((n:ℝ)-1) = 1 / (n * (n-1)) := by
        have : (n:ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      have : 0 < 1 / ((n:ℝ) * (n-1)) := by positivity
      linarith
    linarith
  have hcr : 0 < cr := lt_trans (by positivity) h3
  have h2' : ((n:ℝ) - 2) * cr < 1 := by rw [lt_div_iff₀ a2] at h2; linarith
  have h3' : 1 < ((n:ℝ) - 1) * cr := by rw [div_lt_iff₀ a1] at h3; linarith
  obtain ⟨q, hq⟩ := exists_q hcr (by nlinarith)
  refine ⟨c, cr, hc0, hcr, fun u v hu hv => ?_⟩
  obtain ⟨hal, hj, hs⟩ := pass_full hn hk hc hcr h1 _ _ _ hu (by omega)
  have hvd : v.al = false := by
    by_contra hh
    have hh : v.al = true := by simpa using hh
    have A := alive_low hc hcr _ _ _ hv (by omega) (by omega) hh
    have := alive_bound hn hc hq hcr h3' h2' _ _ _ hv (by omega) (by omega) hh
    omega
  simp only [pay, hal, hvd, hj, hs, if_true, Bool.false_eq_true, if_false]
  have : 0 < 1/(n:ℝ) := by positivity
  simpa using this

end ThirdPartyRetaliationSuppression

namespace ThirdPartyRetaliationSuppression
variable {k : ℕ} {c cr : ℝ}

/-! ### Building equilibria -/

/-- some equilibrium of the state is worth at most `v` to a given one of the `m` -/
def Low (k : ℕ) (c cr : ℝ) (r : ℕ) (e : Bool) (m : ℕ) (v : ℝ) : Prop :=
  ∃ z b, Red k c cr r e m z ∧ ok m z b ∧ fate z b ≤ v

theorem low_dead {r e m z v} (h : Red k c cr r e m z) (hx : z.x + 1 ≤ m) (hv : 0 ≤ v) :
    Low k c cr r e m v := ⟨z, false, h, ⟨by omega, by simpa using hx⟩, by simpa [fate] using hv⟩

theorem low_alive {r e m z v} (S : ℕ) (h : Red k c cr r e m z) (hx : 1 ≤ z.x) (hx' : z.x ≤ m)
    (hS : z.s = S) (hv : 1 / (S:ℝ) ≤ v) : Low k c cr r e m v :=
  ⟨z, true, h, ⟨hx', by simpa using hx⟩, by simpa [fate, hS] using hv⟩

theorem Low.mono {r e m v w} (h : Low k c cr r e m v) (hv : v ≤ w) : Low k c cr r e m w := by
  obtain ⟨z, b, h1, h2, h3⟩ := h; exact ⟨z, b, h1, h2, h3.trans hv⟩

theorem dev_mk {r m v} (hp : Low k c cr r true (m+1) v) (h1 : Low k c cr r false (m+1) (v+cr))
    (hD : 1 ≤ m → Low k c cr r true m (v+cr))
    (hR : ∀ r', r = r'+1 → Low k c cr r' true (m+1) (v+cr)) : Dev k c cr r true m v := by
  refine ⟨hp, ?_⟩
  rintro e' m' r' (⟨-, rfl, rfl, rfl⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩)
  · obtain ⟨z, b, h1, h2, h3⟩ := h1; exact ⟨z, b, h1, h2, by linarith⟩
  · obtain ⟨z, b, h1, h2, h3⟩ := hD hm; exact ⟨z, b, h1, h2, by linarith⟩
  · obtain ⟨z, b, h1, h2, h3⟩ := hR (r-1) (by omega); exact ⟨z, b, h1, h2, by linarith⟩

theorem dev_mk0 {r m v} (hp : Low k c cr r false (m+1) v)
    (hD : 1 ≤ m → Low k c cr r false m (v+cr))
    (hR : ∀ r', r = r'+1 → Low k c cr r' false (m+1) (v+cr)) : Dev k c cr r false m v := by
  refine ⟨hp, ?_⟩
  rintro e' m' r' (⟨h, -⟩ | ⟨hm, rfl, rfl, rfl⟩ | ⟨hr, rfl, rfl, rfl⟩)
  · cases h
  · obtain ⟨z, b, h1, h2, h3⟩ := hD hm; exact ⟨z, b, h1, h2, by linarith⟩
  · obtain ⟨z, b, h1, h2, h3⟩ := hR (r-1) (by omega); exact ⟨z, b, h1, h2, by linarith⟩

theorem pass_alive {r e m a j x y} (S : ℕ) (hS : en a + (x+1) + y = S)
    (h : Red k c cr r e (m+1) ⟨a, j, x+1, y⟩) (hx : x ≤ m) (hd : Dev k c cr r e m (1/(S:ℝ))) :
    Red k c cr (r+1) e m ⟨a, j, x, y+1⟩ := by
  have hs : (⟨a, j, x+1, y⟩ : Out).s = S := by rw [s_eq]; exact hS
  have := red_pass (b := true) h ⟨by simpa using hx, by simp⟩ (by simpa [fate, hs] using hd)
  simpa [par] using this

theorem pass_dead {r e m z} (h : Red k c cr r e (m+1) z) (hx : z.x ≤ m)
    (hd : Dev k c cr r e m 0) : Red k c cr (r+1) e m z := by
  have := red_pass (b := false) h ⟨by omega, by simpa using hx⟩ (by simpa [fate] using hd)
  simpa [par] using this

theorem atk {r e m e' m' r' a j x y} (hK : Kid r e m e' m' r') (S : ℕ)
    (hS : en a + (x+1) + y = S) (h : Red k c cr r' e' m' ⟨a, j, x+1, y⟩) (hx : x + 1 ≤ m')
    (hd : Dev k c cr r e m (1/(S:ℝ) - cr)) : Red k c cr (r+1) e m ⟨a, j, x, y+1⟩ := by
  have hs : (⟨a, j, x+1, y⟩ : Out).s = S := by rw [s_eq]; exact hS
  have := red_atk (b := true) hK h ⟨by simpa using hx, by simp⟩ (by simpa [fate, hs] using hd)
  simpa [par] using this

/-! ### Arithmetic of values -/

theorem inv_mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : 1/(b:ℝ) ≤ 1/(a:ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast h)
theorem inv_nn (a : ℕ) : 0 ≤ 1/(a:ℝ) := by positivity

theorem gain {a d : ℕ} (ha : 0 < a) (h : cr * ((a*(a+d) : ℕ):ℝ) ≤ d) :
    1/((a+d : ℕ):ℝ) ≤ 1/(a:ℝ) - cr := by
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  push_cast at h ⊢
  have e : 1/(a:ℝ) - 1/(a+d) = d/(a*(a+d)) := by field_simp; ring
  have : cr ≤ d/((a:ℝ)*(a+d)) := by rw [le_div_iff₀ (by positivity)]; exact h
  linarith

theorem loss {a d : ℕ} (ha : 0 < a) (h : (d:ℝ) ≤ cr * ((a*(a+d) : ℕ):ℝ)) :
    1/(a:ℝ) ≤ 1/((a+d : ℕ):ℝ) + cr := by
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  push_cast at h ⊢
  have e : 1/(a:ℝ) - 1/(a+d) = d/(a*(a+d)) := by field_simp; ring
  have : d/((a:ℝ)*(a+d)) ≤ cr := by rw [div_le_iff₀ (by positivity)]; exact h
  linarith

/-- `c_r t ≤ 1` / `1 ≤ c_r t` -/
def cL (cr : ℝ) (t : ℕ) : Prop := cr * (t:ℝ) ≤ 1
def cG (cr : ℝ) (t : ℕ) : Prop := 1 ≤ cr * (t:ℝ)
theorem cLG (cr : ℝ) (t : ℕ) : cL cr t ∨ cG cr t := le_total _ _
theorem cL.mono (h0 : 0 < cr) {t u : ℕ} (h : cL cr t) (hu : u ≤ t) : cL cr u :=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) h0.le).trans h
theorem cG.mono (h0 : 0 < cr) {t u : ℕ} (h : cG cr t) (hu : t ≤ u) : cG cr u :=
  le_trans h (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) h0.le)
theorem cL.val {a : ℕ} (ha : 0 < a) (h : cL cr a) : 0 ≤ 1/(a:ℝ) - cr := by
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have : cr ≤ 1/(a:ℝ) := by rw [le_div_iff₀ a0]; exact h
  linarith
theorem cG.val {a : ℕ} (ha : 0 < a) (h : cG cr a) : 1/(a:ℝ) ≤ cr := by
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  rw [div_le_iff₀ a0]; exact h
theorem cL.gain1 {a : ℕ} (ha : 0 < a) (h : cL cr (a*(a+1))) : 1/((a+1:ℕ):ℝ) ≤ 1/(a:ℝ) - cr :=
  gain (d := 1) ha (by rw [Nat.cast_one]; exact h)
theorem cG.loss1 {a : ℕ} (ha : 0 < a) (h : cG cr (a*(a+1))) : 1/(a:ℝ) ≤ 1/((a+1:ℕ):ℝ) + cr :=
  loss (d := 1) ha (by rw [Nat.cast_one]; exact h)

/-! ### Stage 3 -/

def Att (k : ℕ) (c : ℝ) (M : ℕ) : Prop := c * (((M+1)*(M+1 - min k M) : ℕ):ℝ) ≤ 1

theorem Att.mono (hc : 0 < c) {M M' : ℕ} (h : Att k c M) (h' : M' ≤ M) : Att k c M' := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h
  exact_mod_cast Nat.mul_le_mul (by omega) (by omega)

theorem opt_stay' {a J j : ℕ} {c : ℝ} (hJ : J < a) (hj : j ≤ J) (hc : 1 ≤ c * (a * (a - J) : ℕ)) :
    1 / ((a - j : ℕ) : ℝ) - j * c ≤ 1 / (a : ℝ) := by
  have h1 : (0:ℝ) < a - J := by have : (J:ℝ) < a := by exact_mod_cast hJ
                                linarith
  have h2 : (j:ℝ) ≤ J := by exact_mod_cast hj
  have h0 : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hc' : 1 ≤ c * (a * (a - J)) := by
    rw [Nat.cast_mul, Nat.cast_sub hJ.le] at hc; exact hc
  have hcp : 0 < c := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (mul_pos h0 h1).le
    linarith
  rw [Nat.cast_sub (by omega)]
  have h3 : (0:ℝ) < a - j := by linarith
  have : 1 / ((a:ℝ) - j) - 1 / a = j * (1 / (a * (a - j))) := by field_simp; ring
  have h4 : 1 / ((a:ℝ) * (a - j)) ≤ c := by
    rw [div_le_iff₀ (by positivity)]
    refine hc'.trans (mul_le_mul_of_nonneg_left ?_ hcp.le)
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  nlinarith [mul_le_mul_of_nonneg_left h4 hj0]

theorem opt_kill' {a J j : ℕ} {c : ℝ} (hc0 : 0 < c) (hJ : J < a) (hj : j ≤ J)
    (hc : c * (a * (a - J) : ℕ) ≤ 1) :
    1 / ((a - j : ℕ) : ℝ) - j * c ≤ 1 / ((a - J : ℕ) : ℝ) - J * c := by
  have h1 : (0:ℝ) < a - J := by have : (J:ℝ) < a := by exact_mod_cast hJ
                                linarith
  have h2 : (j:ℝ) ≤ J := by exact_mod_cast hj
  have h0 : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hc' : c * (a * (a - J)) ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_sub hJ.le] at hc; exact hc
  rw [Nat.cast_sub (by omega), Nat.cast_sub hJ.le]
  have h3 : (0:ℝ) < a - j := by linarith
  have h5 : 1 / ((a:ℝ) - J) - 1 / (a - j) = (J - j) * (1 / ((a - J) * (a - j))) := by
    field_simp; ring
  have h4 : c ≤ 1 / (((a:ℝ) - J) * (a - j)) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc0.le) hc'
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h2)]

theorem t_att (hc : 0 < c) {M : ℕ} (h : Att k c M) :
    Red k c cr 0 true M ⟨true, min k M, M - min k M, 0⟩ := by
  simp only [Red, Term, if_true]
  exact ⟨min k M, le_rfl, fun j hj => opt_kill' hc (by omega) hj h, rfl⟩

theorem t_stay {M : ℕ} (h : ¬ Att k c M) : Red k c cr 0 true M ⟨true, 0, M, 0⟩ := by
  simp only [Red, Term, if_true]
  refine ⟨0, Nat.zero_le _, fun j hj => ?_, by simp⟩
  simpa using opt_stay' (a := M+1) (by omega) hj (not_le.1 h).le

theorem t_zero (M : ℕ) : Red k c cr 0 false M ⟨false, 0, M, 0⟩ := by simp [Red, Term]

theorem t_dead (hc : 0 < c) (hk : 1 ≤ k) {M : ℕ} (hM : 1 ≤ M) (h : Att k c M) {v} (hv : 0 ≤ v) :
    Low k c cr 0 true M v := low_dead (t_att hc h) (by simp only; omega) hv

theorem t_low (hc : 0 < c) (hk : 1 ≤ k) {M : ℕ} (hM : 1 ≤ M) {v} (hv : 1/((M+1:ℕ):ℝ) ≤ v) :
    Low k c cr 0 true M v := by
  by_cases h : Att k c M
  · exact t_dead hc hk hM h ((inv_nn _).trans hv)
  · exact low_alive (M+1) (t_stay h) hM le_rfl (by simp [Out.s]; omega) hv

/-! ### Player 1 dead -/

theorem e0 (hcr : 0 < cr) : ∀ r m, 1 ≤ m →
    (cG cr ((m+r)*(m+r-1)) → Red k c cr r false m ⟨false, 0, m, r⟩) ∧
    (1 ≤ r → cL cr ((m+r)*(m+r-1)) → Red k c cr r false m ⟨false, 0, m-1, r⟩) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m hm
  have low : ∀ r' m' w, r' < r → 1 ≤ m' → 1/((m'+r':ℕ):ℝ) ≤ w → Low k c cr r' false m' w := by
    intro r' m' w hr' hm' hw
    rcases Nat.eq_zero_or_pos r' with rfl | hr0
    · exact low_alive m' (t_zero m') hm' le_rfl (by simp [Out.s]) (by simpa using hw)
    rcases cLG cr ((m'+r')*(m'+r'-1)) with h | h
    · exact low_dead ((ih r' hr' m' hm').2 hr0 h) (by simp only; omega) ((inv_nn _).trans hw)
    · exact low_alive (m'+r') ((ih r' hr' m' hm').1 h) hm' le_rfl (by simp [Out.s]) hw
  cases r with
  | zero => exact ⟨fun _ => t_zero m, fun h => by omega⟩
  | succ r =>
    obtain ⟨M, hM⟩ : ∃ M, M + 1 = m + (r+1) := ⟨m+r, by omega⟩
    rw [← hM, Nat.add_sub_cancel]
    constructor
    · intro h
      have hl := cG.loss1 (a := M) (by omega) (by rwa [mul_comm])
      refine pass_alive (M+1) (by simp [en]; omega)
        ((ih r (by omega) (m+1) (by omega)).1 (by
          rw [show m+1+r = M+1 by omega, Nat.add_sub_cancel]; exact h)) le_rfl ?_
      refine dev_mk0 (low _ _ _ (by omega) (by omega) ?_) (fun hm => low _ _ _ (by omega) hm ?_)
        (fun r' hr' => low _ _ _ (by omega) (by omega) ?_)
      · rw [show m+1+r = M+1 by omega]
      · rw [show m+r = M by omega]; exact hl
      · rw [show m+1+r' = M by omega]; exact hl
    · intro _ h
      have hg := cL.gain1 (a := M) (by omega) (by rwa [mul_comm])
      obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m-1, by omega⟩
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · -- last mover attacks
        have hx : M = x + 1 := by omega
        subst hx
        refine atk (Or.inr (Or.inl ⟨hm, rfl, rfl, rfl⟩)) (x+1) (by simp [en]) (t_zero (x+1)) le_rfl ?_
        refine dev_mk0 (low _ _ _ (by omega) (by omega) ?_) (fun hm => low _ _ _ (by omega) hm ?_)
          (fun r' hr' => by omega)
        · simpa using hg
        · simp
      · refine pass_alive M (by simp [en]; omega)
          ((ih r (by omega) (x+1+1) (by omega)).2 hr0 (by
            rw [show x+1+1+r = M+1 by omega, Nat.add_sub_cancel]; exact h)) (by omega) ?_
        refine dev_mk0 ?_ (fun hm => low _ _ _ (by omega) hm ?_)
          (fun r' hr' => low _ _ _ (by omega) (by omega) ?_)
        · refine (low r (x+1+1) (1/((M+1:ℕ):ℝ)) (by omega) (by omega) ?_).mono (inv_mono (by omega) (by omega))
          rw [show x+1+1+r = M+1 by omega]
        · rw [show x+1+r = M by omega]; linarith
        · rw [show x+1+1+r' = M by omega]; linarith

theorem e0_low (hcr : 0 < cr) {r m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 1/((m+r:ℕ):ℝ) ≤ w) :
    Low k c cr r false m w := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · exact low_alive m (t_zero m) hm le_rfl (by simp [Out.s]) (by simpa using hw)
  rcases cLG cr ((m+r)*(m+r-1)) with h | h
  · exact low_dead ((e0 hcr r m hm).2 hr0 h) (by simp only; omega) ((inv_nn _).trans hw)
  · exact low_alive (m+r) ((e0 hcr r m hm).1 h) hm le_rfl (by simp [Out.s]) hw

/-- deviations of a mover at a table with `M+1` others (`r` movers after him) -/
theorem dev1 (hcr : 0 < cr) {r m v} (M : ℕ) (hM : m + 1 + r = M) (hp : Low k c cr r true (m+1) v)
    (h1 : 1/(M:ℝ) ≤ v + cr) (hD : 1 ≤ m → Low k c cr r true m (v+cr))
    (hR : ∀ r', r = r'+1 → Low k c cr r' true (m+1) (v+cr)) : Dev k c cr r true m v :=
  dev_mk hp (e0_low hcr (by omega) (by rw [hM]; exact h1)) hD hR

/-! ### Player 1 alive -/
section alive
variable (hc : 0 < c) (hcr : 0 < cr) (hk : 1 ≤ k)
include hc hcr hk

/-- the last mover kills player 1 -/
theorem la {m : ℕ} (h : (Att k c (m+1) ∧ cL cr (m+1)) ∨ cL cr ((m+1)*(m+2))) :
    Red k c cr 1 true m ⟨false, 0, m, 1⟩ := by
  have hL : cL cr (m+1) := h.elim (·.2) (fun h => h.mono hcr (by nlinarith))
  have hv := hL.val (by omega)
  refine atk (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (m+1) (by simp [en]) (t_zero (m+1)) le_rfl ?_
  refine dev1 hcr (m+1) rfl ?_ (by linarith) (fun hm => t_low hc hk hm (by linarith)) (fun r' h => by omega)
  by_cases hA : Att k c (m+1)
  · exact t_dead hc hk (by omega) hA hv
  · exact t_low hc hk (by omega) (cL.gain1 (by omega) (h.elim (fun h => absurd h.1 hA) id))

theorem pa {m : ℕ} (hA : ¬ Att k c (m+1)) (h : cG cr ((m+1)*(m+2))) :
    Red k c cr 1 true m ⟨true, 0, m, 1⟩ := by
  have hl := h.loss1 (by omega)
  refine pass_alive (m+2) (by simp [en]; omega) (t_stay hA) le_rfl ?_
  exact dev1 hcr (m+1) rfl (t_low hc hk (by omega) le_rfl) hl (fun hm => t_low hc hk hm hl)
    (fun r' h => by omega)

theorem last_low {m : ℕ} (hm : 1 ≤ m) (h : cL cr (m+1)) {w : ℝ} (hw : 1/((m+1:ℕ):ℝ) ≤ w) :
    Low k c cr 1 true m w := by
  by_cases hA : Att k c (m+1)
  · exact low_alive (m+1) (la hc hcr hk (Or.inl ⟨hA, h⟩)) hm le_rfl (by simp [Out.s]) hw
  · rcases cLG cr ((m+1)*(m+2)) with h' | h'
    · exact low_alive (m+1) (la hc hcr hk (Or.inr h')) hm le_rfl (by simp [Out.s]) hw
    · exact low_alive (m+2) (pa hc hcr hk hA h') hm le_rfl (by simp [Out.s]; omega)
        ((inv_mono (by omega) (by omega)).trans hw)

/-- H, first kind -/
theorem h1 : ∀ r m p, 2 ≤ r → 1 ≤ m → m + r = p + 1 → cL cr (p*(p+1)) →
    Red k c cr r true m ⟨false, 0, m-1, r⟩ := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m p hr hm hp h
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m-1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ t, r = t + 1 := ⟨r-1, by omega⟩
  have hg := h.gain1 (by omega)
  have hLp : cL cr p := h.mono hcr (by nlinarith)
  have hLp1 : cL cr (p+1) := h.mono hcr (by nlinarith)
  have hp1 : 1/((p+1:ℕ):ℝ) ≤ 1/(p:ℝ) := inv_mono (by omega) (by omega)
  rcases Nat.lt_or_ge r 2 with h2 | h2
  · obtain rfl : r = 1 := by omega
    obtain rfl : p = x + 2 := by omega
    have := (e0 (k := k) (c := c) hcr 1 (x+2) (by omega)).2 le_rfl (by
      rw [show x+2+1 = x+3 by omega, Nat.add_sub_cancel (n := x+2) (m := 1), mul_comm]; exact h)
    refine atk (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (x+2) (by simp [en]) this (by omega) ?_
    refine dev1 hcr (x+3) (by omega) ?_ (by linarith) (fun hm => ?_) (fun r' h => ?_)
    · exact last_low hc hcr hk (by omega) hLp1 hg
    · exact last_low hc hcr hk hm hLp (by linarith)
    · obtain rfl : r' = 0 := by omega
      exact t_low hc hk (by omega) (by linarith)
  · refine pass_alive p (by simp [en]; omega)
      (ih r (by omega) (x+2) p h2 (by omega) (by omega) h) (by omega) ?_
    have kid : ∀ r' m', 1 ≤ r' → r' < r+1 → 1 ≤ m' → m' + r' = p → Low k c cr r' true m' (1/(p:ℝ) + cr) := by
      intro r' m' h1 h1' hm' hp'
      rcases Nat.lt_or_ge r' 2 with h3 | h3
      · obtain rfl : r' = 1 := by omega
        subst hp'
        exact last_low hc hcr hk hm' hLp (by linarith)
      · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p-1, by omega⟩
        exact low_dead (ih r' h1' m' p' h3 hm' hp' (h.mono hcr (by nlinarith))) (by simp only; omega)
          (by have := inv_nn (p'+1); linarith)
    refine dev1 hcr (p+1) (by omega) ?_ (by linarith) (fun hm => kid _ _ (by omega) (by omega) hm (by omega))
      (fun r' h => kid _ _ (by omega) (by omega) (by omega) (by omega))
    exact low_dead (ih r (by omega) (x+2) p h2 (by omega) (by omega) h) (by simp only; omega) (inv_nn _)

/-- `Dd` and `L`: tables where the checker attacks, `c_r M ≤ 1` -/
theorem dl : ∀ r m M, 1 ≤ r → m + r = M → Att k c M → cL cr M →
    (1 ≤ m → Low k c cr r true m (1/(M:ℝ))) ∧
    ((r = 1 ∨ cG cr (M*(M-1))) → Red k c cr r true m ⟨false, 0, m, r⟩) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m M hr hM hA hL
  have L : (r = 1 ∨ cG cr (M*(M-1))) → Red k c cr r true m ⟨false, 0, m, r⟩ := by
    intro h
    by_cases h1 : r = 1
    · subst h1; subst hM; exact la hc hcr hk (Or.inl ⟨hA, hL⟩)
    have hG := h.resolve_left h1
    clear h
    obtain ⟨r, rfl⟩ : ∃ t, r = t + 1 := ⟨r-1, by omega⟩
    obtain ⟨p, rfl⟩ : ∃ p, M = p + 1 := ⟨M-1, by omega⟩
    rw [Nat.add_sub_cancel, mul_comm] at hG
    have hl := cG.loss1 (cr := cr) (a := p) (by omega) hG
    have hred := (ih r (by omega) (m+1) (p+1) (by omega) (by omega) hA hL).2 (Or.inr (by
        rw [Nat.add_sub_cancel, mul_comm]; exact hG))
    refine pass_alive (p+1) (by simp [en]; omega) hred le_rfl ?_
    refine dev1 hcr (p+1) (by omega) ?_ (by linarith) (fun hm => ?_) (fun r' h' => ?_)
    · exact (ih r (by omega) (m+1) (p+1) (by omega) (by omega) hA hL).1 (by omega)
    · exact ((ih r (by omega) m p (by omega) (by omega) (hA.mono hc (by omega))
        (hL.mono hcr (by omega))).1 hm).mono hl
    · rcases Nat.eq_zero_or_pos r' with rfl | h0
      · exact t_low hc hk (by omega) (by
          rw [show m+1+1 = p+1 by omega]; linarith)
      · exact ((ih r' (by omega) (m+1) p h0 (by omega) (hA.mono hc (by omega))
          (hL.mono hcr (by omega))).1 (by omega)).mono hl
  refine ⟨fun hm => ?_, L⟩
  by_cases h1 : r = 1
  · exact low_alive M (L (Or.inl h1)) hm le_rfl (by simp [Out.s]; omega) le_rfl
  obtain ⟨p, rfl⟩ : ∃ p, M = p + 1 := ⟨M-1, by omega⟩
  rcases cLG cr (p*(p+1)) with h | h
  · exact low_dead (ThirdPartyRetaliationSuppression.h1 hc hcr hk r m p (by omega) hm hM h) (by simp only; omega) (inv_nn _)
  · exact low_alive (p+1) (L (Or.inr (by rw [Nat.add_sub_cancel, mul_comm]; exact h))) hm le_rfl
      (by simp [Out.s]; omega) le_rfl

end alive
end ThirdPartyRetaliationSuppression

namespace ThirdPartyRetaliationSuppression
variable {k : ℕ} {c cr : ℝ}
section alive
variable (hc : 0 < c) (hcr : 0 < cr) (hk : 1 ≤ k)
include hc hcr hk

theorem dd {r m M : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hM : m + r = M) (hA : Att k c M) (hL : cL cr M)
    {w : ℝ} (hw : 1/(M:ℝ) ≤ w) : Low k c cr r true m w :=
  ((dl hc hcr hk r m M hr hM hA hL).1 hm).mono hw

theorem ll {r m M : ℕ} (hr : 1 ≤ r) (hM : m + r = M) (hA : Att k c M) (hL : cL cr M)
    (h : r = 1 ∨ cG cr (M*(M-1))) : Red k c cr r true m ⟨false, 0, m, r⟩ :=
  (dl hc hcr hk r m M hr hM hA hL).2 h

/-- `dd` also with no mover left -/
theorem dd0 {r m M : ℕ} (hm : 1 ≤ m) (hM : m + r = M) (hA : Att k c M) (hL : cL cr M)
    {w : ℝ} (hw : 1/(M:ℝ) ≤ w) : Low k c cr r true m w := by
  rcases Nat.eq_zero_or_pos r with rfl | h
  · exact t_dead hc hk hm (by rwa [show m = M by omega]) ((inv_nn _).trans hw)
  · exact dd hc hcr hk hm h hM hA hL hw

/-- H, second kind -/
theorem h2 : ∀ r m p, 2 ≤ r → 1 ≤ m → m + r = p + 1 → Att k c p → ¬ Att k c (p+1) →
    cr * ((p*(p+2) : ℕ):ℝ) ≤ 2 → Red k c cr r true m ⟨false, 0, m-1, r⟩ := by
  intro r
  induction r with
  | zero => intro m p h; omega
  | succ r ih =>
  intro m p hr hm hp hA hnA h
  by_cases hG : cL cr (p*(p+1))
  · exact ThirdPartyRetaliationSuppression.h1 hc hcr hk _ m p hr hm hp hG
  have hG' : cG cr (p*(p+1)) := (cLG _ _).resolve_left hG
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m-1, by omega⟩
  have hg := gain (a := p) (d := 2) (by omega) (by exact_mod_cast h)
  have hLp : cL cr p := by
    unfold cL
    have h3 : (2:ℝ) * p ≤ ((p*(p+2) : ℕ):ℝ) := by exact_mod_cast (by nlinarith : 2*p ≤ p*(p+2))
    nlinarith [mul_le_mul_of_nonneg_left h3 hcr.le]
  have hp1 : 1/((p+1:ℕ):ℝ) ≤ 1/(p:ℝ) := inv_mono (by omega) (by omega)
  rcases Nat.lt_or_ge r 2 with h2 | h2
  · obtain rfl : r = 1 := by omega
    obtain rfl : p = x + 2 := by omega
    refine atk (Or.inr (Or.inl ⟨hm, rfl, rfl, rfl⟩)) (x+2) (by simp [en])
      (ll hc hcr hk le_rfl rfl hA hLp (Or.inl rfl)) le_rfl ?_
    refine dev1 hcr (x+3) (by omega) ?_ (by linarith) (fun hm => ?_) (fun r' h => ?_)
    · exact low_alive (x+4) (pa hc hcr hk hnA (hG'.mono hcr (by nlinarith))) (by simp) (by simp)
        (by simp [Out.s]; omega) hg
    · exact dd hc hcr hk hm le_rfl rfl hA hLp (by linarith)
    · obtain rfl : r' = 0 := by omega
      exact t_low hc hk (by omega) (by linarith)
  · have I := ih (x+2) p h2 (by omega) (by omega) hA hnA h
    refine pass_alive p (by simp [en]; omega) I (by omega) ?_
    refine dev1 hcr (p+1) (by omega) ?_ (by linarith)
      (fun hm => dd hc hcr hk hm (by omega) (by omega) hA hLp (by linarith))
      (fun r' h => dd0 hc hcr hk (by omega) (by omega) hA hLp (by linarith))
    exact low_dead I (by simp only; omega) (inv_nn _)

/-- all pass, the checker kills `k` of the `m` -/
theorem vv : ∀ r m, k ≤ m → Att k c (m+r) → Red k c cr r true m ⟨true, k, m-k, r⟩ := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m hm hA
  cases r with
  | zero => have := t_att (cr := cr) hc hA; simpa [min_eq_left hm] using this
  | succ r =>
    obtain ⟨x, hx⟩ : ∃ x, m = k + x := ⟨m-k, by omega⟩
    have I := ih r (by omega) (m+1) (by omega) (by rwa [show m+1+r = m+(r+1) by omega])
    rw [show m+1-k = x+1 by omega] at I
    rw [show m-k = x by omega]
    refine pass_alive (1+(x+1)+r) (by simp [en]) I (by omega) ?_
    refine dev1 hcr (m+1+r) rfl (low_dead I (by simp only; omega) (inv_nn _)) ?_ (fun hm' => ?_)
      (fun r' h => ?_)
    · have := inv_mono (a := 1+(x+1)+r) (b := m+1+r) (by omega) (by omega); linarith
    · exact low_dead (ih r (by omega) m hm (hA.mono hc (by omega))) (by simp only; omega)
        (by have := inv_nn (1+(x+1)+r); linarith)
    · exact low_dead (ih r' (by omega) (m+1) (by omega) (hA.mono hc (by omega))) (by simp only; omega)
        (by have := inv_nn (1+(x+1)+r); linarith)

/-- H at a table the checker attacks, reached from `m < k` -/
theorem h3 : ∀ r m p, 1 ≤ m → m < k → m + r = p + 1 → k ≤ p → Att k c (p+1) → cL cr p →
    (cG cr (p*(p-1)) ∨ p = k) → Red k c cr r true m ⟨false, 0, m-1, r⟩ := by
  intro r
  induction r with
  | zero => intro m p; omega
  | succ r ih =>
  intro m p hm hmk hp hkp hA hL hC
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m-1, by omega⟩
  have hv := hL.val (by omega)
  have hA' : Att k c p := hA.mono hc (by omega)
  have hp1 : 1/((p+1:ℕ):ℝ) ≤ 1/(p:ℝ) := inv_mono (by omega) (by omega)
  by_cases h : x + 2 = k
  · refine atk (Or.inr (Or.inl ⟨hm, rfl, rfl, rfl⟩)) p (by simp [en]; omega)
      (ll hc hcr hk (by omega) (by omega : x+1+r = p) hA' hL (hC.symm.imp (fun h => by omega) id)) le_rfl ?_
    refine dev1 hcr (p+1) (by omega) ?_ (by linarith)
      (fun hm => dd hc hcr hk hm (by omega) (by omega) hA' hL (by linarith))
      (fun r' h => dd0 hc hcr hk (by omega) (by omega) hA' hL (by linarith))
    exact low_dead (vv hc hcr hk r (x+1+1) (by omega) (by rwa [show x+1+1+r = p+1 by omega]))
      (by simp only; omega) hv
  · have I := ih (x+2) p (by omega) (by omega) (by omega) hkp hA hL hC
    refine pass_alive p (by simp [en]; omega) I (by omega) ?_
    refine dev1 hcr (p+1) (by omega) ?_ (by linarith)
      (fun hm => dd hc hcr hk hm (by omega) (by omega) hA' hL (by linarith))
      (fun r' h => dd0 hc hcr hk (by omega) (by omega) hA' hL (by linarith))
    exact low_dead I (by simp only; omega) (inv_nn _)

/-- K: at a table the checker attacks, a given player with no move left can die -/
theorem kk (hk3 : 3 ≤ k) : ∀ r m M, 1 ≤ r → 1 ≤ m → m + r = M → Att k c M →
    (k + 1 ≤ M ∨ cG cr M) → ∃ o, Red k c cr r true m o ∧ o.x + 1 ≤ m := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m M hr hm hM hA hC
  obtain ⟨p, rfl⟩ : ∃ p, M = p + 1 := ⟨M-1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ t, r = t + 1 := ⟨r-1, by omega⟩
  have hA' : Att k c p := hA.mono hc (by omega)
  by_cases hkm : k ≤ m
  · exact ⟨_, vv hc hcr hk (r+1) m hkm (by rwa [hM]), by simp only; omega⟩
  by_cases hB : k ≤ p ∧ cL cr p
  · obtain ⟨hkp, hL⟩ := hB
    have hp1 : 1/((p+1:ℕ):ℝ) ≤ 1/(p:ℝ) := inv_mono (by omega) (by omega)
    obtain ⟨p, rfl⟩ : ∃ t, p = t + 1 := ⟨p-1, by omega⟩
    by_cases hG : cG cr ((p+1)*p) ∨ p + 1 = k
    · exact ⟨_, h3 hc hcr hk (r+1) m (p+1) hm (by omega) (by omega) hkp hA hL
        (by simpa using hG), by simp only; omega⟩
    rw [not_or] at hG
    have hG1 : cL cr (p*(p+1)) := by rw [mul_comm]; exact (cLG _ _).resolve_right hG.1
    have hg := hG1.gain1 (by omega)
    have hLM : cL cr (p+1+1) := hG1.mono hcr (by
      have : 3 ≤ p := by omega
      nlinarith)
    have hp2 : 1/((p+1+1:ℕ):ℝ) ≤ 1/((p+1:ℕ):ℝ) := inv_mono (by omega) (by omega)
    obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m-1, by omega⟩
    have D : ∀ (hr : 1 ≤ r), Dev k c cr r true (x+1) (1/(p:ℝ) - cr) := fun hr => by
      refine dev1 hcr (p+1+1) (by omega) ?_ (by linarith)
        (fun hm => dd hc hcr hk hm hr (by omega) hA' hL (by linarith))
        (fun r' h => dd0 hc hcr hk (by omega) (by omega) hA' hL (by linarith))
      exact dd hc hcr hk (by omega) hr (by omega) hA hLM (by linarith)
    by_cases h4 : 3 ≤ r
    · obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r-1, by omega⟩
      have H := ThirdPartyRetaliationSuppression.h1 hc hcr hk t (x+1+1) p (by omega) (by omega) (by omega) hG1
      exact ⟨_, atk (Or.inr (Or.inr ⟨by omega, rfl, rfl, rfl⟩)) p (by simp [en]; omega) H (by omega)
        (D (by omega)), by simp⟩
    · -- r = 2, m = k-1
      have hr2 : r = 2 := by omega
      subst hr2
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x-1, by omega⟩
      have H := ThirdPartyRetaliationSuppression.h1 hc hcr hk 2 (y+1+1) p (by omega) (by omega) (by omega) hG1
      exact ⟨_, atk (Or.inr (Or.inl ⟨by omega, rfl, rfl, rfl⟩)) p (by simp [en]; omega) H (by omega)
        (D (by omega)), by simp⟩
  -- now `c_r M ≥ 1`
  have hGM : cG cr (p+1) := by
    rcases hC with h | h
    · exact ((cLG cr p).resolve_left fun h' => hB ⟨by omega, h'⟩).mono hcr (by omega)
    · exact h
  have hkill := hGM.val (by omega)
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · -- last mover
    have hT := t_att (cr := cr) hc hA
    obtain rfl : p = m := by omega
    rw [min_eq_right (by omega), Nat.sub_self] at hT
    refine ⟨_, pass_dead hT (by simp) ?_, by simpa using hm⟩
    refine dev1 hcr (p+1) rfl (t_dead hc hk (by omega) hA le_rfl) (by linarith)
      (fun hm => t_dead hc hk hm hA' (by linarith)) (fun r' h => by omega)
  obtain ⟨o', ho', hx'⟩ := ih r (by omega) (m+1) (p+1) hr0 (by omega) (by omega) hA (Or.inr hGM)
  by_cases hGp : cG cr p
  · have kid : ∀ r' m' w, r' < r+1 → 1 ≤ m' → m' + r' = p → 0 ≤ w → Low k c cr r' true m' w := by
      intro r' m' w h1 h2 h3 hw
      rcases Nat.eq_zero_or_pos r' with rfl | h0
      · exact t_dead hc hk h2 (by rwa [show m' = p by omega]) hw
      · obtain ⟨o, h4, h5⟩ := ih r' h1 m' p h0 h2 h3 hA' (Or.inr hGp)
        exact low_dead h4 h5 hw
    have D : ∀ v, 0 ≤ v → Dev k c cr r true m v := fun v hv =>
      dev1 hcr (p+1) (by omega) (low_dead ho' (by omega) hv) (by linarith)
        (fun hm => kid _ _ _ (by omega) hm (by omega) (by linarith))
        (fun r' h => kid _ _ _ (by omega) (by omega) (by omega) (by linarith))
    obtain ⟨a, j, x, y⟩ := o'
    cases x with
    | zero => exact ⟨_, pass_dead ho' (by simp) (D 0 le_rfl), by simpa using hm⟩
    | succ x => exact ⟨_, pass_alive _ rfl ho' (by simp only at hx'; omega) (D _ (inv_nn _)),
        by simp only at hx' ⊢; omega⟩
  · have hL : cL cr p := (cLG _ _).resolve_right hGp
    have hv := hL.val (by omega)
    have hp1 : 1/((p+1:ℕ):ℝ) ≤ 1/(p:ℝ) := inv_mono (by omega) (by omega)
    obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m-1, by omega⟩
    have H := ll hc hcr hk hr0 (by omega : x+1+r = p) hA' hL (by
      by_cases h1 : r = 1
      · exact Or.inl h1
      · right
        refine hGM.mono hcr ?_
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p-3, by omega⟩
        simp only [show q+3-1 = q+2 by omega]; nlinarith)
    refine ⟨_, atk (Or.inr (Or.inl ⟨hm, rfl, rfl, rfl⟩)) p (by simp [en]; omega) H le_rfl ?_, by simp⟩
    refine dev1 hcr (p+1) (by omega) (low_dead ho' (by omega) hv) (by linarith)
      (fun hm => dd hc hcr hk hm hr0 (by omega) hA' hL (by linarith))
      (fun r' h => dd0 hc hcr hk (by omega) (by omega) hA' hL (by linarith))

theorem kk0 (hk3 : 3 ≤ k) {r m M : ℕ} (hm : 1 ≤ m) (hM : m + r = M) (hA : Att k c M)
    (hC : k + 1 ≤ M ∨ cG cr M) {w : ℝ} (hw : 0 ≤ w) : Low k c cr r true m w := by
  rcases Nat.eq_zero_or_pos r with rfl | h
  · exact t_dead hc hk hm (by rwa [show m = M by omega]) hw
  · obtain ⟨o, h1, h2⟩ := kk hc hcr hk hk3 r m M h hm hM hA hC
    exact low_dead h1 h2 hw

/-- condition for "nobody attacks" with `p+1` others -/
def PC (k : ℕ) (c cr : ℝ) (p : ℕ) : Prop :=
  cG cr (p*(p+1)) ∧ (Att k c p → k + 1 ≤ p ∨ 2 ≤ cr * ((p*(p+2) : ℕ):ℝ))
omit hc hcr hk

theorem hdead (hc : 0 < c) (hcr : 0 < cr) (hk : 1 ≤ k) {r m p : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    (hp : m + r = p+1) (hnA : ¬ Att k c (p+1)) (h : ¬ PC k c cr p) :
    Red k c cr r true m ⟨false, 0, m-1, r⟩ := by
  by_cases hG : cG cr (p*(p+1))
  · have : ¬ (Att k c p → k + 1 ≤ p ∨ 2 ≤ cr * ((p*(p+2) : ℕ):ℝ)) := fun h' => h ⟨hG, h'⟩
    push Not at this
    exact h2 hc hcr hk r m p hr hm hp this.1 hnA this.2.2.le
  · exact ThirdPartyRetaliationSuppression.h1 hc hcr hk r m p hr hm hp ((cLG _ _).resolve_right hG)
include hc hcr hk

/-- P: nobody attacks, the checker does not attack -/
theorem pp (hk3 : 3 ≤ k) : ∀ r m p, m + r = p + 1 → ¬ Att k c (p+1) → PC k c cr p →
    1 ≤ p → Red k c cr r true m ⟨true, 0, m, r⟩ := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m p hp hnA hPC hp1
  cases r with
  | zero => obtain rfl : m = p+1 := by omega
            exact t_stay hnA
  | succ r =>
    have hl1 : 1/((p+1:ℕ):ℝ) ≤ 1/((p+1+1:ℕ):ℝ) + cr :=
      cG.loss1 (by omega) (hPC.1.mono hcr (by nlinarith))
    have kid : ∀ r' m', r' < r+1 → 1 ≤ m' → m' + r' = p →
        Low k c cr r' true m' (1/((p+1+1:ℕ):ℝ) + cr) := by
      intro r' m' h1' h2' h3'
      have w0 : 0 ≤ 1/((p+1+1:ℕ):ℝ) + cr := by have := inv_nn (p+1+1); linarith
      by_cases hA : Att k c p
      · rcases hPC.2 hA with h | h
        · exact kk0 hc hcr hk hk3 h2' h3' hA (Or.inl h) w0
        · rcases cLG cr p with h' | h'
          · exact dd0 hc hcr hk h2' h3' hA h'
              (loss (a := p) (d := 2) (by omega) (by exact_mod_cast h))
          · exact kk0 hc hcr hk hk3 h2' h3' hA (Or.inr h') w0
      · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p-1, by omega⟩
        have full : Red k c cr r' true m' ⟨true, 0, m', r'⟩ →
            Low k c cr r' true m' (1/((q+1+1+1:ℕ):ℝ) + cr) := fun h =>
          low_alive (q+1+1) h h2' le_rfl (by simp [Out.s]; omega) hl1
        by_cases h0 : r' = 0
        · subst h0; obtain rfl : m' = q+1 := by omega
          exact full (t_stay hA)
        by_cases h1 : r' = 1
        · subst h1; obtain rfl : m' = q := by omega
          exact full (pa hc hcr hk hA hPC.1)
        by_cases hq : PC k c cr q
        · exact full (ih r' h1' m' q h3' hA hq (by omega))
        · exact low_dead (hdead hc hcr hk (by omega) h2' h3' hA hq) (by simp only; omega) w0
    have I := ih r (by omega) (m+1) p (by omega) hnA hPC hp1
    refine pass_alive (p+1+1) (by simp [en]; omega) I le_rfl ?_
    refine dev1 hcr (p+1) (by omega) ?_ hl1 (fun hm => kid _ _ (by omega) hm (by omega))
      (fun r' h => kid _ _ (by omega) (by omega) (by omega))
    exact low_alive (p+1+1) I (by simp) (by simp) (by simp [Out.s]; omega) le_rfl

/-- W: nobody attacks, the checker then kills `k` -/
theorem ww (hk3 : 3 ≤ k) : ∀ r m p, m + r = p + 1 → Att k c (p+1) → k ≤ p → cG cr (p+1) →
    (k + 1 ≤ p ∨ cG cr p) → ∃ x y, Red k c cr r true m ⟨true, k, x, y⟩ ∧ x + y + k = p + 1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro m p hp hA hkp hG hC
  cases r with
  | zero =>
    obtain rfl : m = p+1 := by omega
    have := t_att (cr := cr) hc hA
    rw [min_eq_left (by omega)] at this
    exact ⟨_, _, this, by omega⟩
  | succ r =>
    obtain ⟨x, y, hI, hs⟩ := ih r (by omega) (m+1) p (by omega) hA hkp hG hC
    have hx := (count hcr _ _ _ _ hI).2.2.2.2.1
    simp only at hx
    have hA' : Att k c p := hA.mono hc (by omega)
    have hkill := hG.val (by omega)
    have D : ∀ v, 0 ≤ v → Low k c cr r true (m+1) v → Dev k c cr r true m v := fun v hv hl =>
      dev1 hcr (p+1) (by omega) hl (by linarith)
        (fun hm => kk0 hc hcr hk hk3 hm (by omega) hA' hC (by linarith))
        (fun r' h => kk0 hc hcr hk hk3 (by omega) (by omega) hA' hC (by linarith))
    cases x with
    | zero => exact ⟨0, y, pass_dead hI (by simp) (D 0 le_rfl (low_dead hI (by simp) le_rfl)), hs⟩
    | succ x =>
      exact ⟨x, y+1, pass_alive _ rfl hI (by omega) (D _ (inv_nn _)
        (low_alive _ hI (by simp) hx rfl le_rfl)), by omega⟩

/-- Y: all movers attack, then the checker kills `k` -/
theorem yy (hk3 : 3 ≤ k) : ∀ r m x, m = r + k + x → Att k c (m+r) → cL cr (m+1-k) →
    Red k c cr r true m ⟨true, k, x, r⟩ := by
  intro r
  induction r with
  | zero =>
    intro m x hm hA hL
    have := t_att (cr := cr) hc hA
    rw [min_eq_left (by omega), show m + 0 - k = x by omega] at this
    exact this
  | succ r ih =>
    intro m x hm hA hL
    have hA' : Att k c (m+r) := hA.mono hc (by omega)
    have I := ih m (x+1) (by omega) hA' hL
    have hv := hL.val (by omega)
    have := inv_mono (a := m+1-k) (b := m+1+r) (by omega) (by omega)
    refine atk (Or.inr (Or.inl ⟨by omega, rfl, rfl, rfl⟩)) (m+1-k) (by simp [en]; omega) I (by omega) ?_
    refine dev1 hcr (m+1+r) rfl ?_ (by linarith) (fun hm => low_dead I (by simp only; omega) (by linarith))
      (fun r' h => kk0 hc hcr hk hk3 (by omega) rfl (hA.mono hc (by omega)) (by omega) (by linarith))
    exact kk0 hc hcr hk hk3 (by omega) rfl (by rwa [show m+1+r = m+(r+1) by omega]) (by omega) hv

end alive
end ThirdPartyRetaliationSuppression

namespace ThirdPartyRetaliationSuppression
variable {k : ℕ} {c cr : ℝ}

/-- every state has an equilibrium outcome -/
theorem exists_red (hc : 0 < c) (hcr : 0 < cr) : ∀ r e m, ∃ o, Red k c cr r e m o := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro e m
  cases r with
  | zero =>
    cases e
    · exact ⟨_, t_zero m⟩
    · by_cases h : Att k c m
      · exact ⟨_, t_att hc h⟩
      · exact ⟨_, t_stay h⟩
  | succ r =>
    have key : ∀ r' e' m', r' < r+1 → 1 ≤ m' → ∃ z b, Red k c cr r' e' m' z ∧ ok m' z b := by
      intro r' e' m' h1 h2
      obtain ⟨z, hz⟩ := ih r' h1 e' m'
      have hx := (count hcr _ _ _ _ hz).2.2.2.2.1
      by_cases h : 1 ≤ z.x
      · exact ⟨z, true, hz, hx, by simpa using h⟩
      · exact ⟨z, false, hz, hx, by simp; omega⟩
    have : ∀ s : List (Bool × ℕ × ℕ), (∀ t ∈ s, Kid r e m t.1 t.2.1 t.2.2) →
        (∃ v, (∃ z b, Red k c cr r e (m+1) z ∧ ok (m+1) z b ∧ fate z b ≤ v) ∧
          (∀ t ∈ s, ∃ z b, Red k c cr t.2.2 t.1 t.2.1 z ∧ ok t.2.1 z b ∧ fate z b - cr ≤ v) ∧
          ((∃ z b, Red k c cr r e (m+1) z ∧ ok (m+1) z b ∧ fate z b = v) ∨
           ∃ t ∈ s, ∃ z b, Red k c cr t.2.2 t.1 t.2.1 z ∧ ok t.2.1 z b ∧ fate z b - cr = v)) := by
      intro s
      induction s with
      | nil =>
        intro _
        obtain ⟨z, b, h1, h2⟩ := key r e (m+1) (by omega) (by omega)
        exact ⟨fate z b, ⟨z, b, h1, h2, le_rfl⟩, by simp, Or.inl ⟨z, b, h1, h2, rfl⟩⟩
      | cons t s ihs =>
        intro hs
        obtain ⟨v, ⟨z0, b0, p1, p2, p3⟩, hv2, hv3⟩ := ihs (fun t ht => hs t (List.mem_cons_of_mem _ ht))
        have hK := hs t List.mem_cons_self
        obtain ⟨z, b, h1, h2⟩ := key t.2.2 t.1 t.2.1 (by
          rcases hK with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega) (by
          rcases hK with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> omega)
        rcases le_total (fate z b - cr) v with h | h
        · refine ⟨v, ⟨z0, b0, p1, p2, p3⟩, ?_, ?_⟩
          · intro t' ht'
            rcases List.mem_cons.1 ht' with rfl | ht'
            · exact ⟨z, b, h1, h2, h⟩
            · exact hv2 t' ht'
          · rcases hv3 with h3 | ⟨t', ht', h3⟩
            · exact Or.inl h3
            · exact Or.inr ⟨t', List.mem_cons_of_mem _ ht', h3⟩
        · refine ⟨fate z b - cr, ⟨z0, b0, p1, p2, p3.trans h⟩, ?_, ?_⟩
          · intro t' ht'
            rcases List.mem_cons.1 ht' with rfl | ht'
            · exact ⟨z, b, h1, h2, le_rfl⟩
            · obtain ⟨z', b', h4, h5, h6⟩ := hv2 t' ht'; exact ⟨z', b', h4, h5, h6.trans h⟩
          · exact Or.inr ⟨t, List.mem_cons_self, z, b, h1, h2, rfl⟩
    classical
    obtain ⟨v, hv1, hv2, hv3⟩ := this
      ([(false, m+1, r), (e, m, r), (e, m+1, r-1)].filter (fun t => Kid r e m t.1 t.2.1 t.2.2))
      (fun t ht => by simpa using (List.mem_filter.1 ht).2)
    have D : Dev k c cr r e m v := by
      refine ⟨hv1, fun e' m' r' hK => ?_⟩
      refine hv2 (e', m', r') (List.mem_filter.2 ⟨?_, by simpa using hK⟩)
      rcases hK with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ <;> simp
    rcases hv3 with ⟨z, b, h1, h2, rfl⟩ | ⟨t, ht, z, b, h1, h2, rfl⟩
    · exact ⟨_, red_pass h1 h2 D⟩
    · exact ⟨_, red_atk (by simpa using (List.mem_filter.1 ht).2) h1 h2 D⟩

/-- the checker's payoff is at least that of leaving the final table alone -/
theorem pay_ge (hcr : 0 < cr) : ∀ r e m o, Red k c cr r e m o → o.al = true →
    1/((o.s + o.j : ℕ):ℝ) ≤ pay c o := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro e m o h hal
  cases r with
  | zero =>
    cases e
    · simp only [Red, Term, Bool.false_eq_true, if_false] at h; subst h; cases hal
    · simp only [Red, Term, if_true] at h
      obtain ⟨T, hT, hopt, rfl⟩ := h
      have := hopt 0 (Nat.zero_le _)
      simp only [pay, Out.s, if_true]
      rw [show 1 + (m - T) + 0 + T = m + 1 - 0 by omega, show 1 + (m-T) + 0 = m + 1 - T by omega]
      simpa using this
  | succ r =>
    rcases red_inv hcr h with ⟨z, b, hz, hb, rfl, -⟩ | ⟨e', m', r', z, hK, hz, hb, rfl, -⟩
    · rw [par_pay c hb, par_s hb]
      have hj : (par z b).j = z.j := by cases b <;> simp [par]
      rw [hj]; exact ih r (by omega) _ _ _ hz (by cases b <;> simpa [par] using hal)
    · rw [par_pay c hb, par_s hb]
      have hj : (par z true).j = z.j := by simp [par]
      rw [hj]
      exact ih r' (by rcases hK with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> omega) _ _ _ hz
        (by simpa [par] using hal)

theorem pay_nonneg (hcr : 0 < cr) {r e m o} (h : Red k c cr r e m o) : 0 ≤ pay c o := by
  cases hal : o.al
  · simp [pay, hal]
  · exact (inv_nn _).trans (pay_ge hcr _ _ _ _ h hal)

section fin
variable (hc : 0 < c) (hcr : 0 < cr) (hk3 : 3 ≤ k) {p : ℕ} (hp : 4 ≤ p) (hkp : k + 1 ≤ p)
include hc hcr hk3 hp hkp

theorem pc_of (hG : cG cr (p*(p+1))) : PC k c cr p := ⟨hG, fun _ => Or.inl hkp⟩

/-- X: the checker attacks a table of `p+1` but not of `p+2`; a given player can still die -/
theorem xx (hA : Att k c p) (hnA : ¬ Att k c (p+1)) (hG : cG cr (p*(p-1))) (hP : cG cr (p*(p+1)))
    (s : ℕ) (hs2 : 2 ≤ s) (hs : s + k ≤ p + 1) (hs' : p + 3 ≤ 2*s + k) (hsL : cL cr s)
    (hv : 1/((p+2:ℕ):ℝ) ≤ 1/(s:ℝ) - cr) : ∀ r m, m + r = p + 1 → 1 ≤ m → p + 2 ≤ r + s + k →
    ∃ o, Red k c cr r true m o ∧ o.x + 1 ≤ m := by
  have hk : 1 ≤ k := by omega
  have full := fun r m h => pp hc hcr hk hk3 r m p h hnA (pc_of hc hcr hk3 hp hkp hP) (by omega)
  have hl1 := (hP.mono hcr (by nlinarith : p*(p+1) ≤ (p+1)*(p+1+1))).loss1 (by omega)
  intro r
  induction r with
  | zero => intro m h1 h2 h3; omega
  | succ r ih =>
  intro m h1 h2 h3
  by_cases hb : p + 2 ≤ r + s + k
  · obtain ⟨o, ho, hx⟩ := ih (m+1) (by omega) (by omega) hb
    have hr0 : 1 ≤ r := by omega
    have hos := (count hcr _ _ _ _ ho).2.2.2.2.2.2
    have D : ∀ v, 0 ≤ v → 1/((p+1:ℕ):ℝ) ≤ v + cr → Dev k c cr r true m v := fun v hv hv' =>
      dev1 hcr (p+1) (by omega) (low_dead ho (by omega) hv) hv'
        (fun hm => kk0 hc hcr hk hk3 hm (by omega) hA (Or.inl hkp) (by linarith))
        (fun r' h => kk0 hc hcr hk hk3 (by omega) (by omega) hA (Or.inl hkp) (by linarith))
    by_cases hx0 : o.x = 0
    · by_cases hGp : cG cr (p+1)
      · exact ⟨o, pass_dead ho (by omega) (D 0 le_rfl (by have := hGp.val (by omega); linarith)), by omega⟩
      · have hL : cL cr p := ((cLG _ _).resolve_right hGp).mono hcr (by omega)
        obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m-1, by omega⟩
        refine ⟨_, atk (Or.inr (Or.inl ⟨h2, rfl, rfl, rfl⟩)) p (by simp [en]; omega)
          (ll hc hcr hk hr0 (by omega : x+1+r = p) hA hL (Or.inr hG)) le_rfl
          (D _ (hL.val (by omega)) ?_), by simp⟩
        have := inv_mono (a := p) (b := p+1) (by omega) (by omega); linarith
    · obtain ⟨a, j, x, y⟩ := o
      obtain ⟨x, rfl⟩ : ∃ t, x = t + 1 := ⟨x-1, by simp only at hx0; omega⟩
      simp only at hx
      refine ⟨_, pass_alive _ rfl ho (by omega) (D _ (inv_nn _) (hl1.trans ?_)), by simp only; omega⟩
      have h0 : en a + (x+1) + y ≤ p + 1 + 1 := by
        have : en true = 1 := rfl
        rw [s_eq, this] at hos; simp only at hos; omega
      have := inv_mono (by omega) h0; linarith
  · -- base: the attack chain
    have hr : r + s + k = p + 1 := by omega
    have hm : m + 1 - k = s := by omega
    obtain ⟨x, hx⟩ : ∃ x, m = r + k + (x+1) := ⟨m - r - k - 1, by omega⟩
    have Y := yy hc hcr hk hk3 r m (x+1) hx (by rwa [show m + r = p by omega]) (by rwa [hm])
    refine ⟨_, atk (Or.inr (Or.inl ⟨h2, rfl, rfl, rfl⟩)) s (by simp [en]; omega) Y (by omega) ?_,
      by simp only; omega⟩
    have h5 := inv_mono (a := s) (b := p+1) (by omega) (by omega)
    refine dev1 hcr (p+1) (by omega) ?_ (by linarith)
      (fun hm => low_dead Y (by simp only; omega) (by have := inv_nn s; linarith))
      (fun r' h => kk0 hc hcr hk hk3 (by omega) (by omega) hA (Or.inl hkp) (by have := inv_nn s; linarith))
    exact low_alive (p+2) (full r (m+1) (by omega)) (by simp) (by simp) (by simp [Out.s]; omega) hv

/-- Below the critical cost, player 1 can die after Pass (table `p+1` attacked). -/
theorem dead_low (hpar : 4 ≤ k ∨ p % 2 = 0) (hA : Att k c p)
    (hL : cL cr p ∨ (k + 1 = p ∧ cL cr (p-1))) :
    ∃ o, Red k c cr p true 1 o ∧ o.al = false := by
  have hk : 1 ≤ k := by omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p-1, by omega⟩
  by_cases ha : cL cr ((q+1)*(q+1+1))
  · exact ⟨_, ThirdPartyRetaliationSuppression.h1 hc hcr hk (q+1) 1 (q+1) (by omega) le_rfl (by omega) ha, rfl⟩
  have hP : cG cr ((q+1)*(q+1+1)) := (cLG _ _).resolve_left ha
  have hPC := pc_of hc hcr hk3 hp hkp hP
  by_cases hb : cL cr (q*(q+1))
  · have hg := hb.gain1 (by omega)
    have H := ThirdPartyRetaliationSuppression.h1 hc hcr hk (q-1) 2 q (by omega) (by omega) (by omega) hb
    refine ⟨_, atk (Or.inr (Or.inr ⟨by omega, rfl, rfl, rfl⟩)) q (by simp [en]; omega) H (by omega) ?_, rfl⟩
    have e1 := inv_mono (a := q+1) (b := q+1+1) (by omega) (by omega)
    have e2 := inv_mono (a := q+1) (b := q+1+1+1) (by omega) (by omega)
    refine dev1 hcr (q+1+1) (by omega) ?_ (by linarith)
      (fun hm => low_dead (ThirdPartyRetaliationSuppression.h1 hc hcr hk q 1 q (by omega) le_rfl (by omega) hb)
        (by simp) (by have := inv_nn q; linarith)) (fun r' h => ?_)
    · by_cases hA1 : Att k c (q+1+1)
      · exact dd hc hcr hk (by omega) (by omega) (by omega) hA1 (hb.mono hcr (by nlinarith)) (by linarith)
      · exact low_alive (q+1+1+1) (pp hc hcr hk hk3 q 2 (q+1) (by omega) hA1 hPC (by omega)) (by simp)
          (by simp) (by simp [Out.s]; omega) (by linarith)
    · obtain rfl : r' = q - 1 := by omega
      exact low_dead H (by simp) (by have := inv_nn q; linarith)
  have hG : cG cr ((q+1)*(q+1-1)) := by
    rw [Nat.add_sub_cancel, mul_comm]; exact (cLG _ _).resolve_left hb
  -- a mover who passes at the full table can be punished by death
  have pun : ∀ s, 2 ≤ s → s + k ≤ q+1+1 → q+1+3 ≤ 2*s+k → cL cr s → 1/((q+1+2:ℕ):ℝ) ≤ 1/(s:ℝ) - cr →
      ∀ v, 0 ≤ v → Low k c cr q true 2 v := by
    intro s h1 h2 h3 h4 h5 v hv
    by_cases hA1 : Att k c (q+1+1)
    · exact kk0 hc hcr hk hk3 (by omega) (by omega) hA1 (Or.inl (by omega)) hv
    · obtain ⟨o, h6, h7⟩ := xx hc hcr hk3 hp hkp hA hA1 hG hP s h1 h2 h3 h4 h5 q 2 (by omega)
        (by omega) (by omega)
      exact low_dead h6 h7 hv
  by_cases hLp : cL cr (q+1)
  · -- s = min(p/2, p+1-k)
    have hs : ∃ s, 2 ≤ s ∧ s + k ≤ q+1+1 ∧ q+1+3 ≤ 2*s+k ∧ 2*s ≤ q+1 := by
      rcases le_total ((q+1)/2) (q+1+1-k) with h | h
      · exact ⟨(q+1)/2, by omega, by omega, by omega, by omega⟩
      · exact ⟨q+1+1-k, by omega, by omega, by omega, by omega⟩
    obtain ⟨s, s1, s2, s3, s4⟩ := hs
    have hv := hLp.val (by omega)
    have hsv : 1/((q+1+2:ℕ):ℝ) ≤ 1/(s:ℝ) - cr := by
      have a1 := inv_mono (a := q+1) (b := q+1+2) (by omega) (by omega)
      have a2 : 2 * (1/((q+1:ℕ):ℝ)) ≤ 1/(s:ℝ) := by
        have s0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
        have q0 : (0:ℝ) < ((q+1:ℕ):ℝ) := by positivity
        have : (2:ℝ) * s ≤ ((q+1:ℕ):ℝ) := by exact_mod_cast s4
        rw [mul_one_div, div_le_div_iff₀ q0 s0]; linarith
      linarith
    have H := ll hc hcr hk (by omega) (by omega : 1 + q = q+1) hA hLp (Or.inr hG)
    refine ⟨_, atk (x := 0) (Or.inr (Or.inl ⟨le_rfl, rfl, rfl, rfl⟩)) (q+1) (by simp [en]; omega) H le_rfl ?_, rfl⟩
    have e1 := inv_mono (a := q+1) (b := q+1+1) (by omega) (by omega)
    exact dev1 hcr (q+1+1) (by omega) (pun s s1 s2 s3 (hLp.mono hcr (by omega)) hsv _ hv) (by linarith)
      (fun hm => dd hc hcr hk hm (by omega) (by omega) hA hLp (by linarith))
      (fun r' h => dd0 hc hcr hk (by omega) (by omega) hA hLp (by linarith))
  · -- k = n-3 and 1/p ≤ c_r ≤ 1/(p-1): two attacks
    have hGp : cG cr (q+1) := (cLG _ _).resolve_left hLp
    obtain ⟨hkq, hLq⟩ := hL.resolve_left hLp
    rw [Nat.add_sub_cancel] at hLq
    have hv := hLq.val (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 3 := ⟨q-3, by omega⟩
    have hAq : Att k c (t+3) := hA.mono hc (by omega)
    have H0 := ll hc hcr hk (r := t+1) (m := 2) (by omega) (by omega) hAq hLq (Or.inr (by
      refine hGp.mono hcr ?_
      rw [show t+3-1 = t+2 by omega]; nlinarith))
    have e0 := inv_mono (a := t+3) (b := t+3+1) (by omega) (by omega)
    have e1 := inv_mono (a := t+3) (b := t+3+1+1) (by omega) (by omega)
    have H1 : Red k c cr (t+2+1) true 1 ⟨false, 0, 1, t+1+1⟩ := by
      refine atk (Or.inr (Or.inr ⟨by omega, rfl, rfl, rfl⟩)) (t+3) (by simp [en]; omega) H0 (by omega) ?_
      exact dev1 hcr (t+3+1) (by omega)
        (kk0 hc hcr hk hk3 (by omega) (by omega) hA (Or.inl hkp) hv) (by linarith)
        (fun hm => dd hc hcr hk hm (by omega) (by omega) hAq hLq (by linarith))
        (fun r' h => dd0 hc hcr hk (by omega) (by omega) hAq hLq (by linarith))
    have hsv : 1/((t+3+1+2:ℕ):ℝ) ≤ 1/((2:ℕ):ℝ) - cr := by
      have a1 := inv_mono (a := 3) (b := t+3) (by omega) (by omega)
      have a2 := inv_mono (a := 6) (b := t+3+1+2) (by omega) (by omega)
      norm_num at a1 a2 ⊢; push_cast at hv a1 a2 ⊢; norm_num at *; linarith
    refine ⟨_, atk (x := 0) (Or.inr (Or.inl ⟨le_rfl, rfl, rfl, rfl⟩)) (t+3) (by simp [en]; omega) H1 le_rfl ?_, rfl⟩
    exact dev1 hcr (t+3+1+1) (by omega)
      (pun 2 le_rfl (by omega) (by omega) (hLq.mono hcr (by omega)) hsv _ hv) (by linarith)
      (fun hm => kk0 hc hcr hk hk3 hm (by omega) hA (Or.inl hkp) (by have := inv_nn (t+3); linarith))
      (fun r' h => kk0 hc hcr hk hk3 (by omega) (by omega) hA (Or.inl hkp) (by have := inv_nn (t+3); linarith))

/-- For every `c, c_r > 0` some outcome after Pass is no better for player 1 than some outcome after Challenge. -/
theorem fails (hpar : 4 ≤ k ∨ p % 2 = 0) :
    ∃ u v, Red k c cr p true 1 u ∧ Red k c cr p true 0 v ∧ pay c u ≤ pay c v := by
  have hk : 1 ≤ k := by omega
  have ofdead : (∃ o, Red k c cr p true 1 o ∧ o.al = false) →
      ∃ u v, Red k c cr p true 1 u ∧ Red k c cr p true 0 v ∧ pay c u ≤ pay c v := by
    rintro ⟨u, hu, hal⟩
    obtain ⟨v, hv⟩ := exists_red (k := k) hc hcr p true 0
    exact ⟨u, v, hu, hv, by have := pay_nonneg hcr hv; simpa [pay, hal] using this⟩
  have full1 : ∀ q, p = q → ¬ Att k c (q+1) → PC k c cr q →
      Red k c cr p true 1 ⟨true, 0, 1, p⟩ := fun q hq h1 h2 =>
    pp hc hcr hk hk3 p 1 q (by omega) h1 h2 (by omega)
  have payfull : pay c ⟨true, 0, 1, p⟩ = 1/((p+2:ℕ):ℝ) := by
    simp [pay, Out.s]; ring
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p-1, by omega⟩
  by_cases hA : Att k c (q+1)
  · by_cases hhigh : cG cr (q+1) ∧ (k + 1 ≤ q ∨ cG cr q)
    · obtain ⟨hG, hC⟩ := hhigh
      obtain ⟨x, y, hv, hs⟩ := ww hc hcr hk hk3 (q+1) 0 q (by omega) hA (by omega) hG hC
      by_cases hA1 : Att k c (q+1+1)
      · obtain ⟨x', y', hu, hs'⟩ := ww hc hcr hk hk3 (q+1) 1 (q+1) (by omega) hA1 (by omega)
          (hG.mono hcr (by omega)) (Or.inl hkp)
        refine ⟨_, _, hu, hv, ?_⟩
        simp only [pay, if_true]
        have := inv_mono (a := (⟨true, k, x, y⟩ : Out).s) (b := (⟨true, k, x', y'⟩ : Out).s)
          (by simp [Out.s] <;> omega) (by simp [Out.s] <;> omega)
        linarith
      · refine ⟨_, _, full1 _ rfl hA1 (pc_of hc hcr hk3 hp hkp (hG.mono hcr (by nlinarith))), hv, ?_⟩
        rw [payfull]
        refine le_trans (inv_mono ?_ ?_) (pay_ge hcr _ _ _ _ hv rfl) <;> simp [Out.s] <;> omega
    · refine ofdead (dead_low hc hcr hk3 hp hkp hpar hA ?_)
      by_cases hL : cL cr (q+1)
      · exact Or.inl hL
      · have hG := (cLG _ _).resolve_left hL
        right
        have h1 : ¬ (k + 1 ≤ q) := fun h => hhigh ⟨hG, Or.inl h⟩
        exact ⟨by omega, (cLG _ _).resolve_right fun h => hhigh ⟨hG, Or.inr h⟩⟩
  · have hA1 : ¬ Att k c (q+1+1) := fun h => hA (h.mono hc (by omega))
    by_cases hPC : PC k c cr q
    · have hP : PC k c cr (q+1) := ⟨hPC.1.mono hcr (by nlinarith), fun h => absurd h hA⟩
      refine ⟨_, _, full1 _ rfl hA1 hP, pp hc hcr hk hk3 (q+1) 0 q (by omega) hA hPC (by omega), ?_⟩
      rw [payfull]
      have := inv_mono (a := q+2) (b := q+1+2) (by omega) (by omega)
      refine this.trans (le_of_eq ?_)
      simp [pay, Out.s]; ring
    · apply ofdead
      by_cases ha : cL cr ((q+1)*(q+1+1))
      · exact ⟨_, ThirdPartyRetaliationSuppression.h1 hc hcr hk (q+1) 1 (q+1) (by omega) le_rfl (by omega) ha, rfl⟩
      have hP : PC k c cr (q+1) := ⟨(cLG _ _).resolve_left ha, fun h => absurd h hA⟩
      have H := hdead hc hcr hk (r := q-1) (m := 2) (p := q) (by omega) (by omega) (by omega) hA hPC
      have H' := hdead hc hcr hk (r := q) (m := 1) (p := q) (by omega) (by omega) (by omega) hA hPC
      have hg : 1/((q+2:ℕ):ℝ) ≤ 1/(q:ℝ) - cr := by
        by_cases hG : cG cr (q*(q+1))
        · have : ¬ (Att k c q → k + 1 ≤ q ∨ 2 ≤ cr * ((q*(q+2) : ℕ):ℝ)) := fun h' => hPC ⟨hG, h'⟩
          push Not at this
          exact gain (d := 2) (by omega) (by exact_mod_cast this.2.2.le)
        · have := cL.gain1 (a := q) (by omega) ((cLG _ _).resolve_right hG)
          have := inv_mono (a := q+1) (b := q+2) (by omega) (by omega); linarith
      refine ⟨_, atk (Or.inr (Or.inr ⟨by omega, rfl, rfl, rfl⟩)) q (by simp [en]; omega) H (by omega) ?_, rfl⟩
      have e1 := inv_mono (a := q) (b := q+1+1) (by omega) (by omega)
      have e2 := inv_mono (a := q+2) (b := q+1+1+1) (by omega) (by omega)
      refine dev1 hcr (q+1+1) (by omega) ?_ (by linarith)
        (fun hm => low_dead H' (by simp) (by have := inv_nn q; linarith)) (fun r' h => ?_)
      · exact low_alive (q+1+1+1) (pp hc hcr hk hk3 q 2 (q+1) (by omega) hA1 hP (by omega)) (by simp)
          (by simp) (by simp [Out.s]; omega) (by linarith)
      · obtain rfl : r' = q - 1 := by omega
        exact low_dead H (by simp) (by have := inv_nn q; linarith)

end fin

/-- No suppression for `3 ≤ k ≤ n-3` when `k ≥ 4` or `n` is even. -/
theorem suppression_fails {n k : ℕ} (hn : 6 ≤ n) (hk3 : 3 ≤ k) (hkn : k ≤ n - 3)
    (hpar : 4 ≤ k ∨ n % 2 = 0) : ¬ UniversalSuppression n k (by omega) := by
  rw [suppression_iff_red]
  rintro ⟨c, cr, hc, hcr, H⟩
  obtain ⟨u, v, hu, hv, h⟩ := fails hc hcr hk3 (p := n-2) (by omega) (by omega) (by omega)
  exact absurd (H u v hu hv) (not_lt.2 h)

/-- **Corrected rule**, for every `n ≥ 5`. -/
theorem suppression_rule (n k : ℕ) (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    UniversalSuppression n k (by omega) ↔ k ≤ 2 ∨ k = n - 2 ∨ (k = 3 ∧ n % 2 = 1) := by
  constructor
  · intro h
    by_contra hh
    exact suppression_fails (n := n) (k := k) (by omega) (by omega) (by omega) (by omega) h
  · exact suppression_holds hn hk1 hkn

/-- The rule first proposed (suppression iff `k ≠ n - 3`, for `n ≥ 6`) is false: it fails at `n = 8`, `k = 3`. -/
theorem proposed_rule_false : ¬ (∀ (n k : ℕ) (hn : 6 ≤ n), 1 ≤ k → k ≤ n - 2 →
    (UniversalSuppression n k (by omega) ↔ k ≠ n - 3)) := by
  intro h
  exact suppression_fails (n := 8) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((h 8 3 (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num))

end ThirdPartyRetaliationSuppression

