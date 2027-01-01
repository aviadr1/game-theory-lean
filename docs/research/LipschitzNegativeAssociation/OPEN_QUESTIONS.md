# The open question, a reduction to two sets, and what cannot work

Everything here is on paper or computed; nothing in this note is proved in Lean. The main statement is **open**. The reduction in Section 2 is complete, but its hypothesis is not proved.

## 1. The question

A law μ on {0,1}ⁿ is negatively associated (NA) if E[f g] ≤ E[f] E[g] for all increasing f, g that depend on disjoint sets of coordinates. A function f is 1-Lipschitz if changing one coordinate changes it by at most 1.

> **Question (Mossel; Pemantle and Peres, Conjecture 1.2).** Are there absolute constants c₀, c > 0 with P(f − E f ≥ a) ≤ c₀ exp(−c a²/n) for every n, every NA law on {0,1}ⁿ, every 1-Lipschitz f and every a > 0?

## 2. Reduction to two sets

**Notation.** |x∖y| is the number of coordinates with xᵢ = 1 and yᵢ = 0. For an up-set U and a down-set D write d(D,U) = min |x∖y| over x ∈ U, y ∈ D. For a random pair (X,Y), "the pair joins U and D" means that one of X, Y is in U and the other is in D.

**The two-point class.** 𝒞ₙ is the set of exchangeable pairs (X,Y) of points of {0,1}ⁿ with

    E (A(X) − A(Y)) (B(X) − B(Y)) ≤ 0        for all up-sets A, B on disjoint sets of coordinates

(A and B also denote the indicators). Two independent copies of an NA law are in 𝒞ₙ, because the left side is then 2 Cov(A,B). The class is closed under projection to a set of coordinates.

**Count pairs.** For S ⊆ {1,…,n} let N_S(x) be the number of ones of x in S. A count pair with gap m is U = {N_S ≥ k+m}, D = {N_S ≤ k}. Let αₙ(m) be the supremum of P((X,Y) joins U and D) over all pairs in 𝒞ₙ and all count pairs with an integer gap at least m.

> **Hypothesis H (count pairs are extremal up to e^{o(n)}).** For each fixed d in (0, 1/4] there are εₙ → 0, depending only on n and d, such that P((X,Y) joins U and D) ≤ e^{εₙ n} αₙ(dn) for every pair in 𝒞ₙ, every up-set U and every down-set D with d(D,U) ≥ dn.

**Theorem 1.** Hypothesis H implies a positive answer to the question.

The proof has five steps.

### Step 1. Count pairs satisfy the right bound

**Lemma 1.** For every pair in 𝒞ₙ, every S with s = |S| ≥ 1 elements and every m > 0,

    P(|N_S(X) − N_S(Y)| ≥ m) ≤ 91 exp(−m²/(32 s)) ≤ 91 exp(−m²/(32 n)).

*Proof.* Project to S. Split S into I and J. Let a = N_I, b = N_J and u = a − b, and write a, b, u for the values at x and a′, b′, u′ for those at y. Fix an integer g ≥ 0. For integers r, A_r = {N_I ≥ r} and B_r = {N_J ≥ r+g} are up-sets on I and on J. Put

    Σ = Σ_r (A_r(x) − A_r(y)) (B_r(x) − B_r(y)),        a finite sum,

and δ = |N_S(x) − N_S(y)|. For all x, y,

    Σ ≥ ½ (δ − 2g − |u| − |u′|)₊ − (|u| − g)₊ − (|u′| − g)₊.        (1)

By symmetry let N_S(x) ≥ N_S(y).

- *a ≥ a′ and b ≥ b′.* Then Σ = (min(a, b−g) − max(a′, b′−g))₊. Since 2 min(a, b−g) = a + b − g − |u+g| ≥ a + b − 2g − |u| and 2 max(a′, b′−g) = a′ + b′ − g + |u′+g| ≤ a′ + b′ + |u′|, (1) follows.
- *a > a′ and b < b′.* Each nonzero term is −1 and needs a′ < r ≤ b′ − g, so there are at most (−u′ − g)₊ of them. Also |u| + |u′| ≥ (a − a′) + (b′ − b) ≥ δ, so the first term on the right of (1) is 0.
- *a < a′ and b > b′.* The same, with x and y exchanged in the count: at most (−u − g)₊ terms, and again |u| + |u′| ≥ δ.

Now choose I uniformly at random. For a fixed x, u is a sum of at most s independent signs. So E|u| ≤ √s, and P(|u| > v) ≤ 2 exp(−v²/(2s)) by Hoeffding, which gives E(|u| − g)₊ ≤ √(2πs) exp(−g²/(2s)). Take expectations in (1) over the pair and over I. The left side is at most 0. By Jensen's inequality for the average over I,

    E (δ − 2g − 2√s)₊ ≤ 4 √(2πs) exp(−g²/(2s)).

If m ≥ 12√s, take g = ⌊m/3⌋, which is at least m/4 because m ≥ 12. Then m − 2g − 2√s ≥ m/6 ≥ 2√s, and Markov's inequality gives P(δ ≥ m) ≤ 2√(2π) exp(−m²/(32s)). If m < 12√s, the right side of the claim is more than 91 e^{−4.5} > 1. ∎

A pair that joins the sets of a count pair with gap m has δ ≥ m. Hence αₙ(dn) ≤ 91 exp(−d²n/32).

### Step 2. From functions to sets

Let F be increasing and 1-Lipschitz, (X,Y) in 𝒞ₙ and d ∈ (0, 1/2]. Subtract a constant so that 0 ≤ F(0) < 1. Then G = ⌊F⌋ is increasing, its one-bit increments are 0 or 1, its values are in {0,…,n}, and |G(x) − G(y)| ≥ |F(x) − F(y)| − 1. For n ≥ 2/d, |F(X) − F(Y)| ≥ dn implies |G(X) − G(Y)| ≥ dn/2. Let m = ⌈dn/2⌉. Then (X,Y) joins U_k = {G ≥ k+m} and D_k = {G ≤ k} for some k in {0,…,n}. For x ∈ U_k and y ∈ D_k we have G(x) ≤ G(x ∨ y) ≤ G(y) + |x∖y|, so d(D_k,U_k) ≥ m ≥ (d/2) n. Hypothesis H at d/2 and Step 1 give

    P(|F(X) − F(Y)| ≥ dn) ≤ (n+1) · 91 · exp(−d²n/128 + εₙ n) = exp(−d²n/128 + o(n)).

For d ∈ (1/2, 1] the bound at 1/2 gives exp(−n/512 + o(n)) ≤ exp(−d²n/512 + o(n)). So for each fixed d ∈ (0,1], with c = 1/512,

    P(|F(X) − F(Y)| ≥ dn) ≤ exp(−c d² n + o(n)),        (2)

with o(n) uniform over the pairs in 𝒞ₙ and over F.

### Step 3. The factor e^{o(n)} costs nothing

From here on only independent copies X, Y of an NA law are needed. Let Lₙ(t) be the supremum of E cosh(t(F(X) − F(Y))) over NA laws on {0,1}ⁿ and increasing 1-Lipschitz F.

**Lemma 2.** If (2) holds for independent copies of NA laws, uniformly, then Lₙ(t) ≤ exp(n t²/(4c)) for all n and all t > 0.

*Proof.* An independent product of two NA laws is NA: for f, g increasing on disjoint sets, E f(X,x′) g(X,x′) ≤ φ(x′) ψ(x′) with φ(x′) = E f(X,x′) and ψ(x′) = E g(X,x′). These are increasing and depend on disjoint sets, so averaging over x′ gives the claim. For F + F′ on the product, cosh(p+q) = cosh p cosh q + sinh p sinh q, and the last term has mean 0 by symmetry. So L_{n+m}(t) ≥ Lₙ(t) L_m(t), and Lₙ(t)^k ≤ L_{kn}(t).

Fix t and an integer J. For laws on N bits, cut [0,N] into J equal intervals. Then

    L_N(t) ≤ Σ_{j<J} e^{t(j+1)N/J} sup P(|F(X)−F(Y)| ≥ jN/J) ≤ J exp( N (t/J + max_e (t e − c e²)) + o(N) ),

where (2) is used at the finitely many values d = j/J, and the maximum is t²/(4c). Take N = kn, k → ∞, and then J → ∞. ∎

### Step 4. Exponential moments

For independent copies, E cosh(t(F(X) − F(Y))) = E e^{tF} · E e^{−tF}. By Jensen both E e^{t(F−EF)} and E e^{−t(F−EF)} are at least 1, so each is at most exp(C n t²) with C = 1/(4c) = 128.

### Step 5. Functions that are not monotone

Let f be 1-Lipschitz, N(x) the number of ones, and G = (f+N)/2. Then G is increasing and 1-Lipschitz, and f = 2G − N. By Cauchy–Schwarz,

    E e^{t(f−Ef)} ≤ (E e^{4t(G−EG)})^{1/2} (E e^{−2t(N−EN)})^{1/2} ≤ exp(10 C n t²).

Chernoff's bound gives P(f − Ef ≥ a) ≤ exp(−a²/(40 C n)) = exp(−a²/(5120 n)). ∎

(That the increasing case suffices was also proved in Lean by @SirMacke in the notes on the problem page.)

### How much the reduction gives

- **An equivalent form.** The question has a positive answer if and only if there is c > 0 such that μ(U) μ(D) ≤ exp(−c d² n + o(n)) for each fixed d ∈ (0, 1/4], uniformly over NA laws μ, up-sets U and down-sets D with d(D,U) ≥ dn.
  *Proof.* "If" is Steps 2 to 5, with this bound in place of Hypothesis H; the constants change. For "only if", F(x) = min over y ∈ D of |x∖y| is increasing and 1-Lipschitz, it is 0 on D and at least dn on U. If E F ≥ dn/2, then D ⊆ {F − EF ≤ −dn/2}; otherwise U ⊆ {F − EF ≥ dn/2}. Either way one of μ(U), μ(D) is at most c₀ exp(−c d² n/4).
- **Hypothesis H is stronger than needed.** It asks for all pairs in 𝒞ₙ, not only for independent copies of NA laws, and it compares with counts at the same distance d. If H fails, the question stays open. If H is weakened to a comparison with αₙ(κdn) for an absolute κ > 0, it becomes equivalent to the exponential bound on 𝒞ₙ itself, because independent fair bits and U = {N ≥ (1+d)n/2}, D = {N ≤ (1−d)n/2} already give αₙ(dn) ≥ exp(−C d² n − o(n)). So the content is in the extremal structure.

## 3. Evidence for Hypothesis H: computed, not proved

[`two_set_lp.py`](two_set_lp.py) computes, for given U and D, the largest probability that a pair in 𝒞ₙ joins them. All the constraints that define 𝒞ₙ are used. The solver works in floating point.

| n | gap m | largest value over all (U,D) | largest value over count pairs |
|---|---|---|---|
| 2 | 1, 2 | 1, 0.5 | 1, 0.5 |
| 3 | 1, 2, 3 | 1, 0.5, 0.25 | 1, 0.5, 0.25 |
| 4 | 1, 2, 3, 4 | 1, 0.666667, 0.25, 0.125 | 1, 0.666667, 0.25, 0.125 |

So for n ≤ 4 the computed maxima are attained by count pairs, without any factor. **This is weak evidence.** In Section 4.1 a bound that holds for all smaller n fails from n = 54 on.

## 4. Approaches that fail

### 4.1 Splits with one small side

**Proposition 2.** For every k and C there are n, an increasing 1-Lipschitz F, and a law μ on {0,1}ⁿ with Cov(f,g) ≤ 0 for all increasing f, g on disjoint sets of which one has at most k elements, and Var F > C n.

*Proof.* If μ₁, μ₂ are NA and have the same marginals on every set of at most k coordinates, then μ = (μ₁+μ₂)/2 has the property: the covariance under μ is the average of the two covariances plus (E₁f − E₂f)(E₁g − E₂g)/4, and one factor is 0. On k+1 bits take the exchangeable laws whose number of ones has generating function P(z), with positive coefficients and simple real roots, and P(z) + e(z−1)^{k+1} with small e ≠ 0. Both are strongly Rayleigh, hence NA (Borcea, Brändén and Liggett). Their factorial moments up to order k agree, so their marginals on k bits agree. The function h = min(number of ones, 1) has means that differ by |e|, since only the constant coefficient matters. Take m independent blocks, n = (k+1)m, and let F be the sum of h over the blocks. The two product laws are NA and agree on k coordinates, and the means of F differ by |e|m, so Var F ≥ e²m²/4. ∎

**Explicit case, k = 1.** Let n = 2m. With probability ½ all bits are independent and fair; with probability ½ the bits form m independent pairs (z, 1−z) with z fair. Let F be the number of pairs that contain a one. Then Var F = m²/64 + 3m/32, which exceeds n/4 from n = 54 on.

This law also satisfies Hoeffding's bound for every sum Σ wᵢxᵢ with 0 ≤ wᵢ ≤ 1, because both parts do and have the same means. So tests of one bit against the rest, together with sub-Gaussian bounds for linear sums, do not even give Var F = o(n²). The law is not NA. A proof must use splits with both sides growing.

### 4.2 Induction by a product formula for pairs

For NA laws the exponential moment of f(X,Y) is at most a product over the two blocks (`S_le_mul`, in Lean). For pairs in 𝒞ₙ this fails. On two bits take, with probability ½, X uniform and Y = 1 − X, and with probability ½, X = Y. Both parts are in 𝒞₂ and the condition is linear, so the mixture is too. If cosh t = 3/2, then E cosh(t(N(X) − N(Y))) = (1 + 9/4)/2 = 13/8, but the product of the two one-bit values is (5/4)² = 25/16.

### 4.3 Shifting coordinates

One would like to move (U,D) towards a count pair by shifts of two coordinates, shifting D in the opposite direction to U. This can lower the maximum. For n = 5 and gap 2 write x = x₁x₂x₃x₄x₅.

- Before the shift, D is generated by 00011, 01001, 10100. The maximum is 19/35.
- After the shift, D is generated by 00011, 00100, 01001, 11000. The maximum is 1/2, even with the largest possible U.

The script finds a pair and a dual certificate with these values and checks both in exact rational arithmetic. So a proof by such shifts cannot be monotone step by step.

### 4.4 Certificates made of counts only

Step 1 uses only the up-sets {N_I ≥ r}. For other pairs (U,D) these are not enough. For six bits, let F be the number of pairs {1,2}, {3,4}, {5,6} that contain a one, D = {F ≤ 1}, and U the largest up-set at distance 2. With count constraints on all splits the computed bound is 1; with all constraints it is 0.582192 (floating point). A certificate must use up-sets adapted to U and D.

### 4.5 Comparison with an independent copy

This gives a true bound, but it stops at deviations of size n/4.

**Proposition 3.** Let μ be NA, pᵢ = P(xᵢ = 1), V = Σ pᵢ(1−pᵢ) ≤ n/4, F increasing and 1-Lipschitz, and s ≥ 0. Then P(F − EF ≥ V + s) ≤ exp(−2s²/n), and the same holds for P(F − EF ≤ −V − s).

*Proof.* F(x) ≤ F(x ∧ y) + |x∖y| ≤ F(y) + |x∖y|. Average over y with law μ: F(x) − EF ≤ W(x) = Σ xᵢ(1−pᵢ). Here E W = V, and W is a sum of increasing functions of single bits, so the product bound for NA bits and Hoeffding's lemma give the claim. For the lower tail use F(y) ≤ F(x) + |y∖x| in the same way. ∎

So deviations dn with fixed d > 1/4 are exponentially unlikely. The open range is 0 < d ≤ 1/4.

## 5. Two more classes of functions and laws (paper proofs)

**Proposition 4 (few sets in general position).** Let 𝓕 be a family of subsets of {1,…,n} of VC dimension at most v ≥ 1, let c_A be constants, and f(x) = max over A ∈ 𝓕 of N_A(x) + c_A. For NA bits, Var f ≤ C v n and P(|f − Ef| ≥ a) ≤ c₀ exp(−c a²/(v n)), with absolute constants.

*Proof.* Let Z_A = N_A − E N_A and s = max_A (E N_A + c_A). Then |f − s| ≤ sup_A |Z_A|. For two sets, Z_A − Z_B = Z_{A∖B} − Z_{B∖A}. Cauchy–Schwarz and the product bound for NA bits, once for increasing and once for decreasing factors, give E exp(t(Z_A − Z_B)) ≤ exp(t² |A △ B|/4). So Z has sub-Gaussian increments for the metric √|A △ B|. By Haussler's packing bound, a subfamily with pairwise Hamming distance at least k has at most e(v+1)(2en/k)^v members. Dudley's chaining bound then gives (E sup_A |Z_A|²)^{1/2} ≤ C√(vn) and P(sup_A |Z_A| ≥ C(√(vn) + r√n)) ≤ 2e^{−r²}. This proves the variance bound. The tail follows for a ≥ C′√(vn), and for smaller a the right side is at least 1 when c₀ is large. ∎

Every increasing 1-Lipschitz f has this form with all subsets A and c_A = f(1_A) − |A|: the choice A = x gives "≤", and f(x) ≥ f(x ∩ A) ≥ f(1_A) − |A∖x| gives "≥". But then v = n, and the bound is no better than the trivial one.

**Proposition 5 (small support).** Let μ be NA on {0,1}ⁿ, n ≥ 2, with support of size at most e^L, L ≥ 0, and let f be increasing and 1-Lipschitz. Then Var f ≤ C (L + log n)² with an absolute constant C.

*Proof.* Let m be a median, A the set of support points with f ≤ m, λ = L + 3 log n, D ≥ λ an integer, and k = ⌊D/λ⌋. If f(x) ≥ m + D, then x exceeds each a ∈ A in at least D coordinates. The covering bound (`covering_bound`, in Lean) with δ = ½ gives P(f ≥ m + D) ≤ 2^{−k} + k e^L e^{−D/k} ≤ 2^{−k} + n^{−2}, since k ≤ n when D ≤ n. Apply this also to −f(1−x) and the law of 1 − X, which is NA. Integrating 2D · P(|f − m| ≥ D) over D ≤ n gives E(f − m)² ≤ C λ². ∎

Independent fair bits have support of size 2ⁿ, so this does not approach the general question.

## Sources

- R. Pemantle and Y. Peres, *Concentration of Lipschitz functionals of determinantal and other strong Rayleigh measures*, [arXiv:1108.0687](https://arxiv.org/abs/1108.0687).
- K. Garbe and J. Vondrák, *Concentration of Lipschitz functions of negatively dependent variables*, [arXiv:1804.10084](https://arxiv.org/abs/1804.10084).
- J. Borcea, P. Brändén and T. M. Liggett, *Negative dependence and the geometry of polynomials*, J. Amer. Math. Soc. 22 (2009).
- D. Haussler, *Sphere packing numbers for subsets of the Boolean n-cube with bounded Vapnik–Chervonenkis dimension*, J. Combin. Theory Ser. A 69 (1995).
- K. Joag-Dev and F. Proschan, *Negative association of random variables, with applications*, Ann. Statist. 11 (1983).
