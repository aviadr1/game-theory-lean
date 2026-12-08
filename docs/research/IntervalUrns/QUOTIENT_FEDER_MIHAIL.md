# The Quotient-Feder–Mihail Meta-Theorem: Fibered Measures, Categorical Structure, and the Reduction of Multivariate Negative Association

This note accompanies [QuotientFederMihail.lean](QuotientFederMihail.lean), which introduces a
new, explicitly named algebraic/categorical structure — **`QuotientFederMihailClass`** — and proves
that **full multivariate Negative Association** on the complement $M = [N] \setminus R$ of a
conditioned block $R$ (or $k$ conditioned blocks $R_1, \dots, R_k$) reduces cleanly to a **single**
remaining axiom: 1-vs-all stochastic domination ($\mathbf{CNA}_1$).

---

## 1. The Categorical Picture: Why Classical Homogeneity Breaks, and What Replaces It

When a homogeneous Strongly Rayleigh measure $\mu$ of rank $d$ on $\{0, 1\}^{M \sqcup R}$ is
conditioned on a non-Pólya–Schur interval $L \le |T \cap R| \le U$:

1. **Failure of endomorphism closure:** Conditioning on a length-$\ge 3$ interval is *not* a
   Pólya–Schur operator, so the conditioned measure **leaves** the category $\mathbf{SR}$.
2. **Failure of pairwise NC across the boundary:** Our numerical counterexample showed
   $\operatorname{Cov}(X_e, X_f) > 0$ (`+4.77e-02`) when $e \in R$ and $f \in M$, so classical
   Feder–Mihail on the full space $M \sqcup R$ is *false*.
3. **The Quotient Projection Functor $\pi_R$:** Instead of working on $M \sqcup R$, push $\mu$
   forward along the **quotient projection**
   $$\pi_R : \{0, 1\}^{M \sqcup R} \longrightarrow \{0, 1\}^M \times \mathbb{N}, \qquad T \longmapsto \big(T \cap M,\; |T \cap R|\big).$$
   This forgets the internal microstate inside $R$ (where the positive cross-boundary correlations
   live!) while retaining the scalar **quotient charge**
   $$Q_d(\omega) := d - |\omega| = |T \cap R|.$$
   On the base $\{0, 1\}^M$, homogeneity is broken, **but the conservation law survives**:
   $$\sum_{e \in M} X_e + Q_d = d \quad (\text{constant!}).$$

4. **The Fibered / Slice Category Structure:**
   - The coordinate-conditioning maps `condZero e` ($X_e = 0$) and `condOne e` ($X_e = 1$) act as
     **pullback / restriction endofunctors** on measures over $\{0, 1\}^M$ that **commute** with
     arbitrary reweightings $w_R(Q_d)$ of the quotient charge!
   - The **fibration** $p : \{0, 1\}^M \to \mathbb{N}$, $\omega \mapsto Q_d(\omega) = d - |\omega|$,
     decomposes any measure $\mu_0$ into **fibers** $\mu_0^{(r)} := \mu_0(\cdot \mid Q_d = r)$.
   - **Fiber Monotonicity** ($\mu_0^{(r_2)} \preceq_{\mathrm{st}} \mu_0^{(r_1)}$ for $r_1 \le r_2$)
     is a **contravariant functor** from the poset $(\mathbb{N}, \le)$ to the poset of probability
     measures ordered by stochastic dominance $(\mathcal{P}(\{0, 1\}^M), \preceq_{\mathrm{st}})$!
   - Reweighting the base $(\mathbb{N}, \le)$ by **any** nonnegative density $w_R : \mathbb{N} \to \mathbb{R}_{\ge 0}$
     is a **base-change morphism** that preserves the fibers $\mu_0^{(r)}$ unchanged — which is why
     Axiom 3 (`HasQuotientMonotonicity`) holds **unconditionally for EVERY nonnegative weight $w_R$**
     (even non-$\mathrm{PF}_2$)!

---

## 2. Explicit New Structures & Tools Created in [QuotientFederMihail.lean](QuotientFederMihail.lean)

| Structure / Theorem | Role |
| :--- | :--- |
| **`quotientCharge d ω`** | The hidden scalar charge $d - |\omega|$ obeying $\sum_{e \in M} X_e + Q_d = d$. |
| **`HasCNA1 μ`** | **Axiom 2 (1-vs-All Stochastic Domination):** $\operatorname{covB}(\mu, X_e, g) \le 0$ for all $e \in M$ and increasing $g$ on $M \setminus \{e\}$. |
| **`HasQuotientMonotonicity d μ`** | **Axiom 3 (`QM`):** $\operatorname{covB}(\mu, f, Q_d) \le 0$ for all increasing $f$ on $M$. |
| **`QuotientFederMihailClass M d`** | A conditioning-closed class of nonnegative measures on $\{0, 1\}^M$ satisfying `HasCNA1` and `HasQuotientMonotonicity d`. |
| **`law_of_total_cov_bool`** | **Exact division-free ring identity** for the Law of Total Covariance along a binary coordinate: $Z_0 Z_1 \operatorname{covB}(\mu, f, g) = Z(Z_1 \operatorname{covB}(\mu_0, f, g) + Z_0 \operatorname{covB}(\mu_1, f, g)) + \operatorname{covB}(\mu, f, X_e)\operatorname{covB}(\mu, g, X_e)$. |
| **`exists_pos_cov_coord`** | **The Quotient Pigeonhole Lemma:** `HasCNA1` + `QM` $\implies \exists\, e \in A$ with $\operatorname{covB}(\mu, f, X_e) \ge 0$. |
| **`quotient_feder_mihail_full_na`** | **Main Meta-Theorem:** Every measure in a `QuotientFederMihailClass M d` satisfies **full multivariate Negative Association** for all disjoint $A, B \subseteq M$ and all increasing $f, g$. |
| **`quotient_monotonicity_of_fiber_dom`** | **Universal Proof of Axiom 3:** Contravariant fiber domination $\implies$ `HasQuotientMonotonicity d` for **every** nonnegative base-change weight $w_R : \mathbb{N} \to \mathbb{R}_{\ge 0}$ via Chebyshev's sum inequality. |
| **`classical_feder_mihail_of_homog`** | Recovers classical homogeneous Feder–Mihail (1992) as the 3-line degenerate case $Q_d \equiv 0$. |

---

## 3. Cross-Field Connections Exposed by This Structure

1. **Category Theory (Grothendieck Fibrations & Base Change):**
   The map $\omega \mapsto Q_d(\omega)$ acts as a discrete fibration whose fibers $\mu_0^{(r)}$ vary
   contravariantly in $r$. Reweighting by $w_R(Q_d)$ is a base change along the base poset
   $(\mathbb{N}, \le)$ that leaves every fiber intact.
2. **Statistical Physics (Canonical vs. Grand-Canonical Ensembles):**
   Forgetting the microstate of a reservoir $R$ while keeping its particle number $Q_d = |T \cap R|$
   is the exact mathematical passage from a microcanonical ensemble on $M \sqcup R$ to a
   **reservoir-coupled grand-canonical ensemble** on $M$ with chemical-potential / box weight
   $w_R(Q_d)$.
3. **Matroid Theory & Combinatorics (Balanced Matroids & Polymatroid Quotients):**
   Classical Feder–Mihail applies to balanced matroids (where $Q_d \equiv 0$). `QuotientFederMihailClass`
   extends Feder–Mihail to **truncated / box-constrained matroid quotients** where the total rank on
   $M$ fluctuates inside $[d - U, d - L]$.
4. **Reduction of the Remaining Open Problem:**
   Because Axiom 1 (conditioning closure) is immediate and Axiom 3 (`QM`) is now proved universally
   from BBL truncation monotonicity (`quotient_monotonicity_of_fiber_dom`), **proving full $m$-block
   multivariate Negative Association for ALL Strongly Rayleigh measures under arbitrary interval
   reports (and even $k$ simultaneous intervals!) reduces entirely to proving a single base lemma:
   `HasCNA1` ($\nu(\cdot \mid X_e = 1) \preceq_{\mathrm{st}} \nu(\cdot \mid X_e = 0)$ on $[N] \setminus R$).**
