import Mathlib

/-!
# Anthropelos & Kardaras (2017): Coercivity, Properness of $\ell$, Homotopy, and Degree Reduction

This file formalizes the **topological / coercivity / degree half** of global Nash equilibrium
uniqueness for the $n$-agent CARA risk-sharing game of Anthropelos & Kardaras
(2017, *Finance and Stochastics* 21(3):815–865; `arXiv:1412.4208v3`, Propositions 3.5–3.6),
valid for **arbitrary $n \ge 2$** and **arbitrary finite state space $\Omega$**.

## Key Theorems (0 `sorry`, 0 warnings, 0 errors)

1. **`innerDelta` / `normSqDelta` and algebraic properties**: Positive-definite $\delta$-weighted
   inner product $\langle u, v \rangle_\delta = \sum_{i} u_i v_i / \delta_i$ on $\Delta_n$.
2. **`unweighted_inner_prod_neg_counterexample`**: Exact rational counterexample ($n = 3$)
   showing that the naive unweighted inner product $\sum_i z_i F_i(z)$ can be strictly negative
   asymptotically for asymmetric $\delta$, while $\langle z, F(z) \rangle_\delta > 0$.
3. **`alloc_upper_bound`**, **`w_upper_bound`**, **`alloc_abs_bound`**: Uniform pointwise
   bounds $C_i < (n-2)\delta + \delta_i < (n-1)\delta$, $w_i < (n-1)\delta$, $|C_i| < (n-1)\delta$.
4. **`innerDelta_eq_shift_sum`** & **`spread_ge_abs_div_dmax`**: Exact shift identity
   $\langle z, F \rangle_\delta = \sum_i (m - z_i/\delta_i)(-F_i)$ and spread bound
   $m(z) - \mu(z) \ge |z_k| / \delta_{\max}$ on $\Delta_n$.
5. **`prop35_log_ratio`** & **`prop35_w_tail_bound`**: Exact elimination of $M(z)$ from
   Proposition 3.5 and exponential tail decay of $w_i(z)$ when $z_j/\delta_j - z_i/\delta_i$ is large.
6. **`prop35_neg_F_lower_bound`**: Expectation lower bound $-F_i(z) \ge \frac{1}{2}\delta_{-i}$
   for far-below agents under any finite probability measure $q$.
7. **`weighted_coercivity_linear`** & **`weighted_coercivity_pos`**:
   Global linear coercivity $\langle z, F(z) \rangle_\delta \ge \frac{\delta_{\min}^-}{2}(m(z) - \mu(z)) - (n-1)^2 \delta T$
   and strict positivity $\langle z, F(z) \rangle_\delta > 0$ for all large $\|z\|$.
8. **`boundary_separation_bound`**: Uniform lower bound $\|F(z)\|_\infty \ge \frac{1}{2}\delta_{\min}^- > 0$
   outside a compact set (hence $F^{-1}(\overline{B_\varepsilon(0)})$ is compact for $\varepsilon < \frac{1}{2}\delta_{\min}^-$).
9. **`potential_nonneg`**, **`potential_eq_zero_iff`**, and **`potential_linear_growth`**:
   Nonnegativity, zero characterization, and linear coercivity (properness) of the scalar potential
   $\ell(z) = -\sum_i \delta_{-i} \log(1 + F_i(z)/\delta_{-i})$.
10. **`homotopy_innerDelta_pos`** & **`homotopy_ne_zero`**: Non-vanishing of the linear homotopy
    $H(t, z) = (1 - t) z + t F(z)$ on $[0, 1] \times \partial B_R^\delta$.
11. **`card_eq_one_of_index_sum_one`** & **`existsUnique_of_index_sum_one`**:
    Abstract index-count uniqueness step: positive Jacobian sign at every zero plus degree $+1$
    implies a unique Nash equilibrium.

Note: Mathlib v4.36 does not yet include a finite-dimensional smooth Brouwer degree library, so
the two standard theorems of differential topology (homotopy invariance/normalization of Brouwer
degree and the regular-value degree-sum formula) are documented in `PROOF_DEGREE.md` and
interfaced cleanly via `card_eq_one_of_index_sum_one`.
-/

namespace AKN3Degree

section WeightedInner

variable {n : ℕ}

/-- Sum of risk tolerances $\delta = \sum_i \delta_i$. -/
def deltaSum (d : Fin n → ℝ) : ℝ := ∑ i : Fin n, d i

/-- Complementary risk tolerance $\delta_{-i} = \delta - \delta_i$. -/
def deltaMinus (d : Fin n → ℝ) (i : Fin n) : ℝ := deltaSum d - d i

/-- The $\delta$-weighted inner product $\langle u, v \rangle_\delta = \sum_i u_i v_i / \delta_i$. -/
noncomputable def innerDelta (d : Fin n → ℝ) (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i / d i

/-- Squared $\delta$-weighted norm $\|u\|_\delta^2 = \langle u, u \rangle_\delta$. -/
noncomputable def normSqDelta (d : Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  innerDelta d u u

theorem innerDelta_symm (d : Fin n → ℝ) (u v : Fin n → ℝ) :
    innerDelta d u v = innerDelta d v u := by
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem innerDelta_add_right (d : Fin n → ℝ) (u v w : Fin n → ℝ) :
    innerDelta d u (fun i => v i + w i) = innerDelta d u v + innerDelta d u w := by
  simp only [innerDelta, mul_add, add_div, Finset.sum_add_distrib]

theorem innerDelta_smul_right (d : Fin n → ℝ) (u v : Fin n → ℝ) (c : ℝ) :
    innerDelta d u (fun i => c * v i) = c * innerDelta d u v := by
  simp only [innerDelta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem normSqDelta_nonneg (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (u : Fin n → ℝ) :
    0 ≤ normSqDelta d u := by
  change 0 ≤ ∑ i : Fin n, u i * u i / d i
  exact Finset.sum_nonneg fun i _ => div_nonneg (mul_self_nonneg (u i)) (le_of_lt (hd i))

theorem normSqDelta_pos_of_ne_zero (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (u : Fin n → ℝ) (hu : u ≠ 0) :
    0 < normSqDelta d u := by
  have hex : ∃ i : Fin n, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  change 0 < ∑ i : Fin n, u i * u i / d i
  exact Finset.sum_pos' (fun i _ => div_nonneg (mul_self_nonneg (u i)) (le_of_lt (hd i)))
    ⟨i₀, Finset.mem_univ i₀, div_pos (mul_self_pos.mpr hi₀) (hd i₀)⟩

theorem normSqDelta_eq_zero_iff (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (u : Fin n → ℝ) :
    normSqDelta d u = 0 ↔ u = 0 := by
  constructor
  · intro h
    by_contra hu
    exact ne_of_gt (normSqDelta_pos_of_ne_zero d hd u hu) h
  · intro h
    subst h
    simp [normSqDelta, innerDelta]

/-- Exact shift identity on $\Delta_n$: if $\sum_i F_i = 0$, then for every $m \in \mathbb{R}$,
    $$\langle z, F \rangle_\delta = \sum_{i} \left(m - \frac{z_i}{\delta_i}\right)(-F_i).$$ -/
theorem innerDelta_eq_shift_sum (d z F : Fin n → ℝ) (hFsum : ∑ i : Fin n, F i = 0) (m : ℝ) :
    innerDelta d z F = ∑ i : Fin n, (m - z i / d i) * (-F i) := by
  have hterm : ∀ i : Fin n, (m - z i / d i) * (-F i) = z i * F i / d i - m * F i := by
    intro i; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hFsum, mul_zero, sub_zero, innerDelta]

/-- Spread lower bound on $\Delta_n$: for any $z \in \Delta_n$ and any $k \in \mathrm{Fin}\ n$,
    if $i_{\max}$ maximizes and $i_{\min}$ minimizes $z_i / \delta_i$, then
    $$\frac{z_{i_{\max}}}{\delta_{i_{\max}}} - \frac{z_{i_{\min}}}{\delta_{i_{\min}}} \ge \frac{|z_k|}{\delta_{\max}}.$$ -/
theorem spread_ge_abs_div_dmax (d z : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (hzsum : ∑ i : Fin n, z i = 0)
    (dmax : ℝ) (hdmax : ∀ i, d i ≤ dmax)
    (imax imin : Fin n)
    (hmax : ∀ i, z i / d i ≤ z imax / d imax)
    (hmin : ∀ i, z imin / d imin ≤ z i / d i)
    (k : Fin n) :
    |z k| / dmax ≤ z imax / d imax - z imin / d imin := by
  by_cases hzk : 0 ≤ z k
  · have hex_nonpos : ∃ j : Fin n, z j ≤ 0 := by
      by_contra h
      push Not at h
      have hpos : 0 < ∑ i : Fin n, z i :=
        Finset.sum_pos (fun i _ => h i) ⟨k, Finset.mem_univ k⟩
      linarith
    obtain ⟨j, hj⟩ := hex_nonpos
    have h1 : |z k| / dmax ≤ z k / d k := by
      rw [abs_of_nonneg hzk]
      exact div_le_div_of_nonneg_left hzk (hd k) (hdmax k)
    have h2 : z k / d k ≤ z imax / d imax := hmax k
    have h3 : z imin / d imin ≤ z j / d j := hmin j
    have h4 : z j / d j ≤ 0 := div_nonpos_of_nonpos_of_nonneg hj (le_of_lt (hd j))
    linarith
  · push Not at hzk
    have hex_nonneg : ∃ j : Fin n, 0 ≤ z j := by
      by_contra h
      push Not at h
      have hneg : ∑ i : Fin n, z i < 0 :=
        Finset.sum_neg (fun i _ => h i) ⟨k, Finset.mem_univ k⟩
      linarith
    obtain ⟨j, hj⟩ := hex_nonneg
    have h1 : |z k| / dmax ≤ (-z k) / d k := by
      rw [abs_of_neg hzk]
      exact div_le_div_of_nonneg_left (by linarith) (hd k) (hdmax k)
    have h2 : z imin / d imin ≤ z k / d k := hmin k
    have h3 : 0 ≤ z j / d j := div_nonneg hj (le_of_lt (hd j))
    have h4 : z j / d j ≤ z imax / d imax := hmax j
    have hneg_eq : (-z k) / d k = -(z k / d k) := neg_div (d k) (z k)
    linarith

end WeightedInner

section Counterexample

/-- Exact rational counterexample ($n = 3$) demonstrating that the unweighted inner product
    $\sum_i z_i F_i$ can be strictly negative asymptotically for asymmetric risk tolerances $\delta$,
    whereas the $\delta$-weighted inner product $\langle z, F \rangle_\delta$ is strictly positive. -/
theorem unweighted_inner_prod_neg_counterexample :
    let d : Fin 3 → ℝ := ![1 / 100, 9 / 100, 90 / 100]
    let z : Fin 3 → ℝ := ![101 / 10000, 9 / 100, -1001 / 10000]
    let F : Fin 3 → ℝ := ![101 / 100, -91 / 100, -10 / 100]
    (∀ i, 0 < d i) ∧
    (deltaSum d = 1) ∧
    (∑ i : Fin 3, z i = 0) ∧
    (∑ i : Fin 3, F i = 0) ∧
    (∑ i : Fin 3, z i * F i < 0) ∧
    (0 < innerDelta d z F) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · simp [deltaSum, Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · simp [innerDelta, Fin.sum_univ_three]; norm_num

end Counterexample

section AllocationBounds

variable {n : ℕ}

/-- Every complementary risk tolerance $\delta_{-i}$ is strictly positive for $n \ge 2$. -/
theorem deltaMinus_pos (d : Fin n → ℝ) (hn : 2 ≤ n) (hd : ∀ i, 0 < d i) (i : Fin n) :
    0 < deltaMinus d i := by
  have hcard : 1 < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]; omega
  obtain ⟨j, _, hji⟩ := Finset.exists_mem_ne hcard i
  have hsub : deltaMinus d i = ∑ k ∈ Finset.univ.erase i, d k := by
    dsimp only [deltaMinus, deltaSum]
    linarith [Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)]
  rw [hsub]
  exact Finset.sum_pos (fun k _ => hd k) ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩

/-- Exact upper bound $C_i < (n - 2)\delta + \delta_i$ from $C_j > -\delta_{-j}$ and $\sum_j C_j = 0$. -/
theorem alloc_upper_bound_sharp (d C : Fin n → ℝ)
    (hlow : ∀ j, -deltaMinus d j < C j)
    (hsum : ∑ j : Fin n, C j = 0)
    (hn : 2 ≤ n) (i : Fin n) :
    C i < (n - 2 : ℝ) * deltaSum d + d i := by
  have hCi : C i = ∑ j ∈ Finset.univ.erase i, (-C j) := by
    rw [Finset.sum_neg_distrib]
    linarith [Finset.add_sum_erase Finset.univ C (Finset.mem_univ i)]
  have hne : (Finset.univ.erase i).Nonempty := by
    have hcard : 1 < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_fin]; omega
    obtain ⟨j, _, hji⟩ := Finset.exists_mem_ne hcard i
    exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
  have hlt : ∑ j ∈ Finset.univ.erase i, (-C j) <
      ∑ j ∈ Finset.univ.erase i, deltaMinus d j :=
    Finset.sum_lt_sum_of_nonempty hne (fun j _ => by linarith [hlow j])
  have hrhs : ∑ j ∈ Finset.univ.erase i, deltaMinus d j =
      (n - 2 : ℝ) * deltaSum d + d i := by
    have h1 : ∑ j ∈ Finset.univ.erase i, deltaMinus d j =
        (∑ j ∈ Finset.univ.erase i, deltaSum d) - ∑ j ∈ Finset.univ.erase i, d j := by
      simp [deltaMinus, Finset.sum_sub_distrib]
    have h2 : ∑ j ∈ Finset.univ.erase i, d j = deltaSum d - d i := by
      dsimp only [deltaSum]
      linarith [Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)]
    have h3 : (Finset.univ.erase i).card = n - 1 := by
      simp [Finset.card_erase_of_mem]
    rw [h1, Finset.sum_const, nsmul_eq_mul, h3, h2]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast]
    ring
  linarith

/-- Uniform upper bound $w_i = C_i + \delta_{-i} < (n - 1)\delta$. -/
theorem w_upper_bound (d C : Fin n → ℝ)
    (hlow : ∀ j, -deltaMinus d j < C j)
    (hsum : ∑ j : Fin n, C j = 0)
    (hn : 2 ≤ n) (i : Fin n) :
    C i + deltaMinus d i < (n - 1 : ℝ) * deltaSum d := by
  have h := alloc_upper_bound_sharp d C hlow hsum hn i
  dsimp only [deltaMinus] at *
  linarith

/-- Uniform upper bound $C_i < (n - 1)\delta$. -/
theorem alloc_upper_bound (d C : Fin n → ℝ)
    (hd : ∀ j, 0 < d j)
    (hlow : ∀ j, -deltaMinus d j < C j)
    (hsum : ∑ j : Fin n, C j = 0)
    (hn : 2 ≤ n) (i : Fin n) :
    C i < (n - 1 : ℝ) * deltaSum d := by
  have h := w_upper_bound d C hlow hsum hn i
  have hdm : 0 < deltaMinus d i := deltaMinus_pos d hn hd i
  linarith

/-- Uniform absolute bound $|C_i| < (n - 1)\delta$. -/
theorem alloc_abs_bound (d C : Fin n → ℝ)
    (hd : ∀ j, 0 < d j)
    (hlow : ∀ j, -deltaMinus d j < C j)
    (hsum : ∑ j : Fin n, C j = 0)
    (hn : 2 ≤ n) (i : Fin n) :
    |C i| < (n - 1 : ℝ) * deltaSum d := by
  rw [abs_lt]
  refine ⟨?_, alloc_upper_bound d C hd hlow hsum hn i⟩
  have hdm_lt : deltaMinus d i < deltaSum d := by
    dsimp only [deltaMinus]; linarith [hd i]
  have hn1 : (1 : ℝ) ≤ (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hds_pos : 0 < deltaSum d :=
    Finset.sum_pos (fun k _ => hd k) ⟨i, Finset.mem_univ i⟩
  have : deltaSum d ≤ (n - 1 : ℝ) * deltaSum d := by nlinarith
  linarith [hlow i]

end AllocationBounds

section Prop35Coercivity

variable {n : ℕ}

/-- Exact elimination of the common term $M(z)$ from Proposition 3.5:
    $$\log\!\left(\frac{w_j / \delta_{-j}}{w_i / \delta_{-i}}\right) =
      \left(\frac{z_j}{\delta_j} - \frac{z_i}{\delta_i}\right) - \frac{C_j - C_j^*}{\delta_j} + \frac{C_i - C_i^*}{\delta_i}.$$ -/
theorem prop35_log_ratio (d z C Cstar : Fin n → ℝ) (M : ℝ)
    (hd : ∀ k, 0 < d k) (hn : 2 ≤ n)
    (hlow : ∀ k, -deltaMinus d k < C k)
    (heq : ∀ k, C k + d k * Real.log ((C k + deltaMinus d k) / deltaMinus d k) =
      z k + Cstar k + d k * M)
    (i j : Fin n) :
    Real.log (((C j + deltaMinus d j) / deltaMinus d j) /
              ((C i + deltaMinus d i) / deltaMinus d i)) =
    (z j / d j - z i / d i) - (C j - Cstar j) / d j + (C i - Cstar i) / d i := by
  have hwi : 0 < C i + deltaMinus d i := by linarith [hlow i]
  have hwj : 0 < C j + deltaMinus d j := by linarith [hlow j]
  have hdmi : 0 < deltaMinus d i := deltaMinus_pos d hn hd i
  have hdmj : 0 < deltaMinus d j := deltaMinus_pos d hn hd j
  have hdi : 0 < d i := hd i
  have hdj : 0 < d j := hd j
  have hlogi : Real.log ((C i + deltaMinus d i) / deltaMinus d i) =
      z i / d i - (C i - Cstar i) / d i + M := by
    have hi := heq i
    field_simp [ne_of_gt hdi] at hi ⊢
    linarith
  have hlogj : Real.log ((C j + deltaMinus d j) / deltaMinus d j) =
      z j / d j - (C j - Cstar j) / d j + M := by
    have hj := heq j
    field_simp [ne_of_gt hdj] at hj ⊢
    linarith
  rw [Real.log_div (ne_of_gt (div_pos hwj hdmj)) (ne_of_gt (div_pos hwi hdmi)), hlogj, hlogi]
  ring

/-- Exact exponential tail decay for $w_i = C_i + \delta_{-i}$ under Proposition 3.5 with bounded $C^*$:
    $$w_i \le \delta_{-i} \cdot \frac{(n - 1)\delta}{\delta_{-j}} \cdot
      \exp\!\left(B - \left(\frac{z_j}{\delta_j} - \frac{z_i}{\delta_i}\right)\right).$$ -/
theorem prop35_w_tail_bound (d z C Cstar : Fin n → ℝ) (M Mstar dmin : ℝ)
    (hd : ∀ k, 0 < d k) (hn : 2 ≤ n)
    (hdmin_pos : 0 < dmin) (hdmin : ∀ k, dmin ≤ d k)
    (hlow : ∀ k, -deltaMinus d k < C k)
    (hsum : ∑ k : Fin n, C k = 0)
    (hCstar : ∀ k, |Cstar k| ≤ Mstar)
    (heq : ∀ k, C k + d k * Real.log ((C k + deltaMinus d k) / deltaMinus d k) =
      z k + Cstar k + d k * M)
    (i j : Fin n) :
    let B := 2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin
    C i + deltaMinus d i ≤
      deltaMinus d i * (((n - 1 : ℝ) * deltaSum d) / deltaMinus d j) *
        Real.exp (B - (z j / d j - z i / d i)) := by
  dsimp only
  set B := 2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin
  have hwi : 0 < C i + deltaMinus d i := by linarith [hlow i]
  have hwj : 0 < C j + deltaMinus d j := by linarith [hlow j]
  have hdmi : 0 < deltaMinus d i := deltaMinus_pos d hn hd i
  have hdmj : 0 < deltaMinus d j := deltaMinus_pos d hn hd j
  have hlr := prop35_log_ratio d z C Cstar M hd hn hlow heq i j
  have hCj := alloc_abs_bound d C hd hlow hsum hn j
  have hCi := alloc_abs_bound d C hd hlow hsum hn i
  have herr_j : (C j - Cstar j) / d j ≤ ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin := by
    have hnum : C j - Cstar j ≤ (n - 1 : ℝ) * deltaSum d + Mstar := by
      have h1 := (abs_lt.mp hCj).2
      have h2 := (abs_le.mp (hCstar j)).1
      linarith
    have hMnn : 0 ≤ (n - 1 : ℝ) * deltaSum d + Mstar := by
      have h1 : 0 ≤ |Cstar j| := abs_nonneg _
      have h2 : 0 ≤ Mstar := le_trans h1 (hCstar j)
      have h3 : 0 ≤ |C j| := abs_nonneg _
      linarith [(abs_lt.mp hCj).2]
    exact (div_le_div_of_nonneg_right hnum (le_of_lt (hd j))).trans
      (div_le_div_of_nonneg_left hMnn hdmin_pos (hdmin j))
  have herr_i : -(C i - Cstar i) / d i ≤ ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin := by
    have hnum : -(C i - Cstar i) ≤ (n - 1 : ℝ) * deltaSum d + Mstar := by
      have h1 := (abs_lt.mp hCi).1
      have h2 := (abs_le.mp (hCstar i)).2
      linarith
    have hMnn : 0 ≤ (n - 1 : ℝ) * deltaSum d + Mstar := by
      have h1 : 0 ≤ |Cstar i| := abs_nonneg _
      have h2 : 0 ≤ Mstar := le_trans h1 (hCstar i)
      have h3 : 0 ≤ |C i| := abs_nonneg _
      linarith [(abs_lt.mp hCi).2]
    exact (div_le_div_of_nonneg_right hnum (le_of_lt (hd i))).trans
      (div_le_div_of_nonneg_left hMnn hdmin_pos (hdmin i))
  have hlog_lb : (z j / d j - z i / d i) - B ≤
      Real.log (((C j + deltaMinus d j) / deltaMinus d j) /
                ((C i + deltaMinus d i) / deltaMinus d i)) := by
    rw [hlr]
    have hB : B = ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin +
        ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin := by
      dsimp only [B]; ring
    linarith [herr_j, herr_i, neg_div (d i) (C i - Cstar i)]
  have hexp_lb : Real.exp ((z j / d j - z i / d i) - B) ≤
      ((C j + deltaMinus d j) / deltaMinus d j) /
      ((C i + deltaMinus d i) / deltaMinus d i) := by
    have hpos_ratio : 0 < ((C j + deltaMinus d j) / deltaMinus d j) /
        ((C i + deltaMinus d i) / deltaMinus d i) :=
      div_pos (div_pos hwj hdmj) (div_pos hwi hdmi)
    calc Real.exp ((z j / d j - z i / d i) - B)
      _ ≤ Real.exp (Real.log (((C j + deltaMinus d j) / deltaMinus d j) /
            ((C i + deltaMinus d i) / deltaMinus d i))) := Real.exp_le_exp.mpr hlog_lb
      _ = ((C j + deltaMinus d j) / deltaMinus d j) /
          ((C i + deltaMinus d i) / deltaMinus d i) := Real.exp_log hpos_ratio
  have hmul : (C i + deltaMinus d i) / deltaMinus d i *
      Real.exp ((z j / d j - z i / d i) - B) ≤
      (C j + deltaMinus d j) / deltaMinus d j := by
    have hpos_i : 0 < (C i + deltaMinus d i) / deltaMinus d i := div_pos hwi hdmi
    have := mul_le_mul_of_nonneg_left hexp_lb (le_of_lt hpos_i)
    rwa [mul_div_cancel₀ _ (ne_of_gt hpos_i)] at this
  have hstep : (C i + deltaMinus d i) / deltaMinus d i ≤
      ((C j + deltaMinus d j) / deltaMinus d j) *
        Real.exp (B - (z j / d j - z i / d i)) := by
    have hpos_e : 0 < Real.exp ((z j / d j - z i / d i) - B) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos (B - (z j / d j - z i / d i))))
    rw [mul_assoc, ← Real.exp_add] at this
    have hzero : (z j / d j - z i / d i) - B + (B - (z j / d j - z i / d i)) = 0 := by ring
    rwa [hzero, Real.exp_zero, mul_one] at this
  have hwj_ub : (C j + deltaMinus d j) / deltaMinus d j ≤
      ((n - 1 : ℝ) * deltaSum d) / deltaMinus d j :=
    div_le_div_of_nonneg_right (le_of_lt (w_upper_bound d C hlow hsum hn j)) (le_of_lt hdmj)
  have hfinal := hstep.trans (mul_le_mul_of_nonneg_right hwj_ub (le_of_lt (Real.exp_pos _)))
  calc C i + deltaMinus d i
    _ = deltaMinus d i * ((C i + deltaMinus d i) / deltaMinus d i) := by
        field_simp [ne_of_gt hdmi]
    _ ≤ deltaMinus d i * (((n - 1 : ℝ) * deltaSum d) / deltaMinus d j *
          Real.exp (B - (z j / d j - z i / d i))) :=
        mul_le_mul_of_nonneg_left hfinal (le_of_lt hdmi)
    _ = deltaMinus d i * (((n - 1 : ℝ) * deltaSum d) / deltaMinus d j) *
          Real.exp (B - (z j / d j - z i / d i)) := by ring

/-- **Main Coercivity Theorem (General $n \ge 2$, Arbitrary Finite $\Omega$):**
    For any $z \in \Delta_n$ and corresponding equilibrium allocation $(C_i(\omega))$ solving
    Proposition 3.5 with any finite probability measure $q$, if $m(z) - \mu(z) > T$ where $T$
    satisfies $\frac{(n-1)\delta}{\delta_{\min}^-} e^{B - T} \le \frac{1}{2}$, then
    $$\langle z, F(z) \rangle_\delta \ge \frac{\delta_{\min}^-}{2}\bigl(m(z) - \mu(z)\bigr) - (n - 1)^2 \delta T.$$ -/
theorem weighted_coercivity_linear {Ω : Type*} [Fintype Ω]
    (d z : Fin n → ℝ) (q : Ω → ℝ) (C Cstar : Fin n → Ω → ℝ) (M : Ω → ℝ)
    (Mstar dmin dmmin T : ℝ)
    (hn : 2 ≤ n) (hd : ∀ k, 0 < d k)
    (hdmin_pos : 0 < dmin) (hdmin : ∀ k, dmin ≤ d k)
    (hdmmin_pos : 0 < dmmin) (hdmmin : ∀ k, dmmin ≤ deltaMinus d k)
    (hq_nn : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω : Ω, q ω = 1)
    (hlow : ∀ k ω, -deltaMinus d k < C k ω)
    (hCsum : ∀ ω, ∑ k : Fin n, C k ω = 0)
    (hCstar : ∀ k ω, |Cstar k ω| ≤ Mstar)
    (heq : ∀ k ω, C k ω + d k * Real.log ((C k ω + deltaMinus d k) / deltaMinus d k) =
      z k + Cstar k ω + d k * M ω)
    (hT_nn : 0 ≤ T)
    (hT : ((n - 1 : ℝ) * deltaSum d / dmmin) *
        Real.exp (2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin - T) ≤ 1 / 2)
    (imax imin : Fin n)
    (hmax : ∀ k, z k / d k ≤ z imax / d imax)
    (hspread : T < z imax / d imax - z imin / d imin) :
    let F : Fin n → ℝ := fun k => ∑ ω : Ω, q ω * C k ω
    dmmin / 2 * (z imax / d imax - z imin / d imin) - (n - 1 : ℝ) ^ 2 * deltaSum d * T ≤
      innerDelta d z F := by
  dsimp only
  set F : Fin n → ℝ := fun k => ∑ ω : Ω, q ω * C k ω
  set m : ℝ := z imax / d imax
  set μ : ℝ := z imin / d imin
  set B : ℝ := 2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin
  have hFsum : ∑ k : Fin n, F k = 0 := by
    dsimp only [F]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ω _ => ?_
    rw [← Finset.mul_sum, hCsum ω, mul_zero]
  rw [innerDelta_eq_shift_sum d z F hFsum m]
  have hF_ub : ∀ k : Fin n, F k ≤ (n - 1 : ℝ) * deltaSum d := by
    intro k
    calc F k = ∑ ω : Ω, q ω * C k ω := rfl
      _ ≤ ∑ ω : Ω, q ω * ((n - 1 : ℝ) * deltaSum d) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (le_of_lt (alloc_upper_bound d (fun j => C j ω) hd
              (fun j => hlow j ω) (hCsum ω) hn k)) (hq_nn ω)
      _ = (∑ ω : Ω, q ω) * ((n - 1 : ℝ) * deltaSum d) := by rw [← Finset.sum_mul]
      _ = (n - 1 : ℝ) * deltaSum d := by rw [hqsum, one_mul]
  have hF_bot : ∀ k : Fin n, T < m - z k / d k → deltaMinus d k / 2 ≤ -F k := by
    intro k hk
    have hpt : ∀ ω : Ω, deltaMinus d k / 2 ≤ -C k ω := by
      intro ω
      have hw := prop35_w_tail_bound d z (fun j => C j ω) (fun j => Cstar j ω) (M ω) Mstar dmin
        hd hn hdmin_pos hdmin (fun j => hlow j ω) (hCsum ω) (fun j => hCstar j ω)
        (fun j => heq j ω) k imax
      dsimp only at hw
      have hratio : ((n - 1 : ℝ) * deltaSum d) / deltaMinus d imax ≤
          ((n - 1 : ℝ) * deltaSum d) / dmmin := by
        have hnum_nn : 0 ≤ (n - 1 : ℝ) * deltaSum d := by
          have h1 : 0 ≤ (n - 1 : ℝ) := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            linarith
          have h2 : 0 ≤ deltaSum d :=
            le_of_lt (Finset.sum_pos (fun j _ => hd j) ⟨k, Finset.mem_univ k⟩)
          exact mul_nonneg h1 h2
        exact div_le_div_of_nonneg_left hnum_nn hdmmin_pos (hdmmin imax)
      have hexp : Real.exp (B - (z imax / d imax - z k / d k)) ≤ Real.exp (B - T) :=
        Real.exp_le_exp.mpr (by linarith)
      have hw_half : C k ω + deltaMinus d k ≤ deltaMinus d k / 2 := by
        have hdmk_nn : 0 ≤ deltaMinus d k := le_of_lt (deltaMinus_pos d hn hd k)
        calc C k ω + deltaMinus d k
          _ ≤ deltaMinus d k * (((n - 1 : ℝ) * deltaSum d) / deltaMinus d imax) *
                Real.exp (B - (z imax / d imax - z k / d k)) := hw
          _ ≤ deltaMinus d k * (((n - 1 : ℝ) * deltaSum d) / dmmin) * Real.exp (B - T) := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hratio hexp (le_of_lt (Real.exp_pos _))
                  (div_nonneg (by
                    have h1 : 0 ≤ (n - 1 : ℝ) := by
                      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
                      linarith
                    exact mul_nonneg h1 (le_of_lt (Finset.sum_pos (fun j _ => hd j)
                      ⟨k, Finset.mem_univ k⟩))) (le_of_lt hdmmin_pos)))
                hdmk_nn
          _ = deltaMinus d k * (((n - 1 : ℝ) * deltaSum d / dmmin) * Real.exp (B - T)) := by ring
          _ ≤ deltaMinus d k * (1 / 2) := mul_le_mul_of_nonneg_left hT hdmk_nn
          _ = deltaMinus d k / 2 := by ring
      linarith
    calc deltaMinus d k / 2
      _ = (∑ ω : Ω, q ω) * (deltaMinus d k / 2) := by rw [hqsum, one_mul]
      _ = ∑ ω : Ω, q ω * (deltaMinus d k / 2) := by rw [Finset.sum_mul]
      _ ≤ ∑ ω : Ω, q ω * (-C k ω) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hq_nn ω)
      _ = -F k := by simp [F, Finset.sum_neg_distrib]
  have hterm_lb : ∀ k : Fin n,
      (if k = imin then dmmin / 2 * (m - μ) else -((n - 1 : ℝ) * deltaSum d * T)) ≤
      (m - z k / d k) * (-F k) := by
    intro k
    have hak_nn : 0 ≤ m - z k / d k := by linarith [hmax k]
    by_cases hk_eq : k = imin
    · rw [hk_eq]
      simp only [↓reduceIte]
      have hbot := hF_bot imin hspread
      have hdm : dmmin / 2 ≤ -F imin := by linarith [hdmmin imin]
      calc dmmin / 2 * (m - μ)
        _ = (m - μ) * (dmmin / 2) := by ring
        _ ≤ (m - μ) * (-F imin) := mul_le_mul_of_nonneg_left hdm (by linarith [hmax imin])
    · simp only [hk_eq, ↓reduceIte]
      by_cases hbot_k : T < m - z k / d k
      · have hfk := hF_bot k hbot_k
        have hdm_nn : 0 ≤ -F k := by linarith [deltaMinus_pos d hn hd k]
        have hpos_term : 0 ≤ (m - z k / d k) * (-F k) := mul_nonneg hak_nn hdm_nn
        have hds_nn : 0 ≤ deltaSum d :=
          le_of_lt (Finset.sum_pos (fun j _ => hd j) ⟨k, Finset.mem_univ k⟩)
        have hn1_nn : 0 ≤ (n - 1 : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          linarith
        linarith [mul_nonneg (mul_nonneg hn1_nn hds_nn) hT_nn]
      · push Not at hbot_k
        have hfk_lb : -((n - 1 : ℝ) * deltaSum d) ≤ -F k := by linarith [hF_ub k]
        have hds_nn : 0 ≤ deltaSum d :=
          le_of_lt (Finset.sum_pos (fun j _ => hd j) ⟨k, Finset.mem_univ k⟩)
        have hn1_nn : 0 ≤ (n - 1 : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          linarith
        have hprod_nn : 0 ≤ (n - 1 : ℝ) * deltaSum d := mul_nonneg hn1_nn hds_nn
        calc -((n - 1 : ℝ) * deltaSum d * T)
          _ = T * (-((n - 1 : ℝ) * deltaSum d)) := by ring
          _ ≤ (m - z k / d k) * (-((n - 1 : ℝ) * deltaSum d)) :=
              mul_le_mul_of_nonpos_right hbot_k (by linarith)
          _ ≤ (m - z k / d k) * (-F k) := mul_le_mul_of_nonneg_left hfk_lb hak_nn
  have hsum_lb := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm_lb k
  have hlhs_eq :
      ∑ k : Fin n, (if k = imin then dmmin / 2 * (m - μ) else -((n - 1 : ℝ) * deltaSum d * T)) =
      dmmin / 2 * (m - μ) - (n - 1 : ℝ) ^ 2 * deltaSum d * T := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ imin)]
    simp only [↓reduceIte]
    have hrest : ∑ k ∈ Finset.univ.erase imin,
        (if k = imin then dmmin / 2 * (m - μ) else -((n - 1 : ℝ) * deltaSum d * T)) =
        ∑ _k ∈ Finset.univ.erase imin, -((n - 1 : ℝ) * deltaSum d * T) :=
      Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
    rw [hrest, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.erase imin).card = n - 1 := by
      simp [Finset.card_erase_of_mem]
    rw [hcard]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast]
    ring
  rw [hlhs_eq] at hsum_lb
  exact hsum_lb

/-- Strict positivity $\langle z, F(z) \rangle_\delta > 0$ once the spread $m(z) - \mu(z)$
    exceeds $\max(T,\; 2(n-1)^2 \delta T / \delta_{\min}^-)$. -/
theorem weighted_coercivity_pos {Ω : Type*} [Fintype Ω]
    (d z : Fin n → ℝ) (q : Ω → ℝ) (C Cstar : Fin n → Ω → ℝ) (M : Ω → ℝ)
    (Mstar dmin dmmin T : ℝ)
    (hn : 2 ≤ n) (hd : ∀ k, 0 < d k)
    (hdmin_pos : 0 < dmin) (hdmin : ∀ k, dmin ≤ d k)
    (hdmmin_pos : 0 < dmmin) (hdmmin : ∀ k, dmmin ≤ deltaMinus d k)
    (hq_nn : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω : Ω, q ω = 1)
    (hlow : ∀ k ω, -deltaMinus d k < C k ω)
    (hCsum : ∀ ω, ∑ k : Fin n, C k ω = 0)
    (hCstar : ∀ k ω, |Cstar k ω| ≤ Mstar)
    (heq : ∀ k ω, C k ω + d k * Real.log ((C k ω + deltaMinus d k) / deltaMinus d k) =
      z k + Cstar k ω + d k * M ω)
    (hT_nn : 0 ≤ T)
    (hT : ((n - 1 : ℝ) * deltaSum d / dmmin) *
        Real.exp (2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin - T) ≤ 1 / 2)
    (imax imin : Fin n)
    (hmax : ∀ k, z k / d k ≤ z imax / d imax)
    (hspread_T : T < z imax / d imax - z imin / d imin)
    (hspread_R : 2 * (n - 1 : ℝ) ^ 2 * deltaSum d * T / dmmin <
      z imax / d imax - z imin / d imin) :
    0 < innerDelta d z (fun k => ∑ ω : Ω, q ω * C k ω) := by
  have hlin := weighted_coercivity_linear d z q C Cstar M Mstar dmin dmmin T
    hn hd hdmin_pos hdmin hdmmin_pos hdmmin hq_nn hqsum hlow hCsum hCstar heq
    hT_nn hT imax imin hmax hspread_T
  dsimp only at hlin
  have hpos : 0 < dmmin / 2 * (z imax / d imax - z imin / d imin) -
      (n - 1 : ℝ) ^ 2 * deltaSum d * T := by
    have hmul := (div_lt_iff₀ hdmmin_pos).mp hspread_R
    linarith
  linarith

/-- **Uniform Boundary Separation:** For any $z \in \Delta_n$ with spread $m(z) - \mu(z) > T$,
    some agent satisfies $|F_i(z)| \ge \delta_{\min}^- / 2 > 0$.
    Hence $F^{-1}(\overline{B_\varepsilon(0)})$ is bounded (compact) for $\varepsilon < \delta_{\min}^- / 2$. -/
theorem boundary_separation_bound {Ω : Type*} [Fintype Ω]
    (d z : Fin n → ℝ) (q : Ω → ℝ) (C Cstar : Fin n → Ω → ℝ) (M : Ω → ℝ)
    (Mstar dmin dmmin T : ℝ)
    (hn : 2 ≤ n) (hd : ∀ k, 0 < d k)
    (hdmin_pos : 0 < dmin) (hdmin : ∀ k, dmin ≤ d k)
    (hdmmin_pos : 0 < dmmin) (hdmmin : ∀ k, dmmin ≤ deltaMinus d k)
    (hq_nn : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω : Ω, q ω = 1)
    (hlow : ∀ k ω, -deltaMinus d k < C k ω)
    (hCsum : ∀ ω, ∑ k : Fin n, C k ω = 0)
    (hCstar : ∀ k ω, |Cstar k ω| ≤ Mstar)
    (heq : ∀ k ω, C k ω + d k * Real.log ((C k ω + deltaMinus d k) / deltaMinus d k) =
      z k + Cstar k ω + d k * M ω)
    (hT : ((n - 1 : ℝ) * deltaSum d / dmmin) *
        Real.exp (2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin - T) ≤ 1 / 2)
    (imax imin : Fin n)
    (hspread : T < z imax / d imax - z imin / d imin) :
    dmmin / 2 ≤ |∑ ω : Ω, q ω * C imin ω| := by
  have hpt : ∀ ω : Ω, deltaMinus d imin / 2 ≤ -C imin ω := by
    intro ω
    have hw := prop35_w_tail_bound d z (fun j => C j ω) (fun j => Cstar j ω) (M ω) Mstar dmin
      hd hn hdmin_pos hdmin (fun j => hlow j ω) (hCsum ω) (fun j => hCstar j ω)
      (fun j => heq j ω) imin imax
    dsimp only at hw
    have hnum_nn : 0 ≤ (n - 1 : ℝ) * deltaSum d := by
      have h1 : 0 ≤ (n - 1 : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      exact mul_nonneg h1 (le_of_lt (Finset.sum_pos (fun j _ => hd j) ⟨imin, Finset.mem_univ imin⟩))
    have hratio : ((n - 1 : ℝ) * deltaSum d) / deltaMinus d imax ≤
        ((n - 1 : ℝ) * deltaSum d) / dmmin :=
      div_le_div_of_nonneg_left hnum_nn hdmmin_pos (hdmmin imax)
    have hexp : Real.exp (2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin -
          (z imax / d imax - z imin / d imin)) ≤
        Real.exp (2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin - T) :=
      Real.exp_le_exp.mpr (by linarith)
    have hdmk_nn : 0 ≤ deltaMinus d imin := le_of_lt (deltaMinus_pos d hn hd imin)
    have hw_half : C imin ω + deltaMinus d imin ≤ deltaMinus d imin / 2 := by
      calc C imin ω + deltaMinus d imin
        _ ≤ deltaMinus d imin * (((n - 1 : ℝ) * deltaSum d) / deltaMinus d imax) *
              Real.exp (2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin -
                (z imax / d imax - z imin / d imin)) := hw
        _ ≤ deltaMinus d imin * (((n - 1 : ℝ) * deltaSum d) / dmmin) *
              Real.exp (2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin - T) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hratio hexp (le_of_lt (Real.exp_pos _))
                (div_nonneg hnum_nn (le_of_lt hdmmin_pos))) hdmk_nn
        _ = deltaMinus d imin * (((n - 1 : ℝ) * deltaSum d / dmmin) *
              Real.exp (2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin - T)) := by ring
        _ ≤ deltaMinus d imin * (1 / 2) := mul_le_mul_of_nonneg_left hT hdmk_nn
        _ = deltaMinus d imin / 2 := by ring
    linarith
  have hneg : dmmin / 2 ≤ -(∑ ω : Ω, q ω * C imin ω) := by
    calc dmmin / 2
      _ ≤ deltaMinus d imin / 2 := by linarith [hdmmin imin]
      _ = (∑ ω : Ω, q ω) * (deltaMinus d imin / 2) := by rw [hqsum, one_mul]
      _ = ∑ ω : Ω, q ω * (deltaMinus d imin / 2) := by rw [Finset.sum_mul]
      _ ≤ ∑ ω : Ω, q ω * (-C imin ω) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hq_nn ω)
      _ = -(∑ ω : Ω, q ω * C imin ω) := by simp [Finset.sum_neg_distrib]
  exact hneg.trans (neg_le_abs _)

end Prop35Coercivity

section Potential

variable {n : ℕ}

/-- Scalar potential $\ell(F) = -\sum_i \delta_{-i} \log(1 + F_i / \delta_{-i})$. -/
noncomputable def potential (d F : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, deltaMinus d i * Real.log (1 + F i / deltaMinus d i)

/-- Nonnegativity $\ell(F) \ge 0$ for every feasible $F$ with $\sum_i F_i = 0$ and $F_i > -\delta_{-i}$. -/
theorem potential_nonneg (d F : Fin n → ℝ) (hn : 2 ≤ n) (hd : ∀ i, 0 < d i)
    (hlow : ∀ i, -deltaMinus d i < F i)
    (hsum : ∑ i : Fin n, F i = 0) :
    0 ≤ potential d F := by
  dsimp only [potential]
  have hle : ∑ i : Fin n, deltaMinus d i * Real.log (1 + F i / deltaMinus d i) ≤ 0 := by
    calc ∑ i : Fin n, deltaMinus d i * Real.log (1 + F i / deltaMinus d i)
      _ ≤ ∑ i : Fin n, deltaMinus d i * (F i / deltaMinus d i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hdm := deltaMinus_pos d hn hd i
          have hpos : 0 < 1 + F i / deltaMinus d i := by
            have : 0 < (deltaMinus d i + F i) / deltaMinus d i :=
              div_pos (by linarith [hlow i]) hdm
            have heq : 1 + F i / deltaMinus d i = (deltaMinus d i + F i) / deltaMinus d i := by
              field_simp [ne_of_gt hdm]
            linarith
          have hlog : Real.log (1 + F i / deltaMinus d i) ≤ F i / deltaMinus d i := by
            linarith [Real.log_le_sub_one_of_pos hpos]
          exact mul_le_mul_of_nonneg_left hlog (le_of_lt hdm)
      _ = ∑ i : Fin n, F i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact mul_div_cancel₀ (F i) (ne_of_gt (deltaMinus_pos d hn hd i))
      _ = 0 := hsum
  linarith

/-- Exact zero characterization: $\ell(F) = 0 \iff \forall i,\ F_i = 0$. -/
theorem potential_eq_zero_iff (d F : Fin n → ℝ) (hn : 2 ≤ n) (hd : ∀ i, 0 < d i)
    (hlow : ∀ i, -deltaMinus d i < F i)
    (hsum : ∑ i : Fin n, F i = 0) :
    potential d F = 0 ↔ ∀ i, F i = 0 := by
  constructor
  · intro hzero
    by_contra hne
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have hlt_sum : ∑ i : Fin n, deltaMinus d i * Real.log (1 + F i / deltaMinus d i) <
        ∑ i : Fin n, deltaMinus d i * (F i / deltaMinus d i) := by
      refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · intro i _
        have hdm := deltaMinus_pos d hn hd i
        have hpos : 0 < 1 + F i / deltaMinus d i := by
          have : 0 < (deltaMinus d i + F i) / deltaMinus d i :=
            div_pos (by linarith [hlow i]) hdm
          have heq : 1 + F i / deltaMinus d i = (deltaMinus d i + F i) / deltaMinus d i := by
            field_simp [ne_of_gt hdm]
          linarith
        exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hpos]) (le_of_lt hdm)
      · have hdm := deltaMinus_pos d hn hd i₀
        have hpos : 0 < 1 + F i₀ / deltaMinus d i₀ := by
          have : 0 < (deltaMinus d i₀ + F i₀) / deltaMinus d i₀ :=
            div_pos (by linarith [hlow i₀]) hdm
          have heq : 1 + F i₀ / deltaMinus d i₀ = (deltaMinus d i₀ + F i₀) / deltaMinus d i₀ := by
            field_simp [ne_of_gt hdm]
          linarith
        have hne1 : 1 + F i₀ / deltaMinus d i₀ ≠ 1 := by
          intro h1
          have : F i₀ / deltaMinus d i₀ = 0 := by linarith
          exact hi₀ ((div_eq_zero_iff.mp this).resolve_right (ne_of_gt hdm))
        exact mul_lt_mul_of_pos_left (by linarith [Real.log_lt_sub_one_of_pos hpos hne1]) hdm
    have hrhs_zero : ∑ i : Fin n, deltaMinus d i * (F i / deltaMinus d i) = 0 := by
      calc ∑ i : Fin n, deltaMinus d i * (F i / deltaMinus d i)
        _ = ∑ i : Fin n, F i :=
            Finset.sum_congr rfl fun i _ => mul_div_cancel₀ (F i) (ne_of_gt (deltaMinus_pos d hn hd i))
        _ = 0 := hsum
    dsimp only [potential] at hzero
    linarith
  · intro hF
    simp [potential, hF]

/-- **Genuine Linear Coercivity (Properness) of $\ell$:**
    For any $z \in \Delta_n$ solving Proposition 3.5 with bounded $C^*$ on a finite probability space,
    $\ell(F(z))$ grows at least linearly in the spread $m(z) - \mu(z)$ (hence $\ell(z) \to +\infty$
    as $\|z\| \to \infty$, so all sublevel sets of $\ell$ are compact). -/
theorem potential_linear_growth {Ω : Type*} [Fintype Ω]
    (d z : Fin n → ℝ) (q : Ω → ℝ) (C Cstar : Fin n → Ω → ℝ) (M : Ω → ℝ)
    (Mstar dmin dmmin : ℝ)
    (hn : 2 ≤ n) (hd : ∀ k, 0 < d k)
    (hdmin_pos : 0 < dmin) (hdmin : ∀ k, dmin ≤ d k)
    (hdmmin_pos : 0 < dmmin) (hdmmin : ∀ k, dmmin ≤ deltaMinus d k)
    (hq_nn : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω : Ω, q ω = 1)
    (hlow : ∀ k ω, -deltaMinus d k < C k ω)
    (hCsum : ∀ ω, ∑ k : Fin n, C k ω = 0)
    (hCstar : ∀ k ω, |Cstar k ω| ≤ Mstar)
    (heq : ∀ k ω, C k ω + d k * Real.log ((C k ω + deltaMinus d k) / deltaMinus d k) =
      z k + Cstar k ω + d k * M ω)
    (imax imin : Fin n)
    (hB_le : 2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin +
        Real.log ((n - 1 : ℝ) * deltaSum d / dmmin) ≤ z imax / d imax - z imin / d imin) :
    let F : Fin n → ℝ := fun k => ∑ ω : Ω, q ω * C k ω
    let B := 2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin
    dmmin * (z imax / d imax - z imin / d imin - B - Real.log ((n - 1 : ℝ) * deltaSum d / dmmin)) -
      ∑ k ∈ Finset.univ.erase imin,
        deltaMinus d k * Real.log ((n - 1 : ℝ) * deltaSum d / deltaMinus d k) ≤
      potential d F := by
  dsimp only
  set F : Fin n → ℝ := fun k => ∑ ω : Ω, q ω * C k ω
  set B := 2 * ((n - 1 : ℝ) * deltaSum d + Mstar) / dmin
  set S := z imax / d imax - z imin / d imin
  have hnum_pos : 0 < (n - 1 : ℝ) * deltaSum d := by
    have h1 : (0 : ℝ) < (n - 1 : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact mul_pos h1 (Finset.sum_pos (fun j _ => hd j) ⟨imin, Finset.mem_univ imin⟩)
  have hFlow : ∀ k : Fin n, -deltaMinus d k < F k := by
    intro k
    have hpos_sum : 0 < ∑ ω : Ω, q ω * (C k ω + deltaMinus d k) := by
      have hex : ∃ ω₀ : Ω, 0 < q ω₀ := by
        by_contra h; push Not at h
        have h0 : ∑ ω : Ω, q ω ≤ 0 := Finset.sum_nonpos fun ω _ => h ω
        linarith
      obtain ⟨ω₀, hω₀⟩ := hex
      exact Finset.sum_pos'
        (fun ω _ => mul_nonneg (hq_nn ω) (by linarith [hlow k ω]))
        ⟨ω₀, Finset.mem_univ ω₀, mul_pos hω₀ (by linarith [hlow k ω₀])⟩
    have hrewrite : ∑ ω : Ω, q ω * (C k ω + deltaMinus d k) = F k + deltaMinus d k := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hqsum, one_mul, F]
    linarith
  have harg_pos : ∀ k : Fin n, 0 < 1 + F k / deltaMinus d k := by
    intro k
    have hdm := deltaMinus_pos d hn hd k
    have heq' : 1 + F k / deltaMinus d k = (F k + deltaMinus d k) / deltaMinus d k := by
      field_simp [ne_of_gt hdm]; ring
    rw [heq']
    exact div_pos (by linarith [hFlow k]) hdm
  have himin_ub : 1 + F imin / deltaMinus d imin ≤
      ((n - 1 : ℝ) * deltaSum d / dmmin) * Real.exp (B - S) := by
    have hdm := deltaMinus_pos d hn hd imin
    have hpt : ∀ ω : Ω, C imin ω + deltaMinus d imin ≤
        deltaMinus d imin * (((n - 1 : ℝ) * deltaSum d / dmmin) * Real.exp (B - S)) := by
      intro ω
      have hw := prop35_w_tail_bound d z (fun j => C j ω) (fun j => Cstar j ω) (M ω) Mstar dmin
        hd hn hdmin_pos hdmin (fun j => hlow j ω) (hCsum ω) (fun j => hCstar j ω)
        (fun j => heq j ω) imin imax
      dsimp only at hw
      have hratio : ((n - 1 : ℝ) * deltaSum d) / deltaMinus d imax ≤
          ((n - 1 : ℝ) * deltaSum d) / dmmin :=
        div_le_div_of_nonneg_left (le_of_lt hnum_pos) hdmmin_pos (hdmmin imax)
      calc C imin ω + deltaMinus d imin
        _ ≤ deltaMinus d imin * (((n - 1 : ℝ) * deltaSum d) / deltaMinus d imax) *
              Real.exp (B - S) := hw
        _ ≤ deltaMinus d imin * (((n - 1 : ℝ) * deltaSum d) / dmmin) * Real.exp (B - S) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hratio (le_of_lt hdm)) (le_of_lt (Real.exp_pos _))
        _ = deltaMinus d imin * (((n - 1 : ℝ) * deltaSum d / dmmin) * Real.exp (B - S)) := by ring
    have hsum_ub : F imin + deltaMinus d imin ≤
        deltaMinus d imin * (((n - 1 : ℝ) * deltaSum d / dmmin) * Real.exp (B - S)) := by
      calc F imin + deltaMinus d imin
        _ = ∑ ω : Ω, q ω * (C imin ω + deltaMinus d imin) := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hqsum, one_mul, F]
        _ ≤ ∑ ω : Ω, q ω * (deltaMinus d imin *
              (((n - 1 : ℝ) * deltaSum d / dmmin) * Real.exp (B - S))) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hq_nn ω)
        _ = deltaMinus d imin * (((n - 1 : ℝ) * deltaSum d / dmmin) * Real.exp (B - S)) := by
            rw [← Finset.sum_mul, hqsum, one_mul]
    have heq' : 1 + F imin / deltaMinus d imin = (F imin + deltaMinus d imin) / deltaMinus d imin := by
      field_simp [ne_of_gt hdm]; ring
    rw [heq']
    exact (div_le_iff₀ hdm).mpr (by linarith)
  have hlog_imin : dmmin * (S - B - Real.log ((n - 1 : ℝ) * deltaSum d / dmmin)) ≤
      -(deltaMinus d imin * Real.log (1 + F imin / deltaMinus d imin)) := by
    have h1 : Real.log (1 + F imin / deltaMinus d imin) ≤
        Real.log (((n - 1 : ℝ) * deltaSum d / dmmin) * Real.exp (B - S)) :=
      Real.log_le_log (harg_pos imin) himin_ub
    rw [Real.log_mul (ne_of_gt (div_pos hnum_pos hdmmin_pos)) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at h1
    have h2 : S - B - Real.log ((n - 1 : ℝ) * deltaSum d / dmmin) ≤
        -Real.log (1 + F imin / deltaMinus d imin) := by linarith
    calc dmmin * (S - B - Real.log ((n - 1 : ℝ) * deltaSum d / dmmin))
      _ ≤ deltaMinus d imin * (S - B - Real.log ((n - 1 : ℝ) * deltaSum d / dmmin)) :=
          mul_le_mul_of_nonneg_right (hdmmin imin) (by linarith)
      _ ≤ deltaMinus d imin * (-Real.log (1 + F imin / deltaMinus d imin)) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt (deltaMinus_pos d hn hd imin))
      _ = -(deltaMinus d imin * Real.log (1 + F imin / deltaMinus d imin)) := by ring
  have hlog_other : ∀ k ∈ Finset.univ.erase imin,
      -(deltaMinus d k * Real.log ((n - 1 : ℝ) * deltaSum d / deltaMinus d k)) ≤
      -(deltaMinus d k * Real.log (1 + F k / deltaMinus d k)) := by
    intro k _
    have hdm := deltaMinus_pos d hn hd k
    have hub : 1 + F k / deltaMinus d k ≤ (n - 1 : ℝ) * deltaSum d / deltaMinus d k := by
      have hFk_ub : F k + deltaMinus d k ≤ (n - 1 : ℝ) * deltaSum d := by
        calc F k + deltaMinus d k
          _ = ∑ ω : Ω, q ω * (C k ω + deltaMinus d k) := by
              simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hqsum, one_mul, F]
          _ ≤ ∑ ω : Ω, q ω * ((n - 1 : ℝ) * deltaSum d) :=
              Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
                (le_of_lt (w_upper_bound d (fun j => C j ω) (fun j => hlow j ω) (hCsum ω) hn k))
                (hq_nn ω)
          _ = (n - 1 : ℝ) * deltaSum d := by rw [← Finset.sum_mul, hqsum, one_mul]
      have heq' : 1 + F k / deltaMinus d k = (F k + deltaMinus d k) / deltaMinus d k := by
        field_simp [ne_of_gt hdm]; ring
      rw [heq']
      exact div_le_div_of_nonneg_right hFk_ub (le_of_lt hdm)
    have hlog := Real.log_le_log (harg_pos k) hub
    linarith [mul_le_mul_of_nonneg_left hlog (le_of_lt hdm)]
  dsimp only [potential]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ imin), neg_add]
  have hsum_other := Finset.sum_le_sum hlog_other
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hsum_other
  linarith

end Potential

section HomotopyAndIndex

variable {n : ℕ}

/-- Linear homotopy $H(t, z) = (1 - t) z + t F(z)$ between the identity and $F$. -/
def linearHomotopy (F : (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (1 - t) * z i + t * F z i

/-- Strict positivity of $\langle z, H(t, z) \rangle_\delta$ for every $t \in [0, 1]$ whenever
    $z \neq 0$ and $\langle z, F(z) \rangle_\delta > 0$. -/
theorem homotopy_innerDelta_pos (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (z : Fin n → ℝ) (hz : z ≠ 0) (hcoerc : 0 < innerDelta d z (F z))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < innerDelta d z (linearHomotopy F t z) := by
  have hlin : innerDelta d z (linearHomotopy F t z) =
      (1 - t) * normSqDelta d z + t * innerDelta d z (F z) := by
    change innerDelta d z (fun i => (1 - t) * z i + t * F z i) = _
    rw [innerDelta_add_right, innerDelta_smul_right, innerDelta_smul_right]
    rfl
  rw [hlin]
  have hnorm := normSqDelta_pos_of_ne_zero d hd z hz
  by_cases ht : t = 0
  · subst ht; simpa using hnorm
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have h1 : 0 ≤ (1 - t) * normSqDelta d z := mul_nonneg (by linarith) (le_of_lt hnorm)
    have h2 : 0 < t * innerDelta d z (F z) := mul_pos ht_pos hcoerc
    linarith

/-- Non-vanishing of the linear homotopy $H(t, z) \neq 0$ on $[0, 1] \times \partial B_R^\delta$. -/
theorem homotopy_ne_zero (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (z : Fin n → ℝ) (hz : z ≠ 0) (hcoerc : 0 < innerDelta d z (F z))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    linearHomotopy F t z ≠ 0 := by
  intro hzero
  have hpos := homotopy_innerDelta_pos d hd F z hz hcoerc t ht0 ht1
  rw [hzero] at hpos
  simp [innerDelta] at hpos

/-- **Index-Count Uniqueness Lemma:** If the finite zero set $S$ has degree sum
    $\sum_{z \in S} \operatorname{sgn}(\det J_r(z)) = 1$ and $\det J_r(z) > 0$ at every $z \in S$,
    then $|S| = 1$. -/
theorem card_eq_one_of_index_sum_one {α : Type*} (S : Finset α) (detJ : α → ℝ)
    (hpos : ∀ z ∈ S, 0 < detJ z)
    (hdeg : ∑ z ∈ S, (if 0 < detJ z then (1 : ℤ) else -1) = 1) :
    S.card = 1 := by
  have hsum_eq : ∑ z ∈ S, (if 0 < detJ z then (1 : ℤ) else -1) = (S.card : ℤ) := by
    calc ∑ z ∈ S, (if 0 < detJ z then (1 : ℤ) else -1)
      _ = ∑ _z ∈ S, (1 : ℤ) := Finset.sum_congr rfl fun z hz => by simp [hpos z hz]
      _ = (S.card : ℤ) := by simp
  rw [hsum_eq] at hdeg
  exact_mod_cast hdeg

/-- Corollary: $\exists! z \in S$ whenever $\deg = 1$ and $\det J_r > 0$ on the zero set $S$. -/
theorem existsUnique_of_index_sum_one {α : Type*} (S : Finset α) (detJ : α → ℝ)
    (hpos : ∀ z ∈ S, 0 < detJ z)
    (hdeg : ∑ z ∈ S, (if 0 < detJ z then (1 : ℤ) else -1) = 1) :
    ∃! z : α, z ∈ S := by
  have hcard := card_eq_one_of_index_sum_one S detJ hpos hdeg
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hcard
  refine ⟨z₀, by simp [hz₀], fun z hz => ?_⟩
  simpa [hz₀] using hz

end HomotopyAndIndex

end AKN3Degree
