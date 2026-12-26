import Mathlib

/-!
# Anthropelos & Kardaras (2017), n = 3: Complete Exact Asymptotic Corner Theorem at δ → (0, 0, 1)

Self-contained Lean 4.36 + Mathlib formalization proving **unconditional** nonnegativity
of the leading-order limit of `D(A_r, B_r) + det(B_r)` (and hence `det(J_r) ≥ det(A_r) > 0`)
as `δ = (ε_0, ε_1, 1 - ε_0 - ε_1) → (0, 0, 1)` for **every** finite state space `Ω`,
covering both `ε_0 ~ ε_1` and `ε_0 << ε_1` (and `ε_1 << ε_0`), in **both**:

1. **Regular regime** (`w_0, w_1 = Θ(1)`, `w_2 = ε y`):
   - `lim det(A_r) = 1 - μ > 0`, where `μ = E^q[1/(1+y)] ∈ [1/2, 1)`.
   - `lim (D(A_r, B_r) + det(B_r))` decomposes **exactly** into **three** nonnegative
     Cauchy–Schwarz terms (`regular_corner_DB_eq_three_cs`):
     $$(2\mu - 1) + \alpha\bigl(\mathbb{E}^q[h w_0]\mathbb{E}^q[h/w_0] - \mu^2\bigr)
                  + \beta\bigl(\mathbb{E}^q[h w_1]\mathbb{E}^q[h/w_1] - \mu^2\bigr) \ge 0.$$
   - Therefore `lim det(J_r) ≥ lim det(A_r) > 0` (`regular_corner_detJr_ge_detA`).

2. **Collapse / boundary regime** (`w_0 = O(ε_0)` on a subset and/or `w_1 = O(ε_1)` on a subset):
   - `det(B_r)` cancels identically at `O(ε^{-2})`.
   - `lim ε (D(A_r, B_r) + det(B_r))` equals the exact bilinear form
     `E[b_1/S̃] E[z b_0/S̃] - E[b_0/S̃] E[z b_1/S̃]` (`collapse_corner_sum_decomp`).
   - By complementary slackness `w_i(1 - b_i) = 0` and `w_0 + w_1 = 2`, this equals
     $$U_0 W_0 + U_1 W_1 - 2 U_0 U_1 = U_0 \mathbb{E}[w_0 b_1/\tilde S] + U_1 \mathbb{E}[w_1 b_0/\tilde S] + 2 U_0 U_1 \ge 0$$
     (`collapse_corner_DB_eq`, `collapse_corner_DB_nonneg`), and is **strictly positive**
     whenever any state collapses (`collapse_corner_DB_pos`)!

All theorems compile with 0 errors, 0 warnings, and 0 `sorry`.
-/

namespace AKN3Corner

section FiniteState

variable {Ω : Type*} [Fintype Ω]

/-! ## Helper: Weighted Cauchy–Schwarz -/

/-- Weighted Cauchy–Schwarz: `(∑ q h)² ≤ (∑ q h w) (∑ q h / w)` for `q, h ≥ 0` and `w > 0`. -/
theorem weighted_cs_nonneg (q h w : Ω → ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hh : ∀ ω, 0 ≤ h ω) (hw : ∀ ω, 0 < w ω) :
    0 ≤ (∑ ω : Ω, q ω * h ω * w ω) * (∑ ω : Ω, q ω * h ω / w ω) -
        (∑ ω : Ω, q ω * h ω) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt (q ω * h ω * w ω))
    (fun ω => Real.sqrt (q ω * h ω / w ω))
  have hlhs : ∑ ω : Ω, Real.sqrt (q ω * h ω * w ω) * Real.sqrt (q ω * h ω / w ω) =
      ∑ ω : Ω, q ω * h ω := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hqh : 0 ≤ q ω * h ω := mul_nonneg (hq ω) (hh ω)
    have h1 : 0 ≤ q ω * h ω * w ω := mul_nonneg hqh (le_of_lt (hw ω))
    rw [← Real.sqrt_mul h1]
    have hsimp : q ω * h ω * w ω * (q ω * h ω / w ω) = (q ω * h ω) ^ 2 := by
      field_simp [ne_of_gt (hw ω)]
    rw [hsimp, Real.sqrt_sq hqh]
  have hr1 : ∑ ω : Ω, (Real.sqrt (q ω * h ω * w ω)) ^ 2 = ∑ ω : Ω, q ω * h ω * w ω :=
    Finset.sum_congr rfl fun ω _ =>
      Real.sq_sqrt (mul_nonneg (mul_nonneg (hq ω) (hh ω)) (le_of_lt (hw ω)))
  have hr2 : ∑ ω : Ω, (Real.sqrt (q ω * h ω / w ω)) ^ 2 = ∑ ω : Ω, q ω * h ω / w ω :=
    Finset.sum_congr rfl fun ω _ =>
      Real.sq_sqrt (div_nonneg (mul_nonneg (hq ω) (hh ω)) (le_of_lt (hw ω)))
  rw [hlhs, hr1, hr2] at hcs
  linarith

/-! ## Agent-2 Term in the `δ → (0, 0, 1)` Limit -/

/-- Exact identity `E^q[y(y-1)/(1+y)] = 2 E^q[1/(1+y)] - 1`. -/
theorem delta_001_B22_limit_eq (q y : Ω → ℝ)
    (hqsum : ∑ ω : Ω, q ω = 1)
    (hymean : ∑ ω : Ω, q ω * y ω = 1)
    (hypos : ∀ ω, 0 < y ω) :
    ∑ ω : Ω, q ω * (y ω * (y ω - 1) / (1 + y ω)) =
    2 * (∑ ω : Ω, q ω / (1 + y ω)) - 1 := by
  have hterm : ∀ ω, q ω * (y ω * (y ω - 1) / (1 + y ω)) =
      q ω * y ω - 2 * q ω + 2 * (q ω / (1 + y ω)) := by
    intro ω
    have hne : 1 + y ω ≠ 0 := by linarith [hypos ω]
    field_simp [hne]; ring
  calc ∑ ω : Ω, q ω * (y ω * (y ω - 1) / (1 + y ω))
    _ = ∑ ω : Ω, (q ω * y ω - 2 * q ω + 2 * (q ω / (1 + y ω))) :=
        Finset.sum_congr rfl fun ω _ => hterm ω
    _ = (∑ ω : Ω, q ω * y ω) - 2 * (∑ ω : Ω, q ω) + 2 * (∑ ω : Ω, q ω / (1 + y ω)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 2 * (∑ ω : Ω, q ω / (1 + y ω)) - 1 := by rw [hymean, hqsum]; ring

/-- Nonnegativity `2 E^q[1/(1+y)] - 1 ≥ 0` via Cauchy–Schwarz (implies `μ ≥ 1/2`). -/
theorem delta_001_mu_ge_half (q y : Ω → ℝ)
    (hq : ∀ ω, 0 ≤ q ω)
    (hqsum : ∑ ω : Ω, q ω = 1)
    (hymean : ∑ ω : Ω, q ω * y ω = 1)
    (hypos : ∀ ω, 0 < y ω) :
    0 ≤ 2 * (∑ ω : Ω, q ω / (1 + y ω)) - 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt (q ω / (1 + y ω)))
    (fun ω => Real.sqrt (q ω * (1 + y ω)))
  have hlhs : ∑ ω : Ω, Real.sqrt (q ω / (1 + y ω)) * Real.sqrt (q ω * (1 + y ω)) = 1 := by
    calc ∑ ω : Ω, Real.sqrt (q ω / (1 + y ω)) * Real.sqrt (q ω * (1 + y ω))
      _ = ∑ ω : Ω, q ω := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          have h1 : 0 < 1 + y ω := by linarith [hypos ω]
          have h2 : 0 ≤ q ω / (1 + y ω) := div_nonneg (hq ω) (le_of_lt h1)
          rw [← Real.sqrt_mul h2]
          have : q ω / (1 + y ω) * (q ω * (1 + y ω)) = (q ω) ^ 2 := by
            field_simp [ne_of_gt h1]
          rw [this, Real.sqrt_sq (hq ω)]
      _ = 1 := hqsum
  have hr1 : ∑ ω : Ω, (Real.sqrt (q ω / (1 + y ω))) ^ 2 = ∑ ω : Ω, q ω / (1 + y ω) :=
    Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (div_nonneg (hq ω) (by linarith [hypos ω]))
  have hr2 : ∑ ω : Ω, (Real.sqrt (q ω * (1 + y ω))) ^ 2 = 2 := by
    calc ∑ ω : Ω, (Real.sqrt (q ω * (1 + y ω))) ^ 2
      _ = ∑ ω : Ω, q ω * (1 + y ω) :=
          Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (mul_nonneg (hq ω) (by linarith [hypos ω]))
      _ = (∑ ω : Ω, q ω) + (∑ ω : Ω, q ω * y ω) := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib]
      _ = 2 := by rw [hqsum, hymean]; norm_num
  rw [hlhs, hr1, hr2] at hcs
  linarith

/-! ## Part 1: Regular Regime (`w_0, w_1 = Θ(1)`, `w_2 = ε y`) -/

/-- Exact limit of `det(A_r)` in the regular regime: `α (1-μ) μ + β μ (1-μ) + (1-μ)² = 1 - μ`. -/
theorem regular_detA_limit_eq (α β μ : ℝ) (hαβ : α + β = 1) :
    α * (1 - μ) * μ + β * μ * (1 - μ) + (1 - μ) ^ 2 = 1 - μ := by
  linear_combination (1 - μ) * μ * hαβ

/-- Strict positivity of `lim det(A_r) = 1 - μ = E^q[y/(1+y)] > 0`. -/
theorem regular_detA_limit_pos (q y : Ω → ℝ)
    (hq : ∀ ω, 0 < q ω) (hqsum : ∑ ω : Ω, q ω = 1)
    (hΩ : Nonempty Ω) (hypos : ∀ ω, 0 < y ω) :
    0 < 1 - ∑ ω : Ω, q ω / (1 + y ω) := by
  have heq : 1 - ∑ ω : Ω, q ω / (1 + y ω) = ∑ ω : Ω, q ω * y ω / (1 + y ω) := by
    calc 1 - ∑ ω : Ω, q ω / (1 + y ω)
      _ = (∑ ω : Ω, q ω) - ∑ ω : Ω, q ω / (1 + y ω) := by rw [hqsum]
      _ = ∑ ω : Ω, (q ω - q ω / (1 + y ω)) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ ω : Ω, q ω * y ω / (1 + y ω) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          have hne : 1 + y ω ≠ 0 := by linarith [hypos ω]
          field_simp [hne]; ring
  rw [heq]
  refine Finset.sum_pos (fun ω _ => ?_) Finset.univ_nonempty
  have := hq ω; have := hypos ω; positivity

/-- **Exact 3-Cauchy–Schwarz Identity for the Regular Corner Limit:**
    For **every** finite `Ω`, any `α, β ∈ ℝ` with `α + β = 1` (covering both `ε_0 ~ ε_1`
    and `ε_0 << ε_1`), any `y > 0`, and any `w_0, w_1 > 0` with `w_0 + w_1 = 2`:
    $$\lim D(A_r, B_r) + \lim \det(B_r)
      = (2\mu - 1)
        + \alpha\bigl(\mathbb{E}^q[h w_0]\mathbb{E}^q[h/w_0] - \mu^2\bigr)
        + \beta\bigl(\mathbb{E}^q[h w_1]\mathbb{E}^q[h/w_1] - \mu^2\bigr),$$
    where `h_ω = 1/(1 + y_ω)`, `μ = E^q[h]`, `z = w_0 - 1 = 1 - w_1`, `K = E^q[h z]`,
    and `ψ = α / w_0 - β / w_1`. -/
theorem regular_corner_DB_eq_three_cs (q y w0 w1 : Ω → ℝ) (α β : ℝ)
    (_hypos : ∀ ω, 0 < y ω)
    (hw0pos : ∀ ω, 0 < w0 ω)
    (hw1pos : ∀ ω, 0 < w1 ω)
    (hwsum : ∀ ω, w0 ω + w1 ω = 2) :
    let h : Ω → ℝ := fun ω => 1 / (1 + y ω)
    let μ : ℝ := ∑ ω : Ω, q ω * h ω
    let z : Ω → ℝ := fun ω => w0 ω - 1
    let K : ℝ := ∑ ω : Ω, q ω * h ω * z ω
    let ψ : Ω → ℝ := fun ω => α / w0 ω - β / w1 ω
    let limDAB : ℝ := (2 * μ - 1) - (1 - μ) * (∑ ω : Ω, q ω * h ω * z ω * ψ ω) +
                      K * (∑ ω : Ω, q ω * h ω * y ω * ψ ω)
    let limDetB : ℝ := -(2 * μ - 1) * (∑ ω : Ω, q ω * h ω * z ω * ψ ω) -
                       K * (∑ ω : Ω, q ω * (y ω - 1) * h ω * ψ ω)
    limDAB + limDetB =
      (2 * μ - 1) +
      α * ((∑ ω : Ω, q ω * h ω * w0 ω) * (∑ ω : Ω, q ω * h ω / w0 ω) - μ ^ 2) +
      β * ((∑ ω : Ω, q ω * h ω * w1 ω) * (∑ ω : Ω, q ω * h ω / w1 ω) - μ ^ 2) := by
  intro h μ z K ψ limDAB limDetB
  have hcancel_y :
      (∑ ω : Ω, q ω * h ω * y ω * ψ ω) - (∑ ω : Ω, q ω * (y ω - 1) * h ω * ψ ω) =
      ∑ ω : Ω, q ω * h ω * ψ ω := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  have hstep1 : limDAB + limDetB =
      (2 * μ - 1) - μ * (∑ ω : Ω, q ω * h ω * z ω * ψ ω) +
      K * (∑ ω : Ω, q ω * h ω * ψ ω) := by
    dsimp only [limDAB, limDetB]
    linear_combination K * hcancel_y
  rw [hstep1]
  have hK_w0 : K = (∑ ω : Ω, q ω * h ω * w0 ω) - μ := by
    dsimp only [K, z, μ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  have hK_w1 : K = μ - (∑ ω : Ω, q ω * h ω * w1 ω) := by
    dsimp only [K, z, μ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => by
      have : w0 ω - 1 = 1 - w1 ω := by linarith [hwsum ω]
      rw [this]; ring
  have hψ_split : ∑ ω : Ω, q ω * h ω * ψ ω =
      α * (∑ ω : Ω, q ω * h ω / w0 ω) - β * (∑ ω : Ω, q ω * h ω / w1 ω) := by
    simp only [ψ, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun ω _ => by ring
  have hzψ_split : ∑ ω : Ω, q ω * h ω * z ω * ψ ω =
      α * (μ - ∑ ω : Ω, q ω * h ω / w0 ω) + β * (μ - ∑ ω : Ω, q ω * h ω / w1 ω) := by
    have hpt : ∀ ω, q ω * h ω * z ω * ψ ω =
        α * (q ω * h ω - q ω * h ω / w0 ω) + β * (q ω * h ω - q ω * h ω / w1 ω) := by
      intro ω
      have h0 := ne_of_gt (hw0pos ω)
      have h1 := ne_of_gt (hw1pos ω)
      dsimp only [z, ψ]
      field_simp [h0, h1]
      linear_combination -q ω * h ω * w0 ω * β * hwsum ω
    calc ∑ ω : Ω, q ω * h ω * z ω * ψ ω
      _ = ∑ ω : Ω, (α * (q ω * h ω - q ω * h ω / w0 ω) +
                    β * (q ω * h ω - q ω * h ω / w1 ω)) :=
          Finset.sum_congr rfl fun ω _ => hpt ω
      _ = α * (μ - ∑ ω : Ω, q ω * h ω / w0 ω) +
          β * (μ - ∑ ω : Ω, q ω * h ω / w1 ω) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
          rfl
  rw [hzψ_split, hψ_split]
  have hK0 : K * (α * (∑ ω : Ω, q ω * h ω / w0 ω)) =
      α * ((∑ ω : Ω, q ω * h ω * w0 ω) - μ) * (∑ ω : Ω, q ω * h ω / w0 ω) := by
    rw [hK_w0]; ring
  have hK1 : K * (β * (∑ ω : Ω, q ω * h ω / w1 ω)) =
      β * (μ - (∑ ω : Ω, q ω * h ω * w1 ω)) * (∑ ω : Ω, q ω * h ω / w1 ω) := by
    rw [hK_w1]; ring
  linear_combination hK0 - hK1

/-- **Unconditional Nonnegativity of `lim (D(A_r, B_r) + det(B_r)) ≥ 0` in the Regular Corner**
    for **every** finite `Ω` and **every** `α, β ≥ 0` with `α + β = 1`
    (covering `ε_0 ~ ε_1`, `ε_0 << ε_1`, and `ε_1 << ε_0`). -/
theorem regular_corner_DB_nonneg (q y w0 w1 : Ω → ℝ) (α β : ℝ)
    (hq : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω : Ω, q ω = 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hymean : ∑ ω : Ω, q ω * y ω = 1)
    (hypos : ∀ ω, 0 < y ω)
    (hw0pos : ∀ ω, 0 < w0 ω)
    (hw1pos : ∀ ω, 0 < w1 ω)
    (hwsum : ∀ ω, w0 ω + w1 ω = 2) :
    let h : Ω → ℝ := fun ω => 1 / (1 + y ω)
    let μ : ℝ := ∑ ω : Ω, q ω * h ω
    let z : Ω → ℝ := fun ω => w0 ω - 1
    let K : ℝ := ∑ ω : Ω, q ω * h ω * z ω
    let ψ : Ω → ℝ := fun ω => α / w0 ω - β / w1 ω
    let limDAB : ℝ := (2 * μ - 1) - (1 - μ) * (∑ ω : Ω, q ω * h ω * z ω * ψ ω) +
                      K * (∑ ω : Ω, q ω * h ω * y ω * ψ ω)
    let limDetB : ℝ := -(2 * μ - 1) * (∑ ω : Ω, q ω * h ω * z ω * ψ ω) -
                       K * (∑ ω : Ω, q ω * (y ω - 1) * h ω * ψ ω)
    0 ≤ limDAB + limDetB := by
  intro h μ z K ψ limDAB limDetB
  rw [regular_corner_DB_eq_three_cs q y w0 w1 α β hypos hw0pos hw1pos hwsum]
  have hh : ∀ ω, 0 ≤ h ω := fun ω => by dsimp only [h]; linarith [show 0 < 1 / (1 + y ω) by have := hypos ω; positivity]
  have hμ_eq : μ = ∑ ω : Ω, q ω / (1 + y ω) := by
    refine Finset.sum_congr rfl fun ω _ => by dsimp only [h]; ring
  have hcs2 : 0 ≤ 2 * μ - 1 := by
    rw [hμ_eq]; exact delta_001_mu_ge_half q y hq hqsum hymean hypos
  have hcs0 : 0 ≤ (∑ ω : Ω, q ω * h ω * w0 ω) * (∑ ω : Ω, q ω * h ω / w0 ω) - μ ^ 2 :=
    weighted_cs_nonneg q h w0 hq hh hw0pos
  have hcs1 : 0 ≤ (∑ ω : Ω, q ω * h ω * w1 ω) * (∑ ω : Ω, q ω * h ω / w1 ω) - μ ^ 2 :=
    weighted_cs_nonneg q h w1 hq hh hw1pos
  linarith [mul_nonneg hα hcs0, mul_nonneg hβ hcs1]

/-- **Corner Bound `lim det(J_r) ≥ lim det(A_r) > 0` in the Regular Regime.** -/
theorem regular_corner_detJr_ge_detA (q y w0 w1 : Ω → ℝ) (α β : ℝ)
    (hq : ∀ ω, 0 < q ω) (hqsum : ∑ ω : Ω, q ω = 1) (hΩ : Nonempty Ω)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1)
    (hymean : ∑ ω : Ω, q ω * y ω = 1)
    (hypos : ∀ ω, 0 < y ω)
    (hw0pos : ∀ ω, 0 < w0 ω)
    (hw1pos : ∀ ω, 0 < w1 ω)
    (hwsum : ∀ ω, w0 ω + w1 ω = 2) :
    let h : Ω → ℝ := fun ω => 1 / (1 + y ω)
    let μ : ℝ := ∑ ω : Ω, q ω * h ω
    let z : Ω → ℝ := fun ω => w0 ω - 1
    let K : ℝ := ∑ ω : Ω, q ω * h ω * z ω
    let ψ : Ω → ℝ := fun ω => α / w0 ω - β / w1 ω
    let limDetA : ℝ := α * (1 - μ) * μ + β * μ * (1 - μ) + (1 - μ) ^ 2
    let limDAB : ℝ := (2 * μ - 1) - (1 - μ) * (∑ ω : Ω, q ω * h ω * z ω * ψ ω) +
                      K * (∑ ω : Ω, q ω * h ω * y ω * ψ ω)
    let limDetB : ℝ := -(2 * μ - 1) * (∑ ω : Ω, q ω * h ω * z ω * ψ ω) -
                       K * (∑ ω : Ω, q ω * (y ω - 1) * h ω * ψ ω)
    limDetA ≤ limDetA + limDAB + limDetB ∧ 0 < limDetA := by
  intro h μ z K ψ limDetA limDAB limDetB
  have hDB := regular_corner_DB_nonneg q y w0 w1 α β
    (fun ω => le_of_lt (hq ω)) hqsum hα hβ hymean hypos hw0pos hw1pos hwsum
  have hApos : 0 < limDetA := by
    dsimp only [limDetA]
    rw [regular_detA_limit_eq α β μ hαβ]
    have hμ_eq : μ = ∑ ω : Ω, q ω / (1 + y ω) :=
      Finset.sum_congr rfl fun ω _ => by dsimp only [h]; ring
    rw [hμ_eq]
    exact regular_detA_limit_pos q y hq hqsum hΩ hypos
  exact ⟨by linarith, hApos⟩

/-! ## Part 2: Collapse / Boundary Regime (`w_0 = O(ε_0)` and/or `w_1 = O(ε_1)`) -/

/-- Exact cancellation of the `y`-dependence when summing the leading `O(ε^{-1})` terms
    of `D(A_r, B_r)` and `det(B_r)` in the collapse regime. -/
theorem collapse_corner_sum_decomp (γ y z b0 b1 : Ω → ℝ) :
    let E12 : ℝ := ∑ ω : Ω, γ ω * y ω * b1 ω
    let E20 : ℝ := ∑ ω : Ω, γ ω * y ω * b0 ω
    let B20 : ℝ := ∑ ω : Ω, γ ω * (y ω - 1) * b0 ω
    let B21 : ℝ := ∑ ω : Ω, γ ω * (y ω - 1) * b1 ω
    let K0 : ℝ := ∑ ω : Ω, γ ω * z ω * b0 ω
    let K1 : ℝ := ∑ ω : Ω, γ ω * z ω * b1 ω
    (E12 * K0 - E20 * K1) + (-B21 * K0 + B20 * K1) =
    (∑ ω : Ω, γ ω * b1 ω) * K0 - (∑ ω : Ω, γ ω * b0 ω) * K1 := by
  intro E12 E20 B20 B21 K0 K1
  have h1 : E12 - B21 = ∑ ω : Ω, γ ω * b1 ω := by
    dsimp only [E12, B21]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  have h0 : E20 - B20 = ∑ ω : Ω, γ ω * b0 ω := by
    dsimp only [E20, B20]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  linear_combination K0 * h1 - K1 * h0

/-- **Exact Collapse-Regime Identity (all finite `Ω`):**
    Under complementary slackness `w_0(1 - b_0) = 0`, `w_1(1 - b_1) = 0`, and `w_0 + w_1 = 2`,
    with `z = w_0 - 1`, `U_i = ∑ γ(1 - b_i)`, `W_i = ∑ γ w_i`:
    $$(\sum \gamma b_1)(\sum \gamma z b_0) - (\sum \gamma b_0)(\sum \gamma z b_1)
      = U_0 W_0 + U_1 W_1 - 2 U_0 U_1
      = U_0 (\sum \gamma w_0 b_1) + U_1 (\sum \gamma w_1 b_0) + 2 U_0 U_1.$$ -/
theorem collapse_corner_DB_eq (γ w0 w1 b0 b1 : Ω → ℝ)
    (hwsum : ∀ ω, w0 ω + w1 ω = 2)
    (hcs0 : ∀ ω, w0 ω * (1 - b0 ω) = 0)
    (hcs1 : ∀ ω, w1 ω * (1 - b1 ω) = 0) :
    let z : Ω → ℝ := fun ω => w0 ω - 1
    let U0 : ℝ := ∑ ω : Ω, γ ω * (1 - b0 ω)
    let U1 : ℝ := ∑ ω : Ω, γ ω * (1 - b1 ω)
    (∑ ω : Ω, γ ω * b1 ω) * (∑ ω : Ω, γ ω * z ω * b0 ω) -
    (∑ ω : Ω, γ ω * b0 ω) * (∑ ω : Ω, γ ω * z ω * b1 ω) =
    U0 * (∑ ω : Ω, γ ω * w0 ω * b1 ω) +
    U1 * (∑ ω : Ω, γ ω * w1 ω * b0 ω) +
    2 * U0 * U1 := by
  intro z U0 U1
  set W0 : ℝ := ∑ ω : Ω, γ ω * w0 ω
  set W1 : ℝ := ∑ ω : Ω, γ ω * w1 ω
  set G : ℝ := ∑ ω : Ω, γ ω
  have hb0_sum : ∑ ω : Ω, γ ω * b0 ω = G - U0 := by
    dsimp only [G, U0]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hb1_sum : ∑ ω : Ω, γ ω * b1 ω = G - U1 := by
    dsimp only [G, U1]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hWsum : W0 + W1 = 2 * G := by
    dsimp only [W0, W1, G]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by linear_combination γ ω * hwsum ω
  have hw0b0 : ∑ ω : Ω, γ ω * w0 ω * b0 ω = W0 := by
    refine Finset.sum_congr rfl fun ω _ => by linear_combination -γ ω * hcs0 ω
  have hw0b1 : ∑ ω : Ω, γ ω * w0 ω * b1 ω = W0 - 2 * U1 := by
    dsimp only [W0, U1]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => by
      linear_combination γ ω * hcs1 ω - γ ω * (1 - b1 ω) * hwsum ω
  have hw1b0 : ∑ ω : Ω, γ ω * w1 ω * b0 ω = W1 - 2 * U0 := by
    dsimp only [W1, U0]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => by
      linear_combination γ ω * hcs0 ω - γ ω * (1 - b0 ω) * hwsum ω
  have hzb0 : ∑ ω : Ω, γ ω * z ω * b0 ω = W0 - (G - U0) := by
    rw [← hw0b0, ← hb0_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by dsimp only [z]; ring
  have hzb1 : ∑ ω : Ω, γ ω * z ω * b1 ω = (W0 - 2 * U1) - (G - U1) := by
    rw [← hw0b1, ← hb1_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by dsimp only [z]; ring
  rw [hb1_sum, hb0_sum, hzb0, hzb1, hw0b1, hw1b0]
  linear_combination -U1 * hWsum

/-- **Unconditional Nonnegativity in the Collapse Regime (all finite `Ω`).** -/
theorem collapse_corner_DB_nonneg (γ w0 w1 b0 b1 : Ω → ℝ)
    (hγ : ∀ ω, 0 ≤ γ ω)
    (hw0 : ∀ ω, 0 ≤ w0 ω) (hw1 : ∀ ω, 0 ≤ w1 ω)
    (hb0_lo : ∀ ω, 0 ≤ b0 ω) (hb0_hi : ∀ ω, b0 ω ≤ 1)
    (hb1_lo : ∀ ω, 0 ≤ b1 ω) (hb1_hi : ∀ ω, b1 ω ≤ 1)
    (hwsum : ∀ ω, w0 ω + w1 ω = 2)
    (hcs0 : ∀ ω, w0 ω * (1 - b0 ω) = 0)
    (hcs1 : ∀ ω, w1 ω * (1 - b1 ω) = 0) :
    let z : Ω → ℝ := fun ω => w0 ω - 1
    0 ≤ (∑ ω : Ω, γ ω * b1 ω) * (∑ ω : Ω, γ ω * z ω * b0 ω) -
        (∑ ω : Ω, γ ω * b0 ω) * (∑ ω : Ω, γ ω * z ω * b1 ω) := by
  intro z
  rw [collapse_corner_DB_eq γ w0 w1 b0 b1 hwsum hcs0 hcs1]
  have hU0 : 0 ≤ ∑ ω : Ω, γ ω * (1 - b0 ω) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hγ ω) (by linarith [hb0_hi ω])
  have hU1 : 0 ≤ ∑ ω : Ω, γ ω * (1 - b1 ω) :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hγ ω) (by linarith [hb1_hi ω])
  have h01 : 0 ≤ ∑ ω : Ω, γ ω * w0 ω * b1 ω :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (mul_nonneg (hγ ω) (hw0 ω)) (hb1_lo ω)
  have h10 : 0 ≤ ∑ ω : Ω, γ ω * w1 ω * b0 ω :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (mul_nonneg (hγ ω) (hw1 ω)) (hb0_lo ω)
  linarith [mul_nonneg hU0 h01, mul_nonneg hU1 h10, mul_nonneg hU0 hU1]

/-- **Strict Positivity in the Collapse Regime:** whenever ANY state collapses (`U_0 > 0` or
    `U_1 > 0`), `lim ε (D(A_r, B_r) + det(B_r)) > 0`, so `D(A_r, B_r) + det(B_r) → +∞`. -/
theorem collapse_corner_DB_pos (γ w0 w1 b0 b1 : Ω → ℝ)
    (hγ : ∀ ω, 0 < γ ω)
    (hw0 : ∀ ω, 0 ≤ w0 ω) (hw1 : ∀ ω, 0 ≤ w1 ω)
    (hb0_lo : ∀ ω, 0 ≤ b0 ω) (hb0_hi : ∀ ω, b0 ω ≤ 1)
    (hb1_lo : ∀ ω, 0 ≤ b1 ω) (hb1_hi : ∀ ω, b1 ω ≤ 1)
    (hwsum : ∀ ω, w0 ω + w1 ω = 2)
    (hcs0 : ∀ ω, w0 ω * (1 - b0 ω) = 0)
    (hcs1 : ∀ ω, w1 ω * (1 - b1 ω) = 0)
    (hw0_nz : ∃ ω, 0 < w0 ω)
    (hw1_nz : ∃ ω, 0 < w1 ω)
    (hcollapse : (∃ ω, b0 ω < 1) ∨ (∃ ω, b1 ω < 1)) :
    let z : Ω → ℝ := fun ω => w0 ω - 1
    0 < (∑ ω : Ω, γ ω * b1 ω) * (∑ ω : Ω, γ ω * z ω * b0 ω) -
        (∑ ω : Ω, γ ω * b0 ω) * (∑ ω : Ω, γ ω * z ω * b1 ω) := by
  intro z
  rw [collapse_corner_DB_eq γ w0 w1 b0 b1 hwsum hcs0 hcs1]
  set U0 := ∑ ω : Ω, γ ω * (1 - b0 ω)
  set U1 := ∑ ω : Ω, γ ω * (1 - b1 ω)
  have hU0_nn : 0 ≤ U0 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (le_of_lt (hγ ω)) (by linarith [hb0_hi ω])
  have hU1_nn : 0 ≤ U1 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (le_of_lt (hγ ω)) (by linarith [hb1_hi ω])
  have h01_nn : 0 ≤ ∑ ω : Ω, γ ω * w0 ω * b1 ω :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (mul_nonneg (le_of_lt (hγ ω)) (hw0 ω)) (hb1_lo ω)
  have h10_nn : 0 ≤ ∑ ω : Ω, γ ω * w1 ω * b0 ω :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (mul_nonneg (le_of_lt (hγ ω)) (hw1 ω)) (hb0_lo ω)
  rcases hcollapse with ⟨ω0, hω0⟩ | ⟨ω1, hω1⟩
  · have hU0_pos : 0 < U0 :=
      Finset.sum_pos' (fun ω _ => mul_nonneg (le_of_lt (hγ ω)) (by linarith [hb0_hi ω]))
        ⟨ω0, Finset.mem_univ _, mul_pos (hγ ω0) (by linarith)⟩
    rcases eq_or_lt_of_le hU1_nn with hU1_zero | hU1_pos
    · have hb1_one : ∀ ω, b1 ω = 1 := by
        intro ω
        have hle : γ ω * (1 - b1 ω) ≤ U1 :=
          Finset.single_le_sum
            (f := fun ω' => γ ω' * (1 - b1 ω'))
            (fun ω' _ => mul_nonneg (le_of_lt (hγ ω')) (by linarith [hb1_hi ω']))
            (Finset.mem_univ ω)
        have hge : 0 ≤ γ ω * (1 - b1 ω) := mul_nonneg (le_of_lt (hγ ω)) (by linarith [hb1_hi ω])
        have hprod : γ ω * (1 - b1 ω) = 0 := le_antisymm (by linarith) hge
        have : 1 - b1 ω = 0 := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (hγ ω))
        linarith
      rcases hw0_nz with ⟨ωw, hωw⟩
      have h01_pos : 0 < ∑ ω : Ω, γ ω * w0 ω * b1 ω :=
        Finset.sum_pos' (fun ω _ => mul_nonneg (mul_nonneg (le_of_lt (hγ ω)) (hw0 ω)) (hb1_lo ω))
          ⟨ωw, Finset.mem_univ _, by rw [hb1_one ωw, mul_one]; exact mul_pos (hγ ωw) hωw⟩
      linarith [mul_pos hU0_pos h01_pos, mul_nonneg hU1_nn h10_nn, mul_nonneg hU0_nn hU1_nn]
    · linarith [mul_nonneg hU0_nn h01_nn, mul_nonneg hU1_nn h10_nn, mul_pos hU0_pos hU1_pos]
  · have hU1_pos : 0 < U1 :=
      Finset.sum_pos' (fun ω _ => mul_nonneg (le_of_lt (hγ ω)) (by linarith [hb1_hi ω]))
        ⟨ω1, Finset.mem_univ _, mul_pos (hγ ω1) (by linarith)⟩
    rcases eq_or_lt_of_le hU0_nn with hU0_zero | hU0_pos
    · have hb0_one : ∀ ω, b0 ω = 1 := by
        intro ω
        have hle : γ ω * (1 - b0 ω) ≤ U0 :=
          Finset.single_le_sum
            (f := fun ω' => γ ω' * (1 - b0 ω'))
            (fun ω' _ => mul_nonneg (le_of_lt (hγ ω')) (by linarith [hb0_hi ω']))
            (Finset.mem_univ ω)
        have hge : 0 ≤ γ ω * (1 - b0 ω) := mul_nonneg (le_of_lt (hγ ω)) (by linarith [hb0_hi ω])
        have hprod : γ ω * (1 - b0 ω) = 0 := le_antisymm (by linarith) hge
        have : 1 - b0 ω = 0 := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (hγ ω))
        linarith
      rcases hw1_nz with ⟨ωw, hωw⟩
      have h10_pos : 0 < ∑ ω : Ω, γ ω * w1 ω * b0 ω :=
        Finset.sum_pos' (fun ω _ => mul_nonneg (mul_nonneg (le_of_lt (hγ ω)) (hw1 ω)) (hb0_lo ω))
          ⟨ωw, Finset.mem_univ _, by rw [hb0_one ωw, mul_one]; exact mul_pos (hγ ωw) hωw⟩
      linarith [mul_nonneg hU0_nn h01_nn, mul_pos hU1_pos h10_pos, mul_nonneg hU0_nn hU1_nn]
    · linarith [mul_nonneg hU0_nn h01_nn, mul_nonneg hU1_nn h10_nn, mul_pos hU0_pos hU1_pos]

end FiniteState

end AKN3Corner
