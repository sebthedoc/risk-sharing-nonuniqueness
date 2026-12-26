import Mathlib

/-!
# Anthropelos & Kardaras (2017): Unconditional `det(J_r) > 0` for Symmetric `n = 3`
  (`δ = (1/3, 1/3, 1/3)`) on ALL Finite State Spaces `Ω`

Self-contained Lean 4.36 + Mathlib formalization proving **unconditional strict positivity**
`det(J_r) > 0` (hence local regularity / uniqueness) for the equal-risk-tolerance case
`n = 3, δ = (1/3, 1/3, 1/3)` on **every** finite state space `Ω` (`[Fintype Ω]`).

## Main Theorems

1. **`sym_n3_pointwise_quad_pos`**:
   For every interior state allocation `w : Fin 3 → ℝ` (`w_i > 0`, `w_0 + w_1 + w_2 = 2`)
   and every nonzero tangent vector `v : Fin 3 → ℝ` (`v_0 + v_1 + v_2 = 0`),
   the single-state Jacobian operator
   $$M_{ij}(u) = \delta_{ij} b_i + \frac{(u_i - 1 - b_i / 3) b_j}{S}$$
   satisfies `vᵀ M(u) v > 0` **pointwise** (strict positive definiteness of `sym(M_r(u))`).
2. **`sym_n3_detJr_pos`**:
   **Flagship Theorem.** For every finite state space `Ω` (`[Fintype Ω]`), `q_ω > 0`,
   `∑_ω q_ω = 1`, `w_{i,ω} > 0`, `∑_i w_{i,ω} = 2`, and `∑_ω q_ω w_{i,ω} = 2/3`
   at `δ = (1/3, 1/3, 1/3)`:
   $$\det(J_r) > 0.$$
3. **`sym_n3_tr_Mr_ge_four_thirds`** & **`sym_n3_tr_Jr_ge_four_thirds`**:
   Pointwise and aggregate trace lower bound `tr(J_r) ≥ 4/3`.
4. **`sym_n3_tr_B_nonneg`**:
   `B_{00} + B_{11} + B_{22} = ∑_ω q_ω (2 / S_ω - 3) ≥ 0` for every finite `Ω`.
-/

namespace AKN3Sym

/-- Symmetric risk tolerance vector `δ = (1/3, 1/3, 1/3)`. -/
noncomputable def deltaSym : Fin 3 → ℝ := fun _ => (1 : ℝ) / 3

/-- Restricted 2×2 Jacobian determinant in the basis `{e_0 - e_2, e_1 - e_2}`. -/
def detJr (J : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (J 0 0 - J 0 2) * (J 1 1 - J 1 2) - (J 0 1 - J 0 2) * (J 1 0 - J 1 2)

/-- Strict positive definiteness of a 2×2 quadratic form implies positive determinant. -/
theorem det2_pos_of_quad_pos (a b c d : ℝ)
    (hquad : ∀ z0 z1 : ℝ, z0 ≠ 0 ∨ z1 ≠ 0 →
      0 < a * z0 ^ 2 + (b + c) * z0 * z1 + d * z1 ^ 2) :
    0 < a * d - b * c := by
  have ha : 0 < a := by
    have := hquad 1 0 (Or.inl one_ne_zero)
    linarith
  have hsym : 0 < a * d - ((b + c) / 2) ^ 2 := by
    have := hquad (-(b + c) / 2) a (Or.inr (ne_of_gt ha))
    have hrewrite :
        a * (-(b + c) / 2) ^ 2 + (b + c) * (-(b + c) / 2) * a + d * a ^ 2 =
        a * (a * d - ((b + c) / 2) ^ 2) := by ring
    rw [hrewrite] at this
    exact (mul_pos_iff_of_pos_left ha).mp this
  have hdet : a * d - b * c = (a * d - ((b + c) / 2) ^ 2) + ((b - c) / 2) ^ 2 := by ring
  rw [hdet]
  have hsq : 0 ≤ ((b - c) / 2) ^ 2 := sq_nonneg _
  linarith

/-- If a 3×3 matrix `J` has zero column sums and `vᵀ J v > 0` for every nonzero `v ∈ 1⊥`,
    then `detJr J > 0`. -/
theorem detJr_pos_of_quad_pos (J : Fin 3 → Fin 3 → ℝ)
    (hc0 : J 0 0 + J 1 0 + J 2 0 = 0)
    (hc1 : J 0 1 + J 1 1 + J 2 1 = 0)
    (hc2 : J 0 2 + J 1 2 + J 2 2 = 0)
    (hquad : ∀ v : Fin 3 → ℝ,
      v 0 + v 1 + v 2 = 0 →
      (v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0) →
      0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * J i j * v j) :
    0 < detJr J := by
  let k00 := 2 * (J 0 0 - J 0 2) + (J 1 0 - J 1 2)
  let k01 := 2 * (J 0 1 - J 0 2) + (J 1 1 - J 1 2)
  let k10 := (J 0 0 - J 0 2) + 2 * (J 1 0 - J 1 2)
  let k11 := (J 0 1 - J 0 2) + 2 * (J 1 1 - J 1 2)
  have hKdet : k00 * k11 - k01 * k10 = 3 * detJr J := by
    dsimp only [k00, k01, k10, k11, detJr]; ring
  have hKpos : 0 < k00 * k11 - k01 * k10 := by
    refine det2_pos_of_quad_pos k00 k01 k10 k11 fun z0 z1 hz => ?_
    let v : Fin 3 → ℝ := ![z0, z1, -z0 - z1]
    have hvsum : v 0 + v 1 + v 2 = 0 := by
      simp [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      rcases hz with h0 | h1
      · left; simpa [v] using h0
      · right; left; simpa [v] using h1
    have hq := hquad v hvsum hvne
    have hJ20 : J 2 0 = -J 0 0 - J 1 0 := by linarith
    have hJ21 : J 2 1 = -J 0 1 - J 1 1 := by linarith
    have hJ22 : J 2 2 = -J 0 2 - J 1 2 := by linarith
    have heq : ∑ i : Fin 3, ∑ j : Fin 3, v i * J i j * v j =
        k00 * z0 ^ 2 + (k01 + k10) * z0 * z1 + k11 * z1 ^ 2 := by
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, k00, k01, k10, k11]
      rw [hJ20, hJ21, hJ22]
      ring
    rwa [heq] at hq
  linarith

/-- Elementary Cauchy–Schwarz inequality for a weighted 3-term Laplacian:
    if `∑ a_k = 0`, `∑ v_k = 0`, `b_k > 0`, and `3 S = ∑ b_k`, then
    `(∑ a_k v_k)² ≤ (1 / (3 S)) * (∑ a_k² / b_k) * (∑_{i<j} b_i b_j (v_i - v_j)²)`. -/
theorem laplacian_dual_cs (b a v : Fin 3 → ℝ)
    (hb0 : 0 < b 0) (hb1 : 0 < b 1) (hb2 : 0 < b 2)
    (hasum : a 0 + a 1 + a 2 = 0) :
    let S3 := b 0 + b 1 + b 2
    let T1 := b 0 * b 1 * (v 0 - v 1) ^ 2 + b 1 * b 2 * (v 1 - v 2) ^ 2 + b 2 * b 0 * (v 2 - v 0) ^ 2
    (a 0 * v 0 + a 1 * v 1 + a 2 * v 2) ^ 2 ≤
      (a 0 ^ 2 / b 0 + a 1 ^ 2 / b 1 + a 2 ^ 2 / b 2) * T1 / S3 := by
  dsimp only
  have hS3 : 0 < b 0 + b 1 + b 2 := by linarith
  have hb0_ne : b 0 ≠ 0 := ne_of_gt hb0
  have hb1_ne : b 1 ≠ 0 := ne_of_gt hb1
  have hb2_ne : b 2 ≠ 0 := ne_of_gt hb2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun k : Fin 3 => a k / Real.sqrt (b k))
    (fun k : Fin 3 => Real.sqrt (b k) * (v k - (b 0 * v 0 + b 1 * v 1 + b 2 * v 2) / (b 0 + b 1 + b 2)))
  have hsqrt_pos : ∀ k : Fin 3, 0 < Real.sqrt (b k) := fun k => by
    fin_cases k
    · exact Real.sqrt_pos.mpr hb0
    · exact Real.sqrt_pos.mpr hb1
    · exact Real.sqrt_pos.mpr hb2
  have hlhs :
      ∑ k : Fin 3, (a k / Real.sqrt (b k)) *
        (Real.sqrt (b k) * (v k - (b 0 * v 0 + b 1 * v 1 + b 2 * v 2) / (b 0 + b 1 + b 2))) =
      a 0 * v 0 + a 1 * v 1 + a 2 * v 2 := by
    have hterm : ∀ k : Fin 3,
        (a k / Real.sqrt (b k)) *
          (Real.sqrt (b k) * (v k - (b 0 * v 0 + b 1 * v 1 + b 2 * v 2) / (b 0 + b 1 + b 2))) =
        a k * (v k - (b 0 * v 0 + b 1 * v 1 + b 2 * v 2) / (b 0 + b 1 + b 2)) := fun k => by
      have hsne := ne_of_gt (hsqrt_pos k)
      field_simp [hsne]
    simp only [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
    linear_combination -((b 0 * v 0 + b 1 * v 1 + b 2 * v 2) / (b 0 + b 1 + b 2)) * hasum
  have hr1 :
      ∑ k : Fin 3, (a k / Real.sqrt (b k)) ^ 2 = a 0 ^ 2 / b 0 + a 1 ^ 2 / b 1 + a 2 ^ 2 / b 2 := by
    simp only [Fin.sum_univ_three, div_pow, Real.sq_sqrt (le_of_lt hb0),
      Real.sq_sqrt (le_of_lt hb1), Real.sq_sqrt (le_of_lt hb2)]
  have hr2 :
      ∑ k : Fin 3,
        (Real.sqrt (b k) * (v k - (b 0 * v 0 + b 1 * v 1 + b 2 * v 2) / (b 0 + b 1 + b 2))) ^ 2 =
      (b 0 * b 1 * (v 0 - v 1) ^ 2 + b 1 * b 2 * (v 1 - v 2) ^ 2 + b 2 * b 0 * (v 2 - v 0) ^ 2) /
      (b 0 + b 1 + b 2) := by
    simp only [Fin.sum_univ_three, mul_pow, Real.sq_sqrt (le_of_lt hb0),
      Real.sq_sqrt (le_of_lt hb1), Real.sq_sqrt (le_of_lt hb2)]
    field_simp [ne_of_gt hS3]
    ring
  rw [hlhs, hr1, hr2] at hcs
  have heq :
      (a 0 ^ 2 / b 0 + a 1 ^ 2 / b 1 + a 2 ^ 2 / b 2) *
        ((b 0 * b 1 * (v 0 - v 1) ^ 2 + b 1 * b 2 * (v 1 - v 2) ^ 2 + b 2 * b 0 * (v 2 - v 0) ^ 2) /
          (b 0 + b 1 + b 2)) =
      (a 0 ^ 2 / b 0 + a 1 ^ 2 / b 1 + a 2 ^ 2 / b 2) *
        (b 0 * b 1 * (v 0 - v 1) ^ 2 + b 1 * b 2 * (v 1 - v 2) ^ 2 + b 2 * b 0 * (v 2 - v 0) ^ 2) /
        (b 0 + b 1 + b 2) := by ring
  linarith [hcs, heq]

/-- Abstract 1-shot Cauchy–Schwarz conclusion: given `T1 > 0` and dual norms
    `nx2, nb2 > 0`, `nxb` with `nx2 * nb2 < (2 + nxb)²`, we get `T1 + X * Y > 0`. -/
private lemma quad_pos_of_dual_disc (b p q v : Fin 3 → ℝ)
    (hb0 : 0 < b 0) (hb1 : 0 < b 1) (hb2 : 0 < b 2)
    (hpsum : p 0 + p 1 + p 2 = 0)
    (hqsum : q 0 + q 1 + q 2 = 0)
    (hT1_pos : 0 < b 0 * b 1 * (v 0 - v 1) ^ 2 + b 1 * b 2 * (v 1 - v 2) ^ 2 + b 2 * b 0 * (v 2 - v 0) ^ 2)
    (nx2 nb2 nxb : ℝ)
    (hnx2_def : nx2 = (p 0 ^ 2 / b 0 + p 1 ^ 2 / b 1 + p 2 ^ 2 / b 2) / (b 0 + b 1 + b 2))
    (hnb2_def : nb2 = (q 0 ^ 2 / b 0 + q 1 ^ 2 / b 1 + q 2 ^ 2 / b 2) / (b 0 + b 1 + b 2))
    (hnxb_def : nxb = (p 0 * q 0 / b 0 + p 1 * q 1 / b 1 + p 2 * q 2 / b 2) / (b 0 + b 1 + b 2))
    (hnx2_pos : 0 < nx2) (hnb2_pos : 0 < nb2)
    (h2nxb_pos : 0 < 2 + nxb)
    (hdisc : nx2 * nb2 < (2 + nxb) ^ 2) :
    0 < (b 0 * b 1 * (v 0 - v 1) ^ 2 + b 1 * b 2 * (v 1 - v 2) ^ 2 + b 2 * b 0 * (v 2 - v 0) ^ 2) +
        (p 0 * v 0 + p 1 * v 1 + p 2 * v 2) * (q 0 * v 0 + q 1 * v 1 + q 2 * v 2) := by
  let T1 := b 0 * b 1 * (v 0 - v 1) ^ 2 + b 1 * b 2 * (v 1 - v 2) ^ 2 + b 2 * b 0 * (v 2 - v 0) ^ 2
  let X := p 0 * v 0 + p 1 * v 1 + p 2 * v 2
  let Y := q 0 * v 0 + q 1 * v 1 + q 2 * v 2
  let s := Real.sqrt (Real.sqrt nb2 / Real.sqrt nx2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr
    (div_pos (Real.sqrt_pos.mpr hnb2_pos) (Real.sqrt_pos.mpr hnx2_pos))
  have hsne : s ≠ 0 := ne_of_gt hs_pos
  have hs2 : s ^ 2 = Real.sqrt nb2 / Real.sqrt nx2 :=
    Real.sq_sqrt (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let a : Fin 3 → ℝ := fun k => s * p k - (1 / s) * q k
  have hasum : a 0 + a 1 + a 2 = 0 := by
    dsimp only [a]; linear_combination s * hpsum - (1 / s) * hqsum
  have hcs := laplacian_dual_cs b a v hb0 hb1 hb2 hasum
  have hdot : a 0 * v 0 + a 1 * v 1 + a 2 * v 2 = s * X - (1 / s) * Y := by
    dsimp only [a, X, Y]; ring
  have hnorm : (a 0 ^ 2 / b 0 + a 1 ^ 2 / b 1 + a 2 ^ 2 / b 2) / (b 0 + b 1 + b 2) =
      s ^ 2 * nx2 - 2 * nxb + (1 / s ^ 2) * nb2 := by
    have hterm : ∀ k : Fin 3, a k ^ 2 / b k =
        s ^ 2 * (p k ^ 2 / b k) - 2 * (p k * q k / b k) + (1 / s ^ 2) * (q k ^ 2 / b k) :=
      fun k => by dsimp only [a]; field_simp [hsne]; ring
    rw [hterm 0, hterm 1, hterm 2, hnx2_def, hnb2_def, hnxb_def]
    ring
  have hnorm_val : s ^ 2 * nx2 - 2 * nxb + (1 / s ^ 2) * nb2 =
      2 * (Real.sqrt nx2 * Real.sqrt nb2 - nxb) := by
    rw [hs2]
    have hsnx : Real.sqrt nx2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnx2_pos)
    have hsnb : Real.sqrt nb2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnb2_pos)
    have h1 : Real.sqrt nb2 / Real.sqrt nx2 * nx2 = Real.sqrt nx2 * Real.sqrt nb2 := by
      have : nx2 = Real.sqrt nx2 * Real.sqrt nx2 := (Real.mul_self_sqrt (le_of_lt hnx2_pos)).symm
      calc Real.sqrt nb2 / Real.sqrt nx2 * nx2
        _ = Real.sqrt nb2 / Real.sqrt nx2 * (Real.sqrt nx2 * Real.sqrt nx2) := by rw [← this]
        _ = Real.sqrt nx2 * Real.sqrt nb2 := by field_simp [hsnx]
    have h2 : 1 / (Real.sqrt nb2 / Real.sqrt nx2) * nb2 = Real.sqrt nx2 * Real.sqrt nb2 := by
      have : nb2 = Real.sqrt nb2 * Real.sqrt nb2 := (Real.mul_self_sqrt (le_of_lt hnb2_pos)).symm
      calc 1 / (Real.sqrt nb2 / Real.sqrt nx2) * nb2
        _ = Real.sqrt nx2 / Real.sqrt nb2 * (Real.sqrt nb2 * Real.sqrt nb2) := by
              rw [← this]; field_simp [hsnb, hsnx]
        _ = Real.sqrt nx2 * Real.sqrt nb2 := by field_simp [hsnb]
    linarith
  have hcs' : (s * X - (1 / s) * Y) ^ 2 ≤ 2 * (Real.sqrt nx2 * Real.sqrt nb2 - nxb) * T1 := by
    rw [hdot] at hcs
    have h1 : (s * X - (1 / s) * Y) ^ 2 ≤
        ((a 0 ^ 2 / b 0 + a 1 ^ 2 / b 1 + a 2 ^ 2 / b 2) / (b 0 + b 1 + b 2)) * T1 := by
      calc (s * X - (1 / s) * Y) ^ 2
        _ ≤ (a 0 ^ 2 / b 0 + a 1 ^ 2 / b 1 + a 2 ^ 2 / b 2) * T1 / (b 0 + b 1 + b 2) := hcs
        _ = ((a 0 ^ 2 / b 0 + a 1 ^ 2 / b 1 + a 2 ^ 2 / b 2) / (b 0 + b 1 + b 2)) * T1 := by ring
    rwa [hnorm, hnorm_val] at h1
  have hXY : -(1 / 4) * (s * X - (1 / s) * Y) ^ 2 ≤ X * Y := by
    have hsq : 0 ≤ (s * X + (1 / s) * Y) ^ 2 := sq_nonneg _
    have hid : X * Y = (1 / 4) * (s * X + (1 / s) * Y) ^ 2 - (1 / 4) * (s * X - (1 / s) * Y) ^ 2 := by
      field_simp [hsne]; ring
    linarith
  have hsqrt_lt : Real.sqrt nx2 * Real.sqrt nb2 < 2 + nxb := by
    rw [← Real.sqrt_mul (le_of_lt hnx2_pos)]
    exact (Real.sqrt_lt' h2nxb_pos).mpr hdisc
  have hgap : 0 < (2 + nxb - Real.sqrt nx2 * Real.sqrt nb2) / 2 := by linarith
  have hfinal : (2 + nxb - Real.sqrt nx2 * Real.sqrt nb2) / 2 * T1 ≤ T1 + X * Y := by linarith
  exact lt_of_lt_of_le (mul_pos hgap hT1_pos) hfinal

set_option maxHeartbeats 600000 in
/-- **Core Pointwise Theorem:** For every interior state allocation `w_i > 0` (`∑ w_i = 2`)
    and every nonzero tangent vector `v ∈ 1⊥`, the symmetric part of the single-state
    Jacobian operator `M(u)` at `δ = (1/3, 1/3, 1/3)` is **strictly positive definite**:
    `vᵀ M(u) v > 0`. -/
theorem sym_n3_pointwise_quad_pos (w v : Fin 3 → ℝ)
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) (hw2 : 0 < w 2)
    (hwsum : w 0 + w 1 + w 2 = 2)
    (hvsum : v 0 + v 1 + v 2 = 0)
    (hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0) :
    let u : Fin 3 → ℝ := fun i => w i + 1 / 3
    let b : Fin 3 → ℝ := fun i => w i / u i
    let S : ℝ := (b 0 + b 1 + b 2) / 3
    let M : Fin 3 → Fin 3 → ℝ := fun i j =>
      (if i = j then b i else 0) + (u i - 1 - b i / 3) * b j / S
    0 < ∑ i : Fin 3, ∑ j : Fin 3, v i * M i j * v j := by
  dsimp only
  set t : Fin 3 → ℝ := fun i => 3 * w i
  have ht0 : 0 < t 0 := by dsimp only [t]; linarith
  have ht1 : 0 < t 1 := by dsimp only [t]; linarith
  have ht2 : 0 < t 2 := by dsimp only [t]; linarith
  have htsum : t 0 + t 1 + t 2 = 6 := by dsimp only [t]; linarith
  set x : Fin 3 → ℝ := fun i => t i + 1
  have hx0 : 0 < x 0 := by dsimp only [x]; linarith
  have hx1 : 0 < x 1 := by dsimp only [x]; linarith
  have hx2 : 0 < x 2 := by dsimp only [x]; linarith
  set b : Fin 3 → ℝ := fun i => w i / (w i + 1 / 3)
  have ht_pos : ∀ i : Fin 3, 0 < t i := fun i => by fin_cases i <;> assumption
  have hx_pos : ∀ i : Fin 3, 0 < x i := fun i => by fin_cases i <;> assumption
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i => by fin_cases i <;> assumption
  have hb_eq : ∀ i : Fin 3, b i = t i / x i := fun i => by
    dsimp only [b, t, x]
    have hne : w i + 1 / 3 ≠ 0 := by linarith [hw_pos i]
    have hne2 : 3 * w i + 1 ≠ 0 := by linarith [hw_pos i]
    field_simp [hne, hne2]
  have hb0 : 0 < b 0 := by rw [hb_eq 0]; exact div_pos ht0 hx0
  have hb1 : 0 < b 1 := by rw [hb_eq 1]; exact div_pos ht1 hx1
  have hb2 : 0 < b 2 := by rw [hb_eq 2]; exact div_pos ht2 hx2
  set S : ℝ := (b 0 + b 1 + b 2) / 3
  have hS_pos : 0 < S := by dsimp only [S]; linarith
  -- Upper bound S ≤ 2/3 by AM-HM on x_0 + x_1 + x_2 = 9
  have hS_le : S ≤ 2 / 3 := by
    have hxsum : x 0 + x 1 + x 2 = 9 := by dsimp only [x]; linarith
    have hsum_inv : 1 ≤ 1 / x 0 + 1 / x 1 + 1 / x 2 := by
      have h1 : 9 ≤ (x 0 + x 1 + x 2) * (1 / x 0 + 1 / x 1 + 1 / x 2) := by
        have hpos01 : 0 ≤ (x 0 - x 1) ^ 2 / (x 0 * x 1) := by positivity
        have hpos12 : 0 ≤ (x 1 - x 2) ^ 2 / (x 1 * x 2) := by positivity
        have hpos20 : 0 ≤ (x 2 - x 0) ^ 2 / (x 2 * x 0) := by positivity
        have hid : (x 0 + x 1 + x 2) * (1 / x 0 + 1 / x 1 + 1 / x 2) - 9 =
            (x 0 - x 1) ^ 2 / (x 0 * x 1) + (x 1 - x 2) ^ 2 / (x 1 * x 2) +
            (x 2 - x 0) ^ 2 / (x 2 * x 0) := by
          field_simp [ne_of_gt hx0, ne_of_gt hx1, ne_of_gt hx2]
          ring
        linarith
      rw [hxsum] at h1
      linarith
    have hS_eq : S = 1 - (1 / x 0 + 1 / x 1 + 1 / x 2) / 3 := by
      dsimp only [S]
      rw [hb_eq 0, hb_eq 1, hb_eq 2]
      dsimp only [x]
      field_simp [ne_of_gt hx0, ne_of_gt hx1, ne_of_gt hx2]
      ring
    linarith
  -- Express 3S * vᵀ M v = T1 + X * Y
  set T1 : ℝ := b 0 * b 1 * (v 0 - v 1) ^ 2 + b 1 * b 2 * (v 1 - v 2) ^ 2 + b 2 * b 0 * (v 2 - v 0) ^ 2
  have hT1_pos : 0 < T1 := by
    dsimp only [T1]
    have h01 : 0 ≤ b 0 * b 1 * (v 0 - v 1) ^ 2 := by positivity
    have h12 : 0 ≤ b 1 * b 2 * (v 1 - v 2) ^ 2 := by positivity
    have h20 : 0 ≤ b 2 * b 0 * (v 2 - v 0) ^ 2 := by positivity
    by_contra h
    push Not at h
    have h01z : v 0 = v 1 := by
      have : b 0 * b 1 * (v 0 - v 1) ^ 2 = 0 := by linarith
      have : (v 0 - v 1) ^ 2 = 0 := (mul_eq_zero.mp this).resolve_left (ne_of_gt (mul_pos hb0 hb1))
      linarith [sq_eq_zero_iff.mp this]
    have h12z : v 1 = v 2 := by
      have : b 1 * b 2 * (v 1 - v 2) ^ 2 = 0 := by linarith
      have : (v 1 - v 2) ^ 2 = 0 := (mul_eq_zero.mp this).resolve_left (ne_of_gt (mul_pos hb1 hb2))
      linarith [sq_eq_zero_iff.mp this]
    have hv0z : v 0 = 0 := by linarith
    have hv1z : v 1 = 0 := by linarith
    have hv2z : v 2 = 0 := by linarith
    rcases hvne with hne | hne | hne <;> contradiction
  set X : ℝ := (x 0 - 3) * v 0 + (x 1 - 3) * v 1 + (x 2 - 3) * v 2
  set Y : ℝ := (b 0 - S) * v 0 + (b 1 - S) * v 1 + (b 2 - S) * v 2
  have hquad_eq :
      3 * S * (∑ i : Fin 3, ∑ j : Fin 3, v i *
        ((if i = j then b i else 0) + (w i + 1 / 3 - 1 - b i / 3) * b j / S) * v j) =
      T1 + X * Y := by
    have hSne : S ≠ 0 := ne_of_gt hS_pos
    simp only [Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq]
    have hX_eq : X = 3 * ((w 0 + 1 / 3 - 1) * v 0 + (w 1 + 1 / 3 - 1) * v 1 +
        (w 2 + 1 / 3 - 1) * v 2) := by
      dsimp only [X, x, t]; ring
    have hY_eq : Y = b 0 * v 0 + b 1 * v 1 + b 2 * v 2 := by
      dsimp only [Y]; linear_combination -S * hvsum
    rw [hX_eq, hY_eq]
    dsimp only [T1, S]
    field_simp [hSne]
    ring
  suffices hgoal : 0 < T1 + X * Y by
    have : 0 < 3 * S * (∑ i : Fin 3, ∑ j : Fin 3, v i *
        ((if i = j then b i else 0) + (w i + 1 / 3 - 1 - b i / 3) * b j / S) * v j) := by
      rwa [hquad_eq]
    have h3S : 0 < 3 * S := by linarith
    exact (mul_pos_iff_of_pos_left h3S).mp this
  -- Dual-norm quantities in terms of H = (1/3)∑ 1/t_i and Q = (1/3)∑ t_i^2
  set H : ℝ := (1 / t 0 + 1 / t 1 + 1 / t 2) / 3
  set Q : ℝ := (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2) / 3
  set nx2 : ℝ := ((x 0 - 3) ^ 2 / b 0 + (x 1 - 3) ^ 2 / b 1 + (x 2 - 3) ^ 2 / b 2) / (3 * S)
  set nb2 : ℝ := ((b 0 - S) ^ 2 / b 0 + (b 1 - S) ^ 2 / b 1 + (b 2 - S) ^ 2 / b 2) / (3 * S)
  set nxb : ℝ := ((x 0 - 3) * (b 0 - S) / b 0 + (x 1 - 3) * (b 1 - S) / b 1 +
      (x 2 - 3) * (b 2 - S) / b 2) / (3 * S)
  have hinv_b : ∀ i : Fin 3, 1 / b i = 1 + 1 / t i := fun i => by
    rw [hb_eq i]
    have htne : t i ≠ 0 := ne_of_gt (ht_pos i)
    have hxne : x i ≠ 0 := ne_of_gt (hx_pos i)
    dsimp only [x] at hxne ⊢
    field_simp [htne, hxne]
  have hnx2_eq : nx2 = (Q - 6 + 4 * H) / S := by
    have hS3ne : 3 * S ≠ 0 := by linarith
    have hSne : S ≠ 0 := ne_of_gt hS_pos
    have hnum : (x 0 - 3) ^ 2 / b 0 + (x 1 - 3) ^ 2 / b 1 + (x 2 - 3) ^ 2 / b 2 =
        3 * (Q - 6 + 4 * H) := by
      have h0 : (x 0 - 3) ^ 2 / b 0 = (t 0 - 2) ^ 2 * (1 + 1 / t 0) := by
        rw [div_eq_mul_one_div, hinv_b 0]; dsimp only [x]; ring
      have h1 : (x 1 - 3) ^ 2 / b 1 = (t 1 - 2) ^ 2 * (1 + 1 / t 1) := by
        rw [div_eq_mul_one_div, hinv_b 1]; dsimp only [x]; ring
      have h2 : (x 2 - 3) ^ 2 / b 2 = (t 2 - 2) ^ 2 * (1 + 1 / t 2) := by
        rw [div_eq_mul_one_div, hinv_b 2]; dsimp only [x]; ring
      rw [h0, h1, h2]
      dsimp only [Q, H]
      have ht0ne := ne_of_gt ht0
      have ht1ne := ne_of_gt ht1
      have ht2ne := ne_of_gt ht2
      field_simp [ht0ne, ht1ne, ht2ne]
      linear_combination -3 * (t 0 * t 1 * t 2) * htsum
    dsimp only [nx2]
    rw [hnum]
    field_simp [hSne]
  have hnb2_eq : nb2 = S * (1 + H) - 1 := by
    have hSne : S ≠ 0 := ne_of_gt hS_pos
    have hnum : (b 0 - S) ^ 2 / b 0 + (b 1 - S) ^ 2 / b 1 + (b 2 - S) ^ 2 / b 2 =
        3 * S * (S * (1 + H) - 1) := by
      have h0 : (b 0 - S) ^ 2 / b 0 = b 0 - 2 * S + S ^ 2 * (1 + 1 / t 0) := by
        have hbne := ne_of_gt hb0
        have hi := hinv_b 0
        calc (b 0 - S) ^ 2 / b 0 = b 0 - 2 * S + S ^ 2 * (1 / b 0) := by field_simp [hbne]; ring
          _ = b 0 - 2 * S + S ^ 2 * (1 + 1 / t 0) := by rw [hi]
      have h1 : (b 1 - S) ^ 2 / b 1 = b 1 - 2 * S + S ^ 2 * (1 + 1 / t 1) := by
        have hbne := ne_of_gt hb1
        have hi := hinv_b 1
        calc (b 1 - S) ^ 2 / b 1 = b 1 - 2 * S + S ^ 2 * (1 / b 1) := by field_simp [hbne]; ring
          _ = b 1 - 2 * S + S ^ 2 * (1 + 1 / t 1) := by rw [hi]
      have h2 : (b 2 - S) ^ 2 / b 2 = b 2 - 2 * S + S ^ 2 * (1 + 1 / t 2) := by
        have hbne := ne_of_gt hb2
        have hi := hinv_b 2
        calc (b 2 - S) ^ 2 / b 2 = b 2 - 2 * S + S ^ 2 * (1 / b 2) := by field_simp [hbne]; ring
          _ = b 2 - 2 * S + S ^ 2 * (1 + 1 / t 2) := by rw [hi]
      rw [h0, h1, h2]
      dsimp only [S, H]
      ring
    dsimp only [nb2]
    rw [hnum]
    field_simp [hSne]
  have hnxb_eq : nxb = 2 * H - 1 := by
    have hSne : S ≠ 0 := ne_of_gt hS_pos
    have hnum : (x 0 - 3) * (b 0 - S) / b 0 + (x 1 - 3) * (b 1 - S) / b 1 +
        (x 2 - 3) * (b 2 - S) / b 2 = 3 * S * (2 * H - 1) := by
      have h0 : (x 0 - 3) * (b 0 - S) / b 0 = (t 0 - 2) - S * (t 0 - 2) * (1 + 1 / t 0) := by
        have hbne := ne_of_gt hb0
        have hi := hinv_b 0
        calc (x 0 - 3) * (b 0 - S) / b 0 = (x 0 - 3) - S * (x 0 - 3) * (1 / b 0) := by
              field_simp [hbne]
          _ = (t 0 - 2) - S * (t 0 - 2) * (1 + 1 / t 0) := by rw [hi]; dsimp only [x]; ring
      have h1 : (x 1 - 3) * (b 1 - S) / b 1 = (t 1 - 2) - S * (t 1 - 2) * (1 + 1 / t 1) := by
        have hbne := ne_of_gt hb1
        have hi := hinv_b 1
        calc (x 1 - 3) * (b 1 - S) / b 1 = (x 1 - 3) - S * (x 1 - 3) * (1 / b 1) := by
              field_simp [hbne]
          _ = (t 1 - 2) - S * (t 1 - 2) * (1 + 1 / t 1) := by rw [hi]; dsimp only [x]; ring
      have h2 : (x 2 - 3) * (b 2 - S) / b 2 = (t 2 - 2) - S * (t 2 - 2) * (1 + 1 / t 2) := by
        have hbne := ne_of_gt hb2
        have hi := hinv_b 2
        calc (x 2 - 3) * (b 2 - S) / b 2 = (x 2 - 3) - S * (x 2 - 3) * (1 / b 2) := by
              field_simp [hbne]
          _ = (t 2 - 2) - S * (t 2 - 2) * (1 + 1 / t 2) := by rw [hi]; dsimp only [x]; ring
      rw [h0, h1, h2]
      dsimp only [H]
      have ht0ne := ne_of_gt ht0
      have ht1ne := ne_of_gt ht1
      have ht2ne := ne_of_gt ht2
      field_simp [ht0ne, ht1ne, ht2ne]
      linear_combination (1 - S) * (t 0 * t 1 * t 2) * htsum
    dsimp only [nxb]
    rw [hnum]
    field_simp [hSne]
  -- Key strict inequality: (2 + nxb)^2 > nx2 * nb2
  have hH_ge : (1 : ℝ) / 2 ≤ H := by
    dsimp only [H]
    have h1 : 9 ≤ (t 0 + t 1 + t 2) * (1 / t 0 + 1 / t 1 + 1 / t 2) := by
      have h01 : 0 ≤ (t 0 - t 1) ^ 2 / (t 0 * t 1) := by positivity
      have h12 : 0 ≤ (t 1 - t 2) ^ 2 / (t 1 * t 2) := by positivity
      have h20 : 0 ≤ (t 2 - t 0) ^ 2 / (t 2 * t 0) := by positivity
      have hid : (t 0 + t 1 + t 2) * (1 / t 0 + 1 / t 1 + 1 / t 2) - 9 =
          (t 0 - t 1) ^ 2 / (t 0 * t 1) + (t 1 - t 2) ^ 2 / (t 1 * t 2) +
          (t 2 - t 0) ^ 2 / (t 2 * t 0) := by
        field_simp [ne_of_gt ht0, ne_of_gt ht1, ne_of_gt ht2]
        ring
      linarith
    rw [htsum] at h1
    linarith
  have hQ_ge : (4 : ℝ) ≤ Q := by
    dsimp only [Q]
    have hsq : 0 ≤ (t 0 - t 1) ^ 2 + (t 1 - t 2) ^ 2 + (t 2 - t 0) ^ 2 := by positivity
    have hsum_sq : (t 0 + t 1 + t 2) ^ 2 = 36 := by rw [htsum]; norm_num
    linarith
  have hQ_lt : Q < 12 := by
    dsimp only [Q]
    have hp : 0 < t 0 * t 1 + t 1 * t 2 + t 2 * t 0 := by positivity
    have hsum_sq : (t 0 + t 1 + t 2) ^ 2 = 36 := by rw [htsum]; norm_num
    linarith
  have h2nxb_pos : 0 < 2 + nxb := by rw [hnxb_eq]; linarith
  have hdisc : nx2 * nb2 < (2 + nxb) ^ 2 := by
    rw [hnx2_eq, hnb2_eq, hnxb_eq]
    have hSne : S ≠ 0 := ne_of_gt hS_pos
    have hstep1 : (2 * H + 1) ^ 2 - (Q - 6 + 4 * H) / S * (S * (1 + H) - 1) =
        (4 * H + Q - 6) / S + (6 - Q) * (H + 1) + 1 := by
      field_simp [hSne]
      ring
    have hcoeff : 0 ≤ 4 * H + Q - 6 := by linarith
    have hinvS : (3 : ℝ) / 2 ≤ 1 / S := by
      rw [le_div_iff₀ hS_pos]
      linarith
    have hstep2 : (3 / 2) * (4 * H + Q - 6) ≤ (4 * H + Q - 6) / S := by
      have hm := mul_le_mul_of_nonneg_left hinvS hcoeff
      have h1 : (4 * H + Q - 6) * (3 / 2) = (3 / 2) * (4 * H + Q - 6) := by ring
      have h2 : (4 * H + Q - 6) * (1 / S) = (4 * H + Q - 6) / S := by ring
      linarith
    have hstep3 : (3 / 2) * (4 * H + Q - 6) + (6 - Q) * (H + 1) + 1 =
        H * (12 - Q) + (Q / 2 - 2) := by ring
    have hpos_final : 0 < H * (12 - Q) + (Q / 2 - 2) := by
      have h1 : 0 < H * (12 - Q) := mul_pos (by linarith) (by linarith)
      linarith
    linarith
  -- Apply Cauchy–Schwarz to a_k = s (x_k - 3) - s⁻¹ (b_k - S)
  have hnx2_nn : 0 ≤ nx2 := by dsimp only [nx2]; positivity
  have hnb2_nn : 0 ≤ nb2 := by dsimp only [nb2]; positivity
  by_cases hzero : nx2 = 0 ∨ nb2 = 0
  · rcases hzero with hnxz | hnbz
    · have h0 : (x 0 - 3) ^ 2 / b 0 = 0 := by
        have hsum0 : (x 0 - 3) ^ 2 / b 0 + (x 1 - 3) ^ 2 / b 1 + (x 2 - 3) ^ 2 / b 2 = 0 := by
          dsimp only [nx2] at hnxz
          have := (div_eq_zero_iff.mp hnxz).resolve_right (by linarith)
          exact this
        have p0 : 0 ≤ (x 0 - 3) ^ 2 / b 0 := by positivity
        have p1 : 0 ≤ (x 1 - 3) ^ 2 / b 1 := by positivity
        have p2 : 0 ≤ (x 2 - 3) ^ 2 / b 2 := by positivity
        linarith
      have h1 : (x 1 - 3) ^ 2 / b 1 = 0 := by
        have hsum0 : (x 0 - 3) ^ 2 / b 0 + (x 1 - 3) ^ 2 / b 1 + (x 2 - 3) ^ 2 / b 2 = 0 := by
          dsimp only [nx2] at hnxz
          exact (div_eq_zero_iff.mp hnxz).resolve_right (by linarith)
        have p0 : 0 ≤ (x 0 - 3) ^ 2 / b 0 := by positivity
        have p1 : 0 ≤ (x 1 - 3) ^ 2 / b 1 := by positivity
        have p2 : 0 ≤ (x 2 - 3) ^ 2 / b 2 := by positivity
        linarith
      have h2 : (x 2 - 3) ^ 2 / b 2 = 0 := by
        have hsum0 : (x 0 - 3) ^ 2 / b 0 + (x 1 - 3) ^ 2 / b 1 + (x 2 - 3) ^ 2 / b 2 = 0 := by
          dsimp only [nx2] at hnxz
          exact (div_eq_zero_iff.mp hnxz).resolve_right (by linarith)
        have p0 : 0 ≤ (x 0 - 3) ^ 2 / b 0 := by positivity
        have p1 : 0 ≤ (x 1 - 3) ^ 2 / b 1 := by positivity
        have p2 : 0 ≤ (x 2 - 3) ^ 2 / b 2 := by positivity
        linarith
      have hx0e : x 0 - 3 = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hb0))
      have hx1e : x 1 - 3 = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h1).resolve_right (ne_of_gt hb1))
      have hx2e : x 2 - 3 = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h2).resolve_right (ne_of_gt hb2))
      have hXz : X = 0 := by dsimp only [X]; rw [hx0e, hx1e, hx2e]; ring
      rw [hXz, zero_mul, add_zero]; exact hT1_pos
    · have hsum0 : (b 0 - S) ^ 2 / b 0 + (b 1 - S) ^ 2 / b 1 + (b 2 - S) ^ 2 / b 2 = 0 := by
        dsimp only [nb2] at hnbz
        exact (div_eq_zero_iff.mp hnbz).resolve_right (by linarith)
      have p0 : 0 ≤ (b 0 - S) ^ 2 / b 0 := by positivity
      have p1 : 0 ≤ (b 1 - S) ^ 2 / b 1 := by positivity
      have p2 : 0 ≤ (b 2 - S) ^ 2 / b 2 := by positivity
      have hb0e : b 0 - S = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right (ne_of_gt hb0))
      have hb1e : b 1 - S = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right (ne_of_gt hb1))
      have hb2e : b 2 - S = 0 := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right (ne_of_gt hb2))
      have hYz : Y = 0 := by dsimp only [Y]; rw [hb0e, hb1e, hb2e]; ring
      rw [hYz, mul_zero, add_zero]; exact hT1_pos
  · push Not at hzero
    have hnx2_pos : 0 < nx2 := lt_of_le_of_ne hnx2_nn (Ne.symm hzero.1)
    have hnb2_pos : 0 < nb2 := lt_of_le_of_ne hnb2_nn (Ne.symm hzero.2)
    have h3S : b 0 + b 1 + b 2 = 3 * S := by dsimp only [S]; ring
    exact quad_pos_of_dual_disc b (fun k => x k - 3) (fun k => b k - S) v
      hb0 hb1 hb2
      (by dsimp only [x]; linarith)
      (by dsimp only [S]; ring)
      hT1_pos nx2 nb2 nxb
      (by dsimp only [nx2]; rw [h3S])
      (by dsimp only [nb2]; rw [h3S])
      (by dsimp only [nxb]; rw [h3S])
      hnx2_pos hnb2_pos h2nxb_pos hdisc

/-- **Bonus Pointwise Trace Lower Bound:** `tr(M_r(u)) ≥ 4/3` for every interior state
    allocation `w_i > 0` (`∑ w_i = 2`) at `δ = (1/3, 1/3, 1/3)`. -/
theorem sym_n3_tr_Mr_ge_four_thirds (w : Fin 3 → ℝ)
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) (hw2 : 0 < w 2)
    (hwsum : w 0 + w 1 + w 2 = 2) :
    let u : Fin 3 → ℝ := fun i => w i + 1 / 3
    let b : Fin 3 → ℝ := fun i => w i / u i
    let S : ℝ := (b 0 + b 1 + b 2) / 3
    (4 : ℝ) / 3 ≤ 3 * S - 3 + (2 - (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) / 3) / S := by
  dsimp only
  set u : Fin 3 → ℝ := fun i => w i + 1 / 3
  have hu0 : 0 < u 0 := by dsimp only [u]; linarith
  have hu1 : 0 < u 1 := by dsimp only [u]; linarith
  have hu2 : 0 < u 2 := by dsimp only [u]; linarith
  have husum : u 0 + u 1 + u 2 = 3 := by dsimp only [u]; linarith
  set b : Fin 3 → ℝ := fun i => w i / u i
  have hb0 : 0 < b 0 := div_pos hw0 hu0
  have hb1 : 0 < b 1 := div_pos hw1 hu1
  have hb2 : 0 < b 2 := div_pos hw2 hu2
  set S : ℝ := (b 0 + b 1 + b 2) / 3
  have hS_pos : 0 < S := by dsimp only [S]; linarith
  set x0 := 1 - b 0
  set x1 := 1 - b 1
  set x2 := 1 - b 2
  have hx0 : x0 = 1 / (3 * u 0) := by
    dsimp only [x0, b, u]
    field_simp [ne_of_gt hu0]
    ring
  have hx1 : x1 = 1 / (3 * u 1) := by
    dsimp only [x1, b, u]
    field_simp [ne_of_gt hu1]
    ring
  have hx2 : x2 = 1 / (3 * u 2) := by
    dsimp only [x2, b, u]
    field_simp [ne_of_gt hu2]
    ring
  set e1 := x0 + x1 + x2
  set e2 := x0 * x1 + x1 * x2 + x2 * x0
  -- AM-HM: e1 ≥ 1
  have he1 : 1 ≤ e1 := by
    have h01 : 0 ≤ (u 0 - u 1) ^ 2 / (u 0 * u 1) := by positivity
    have h12 : 0 ≤ (u 1 - u 2) ^ 2 / (u 1 * u 2) := by positivity
    have h20 : 0 ≤ (u 2 - u 0) ^ 2 / (u 2 * u 0) := by positivity
    have hid : (u 0 + u 1 + u 2) * (1 / u 0 + 1 / u 1 + 1 / u 2) - 9 =
        (u 0 - u 1) ^ 2 / (u 0 * u 1) + (u 1 - u 2) ^ 2 / (u 1 * u 2) +
        (u 2 - u 0) ^ 2 / (u 2 * u 0) := by
      field_simp [ne_of_gt hu0, ne_of_gt hu1, ne_of_gt hu2]
      ring
    have he1_eq : e1 = (1 / u 0 + 1 / u 1 + 1 / u 2) / 3 := by
      dsimp only [e1]; rw [hx0, hx1, hx2]; ring
    rw [husum] at hid
    linarith
  -- AM-GM: u0 * u1 * u2 ≤ 1, hence e2 = 1/(3 u0 u1 u2) ≥ 1/3
  have he2 : (1 : ℝ) / 3 ≤ e2 := by
    have hprod_le : u 0 * u 1 * u 2 ≤ 1 := by
      have hgm : (u 0 * u 1 * u 2) ≤ ((u 0 + u 1 + u 2) / 3) ^ 3 := by
        have h1 : 0 ≤ u 0 * (u 1 - u 2) ^ 2 + u 1 * (u 2 - u 0) ^ 2 + u 2 * (u 0 - u 1) ^ 2 := by
          positivity
        have h2 : 0 ≤ (u 0 - u 1) ^ 2 * (u 0 + u 1 + u 2) +
            (u 1 - u 2) ^ 2 * (u 0 + u 1 + u 2) + (u 2 - u 0) ^ 2 * (u 0 + u 1 + u 2) := by
          positivity
        nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 1 - u 2), sq_nonneg (u 2 - u 0)]
      rw [husum] at hgm
      norm_num at hgm
      exact hgm
    have he2_eq : e2 = 1 / (3 * u 0 * u 1 * u 2) := by
      dsimp only [e2]; rw [hx0, hx1, hx2]
      field_simp [ne_of_gt hu0, ne_of_gt hu1, ne_of_gt hu2]
      linarith
    rw [he2_eq]
    have hden_pos : 0 < 3 * u 0 * u 1 * u 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    linarith
  -- Exact identity: 3S * (3S - 3 + (2 - ∑ b_i^2 / 3)/S - 4/3) = (1/3)(e1 - 1) + 2(e2 - 1/3) ≥ 0
  have hnum_eq : 9 * S ^ 2 - 13 * S + 6 - (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) =
      (1 / 3) * (e1 - 1) + 2 * (e2 - 1 / 3) := by
    have hb0e : b 0 = 1 - x0 := by dsimp only [x0]; ring
    have hb1e : b 1 = 1 - x1 := by dsimp only [x1]; ring
    have hb2e : b 2 = 1 - x2 := by dsimp only [x2]; ring
    have hSe : S = 1 - e1 / 3 := by dsimp only [S, e1]; rw [hb0e, hb1e, hb2e]; ring
    rw [hSe, hb0e, hb1e, hb2e]
    dsimp only [e1, e2]
    ring
  have hnum_nn : 0 ≤ 9 * S ^ 2 - 13 * S + 6 - (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := by
    rw [hnum_eq]; linarith
  have h3S_pos : 0 < 3 * S := by linarith
  have hdiff : 3 * S - 3 + (2 - (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) / 3) / S - 4 / 3 =
      (9 * S ^ 2 - 13 * S + 6 - (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) / (3 * S) := by
    field_simp [ne_of_gt hS_pos]
    ring
  have : 0 ≤ (9 * S ^ 2 - 13 * S + 6 - (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)) / (3 * S) :=
    div_nonneg hnum_nn (le_of_lt h3S_pos)
  linarith

section FiniteState

variable {Ω : Type*} [Fintype Ω]

noncomputable def bOf (w : Fin 3 → Ω → ℝ) (i : Fin 3) (ω : Ω) : ℝ :=
  w i ω / (w i ω + 1 / 3)

noncomputable def SOf (w : Fin 3 → Ω → ℝ) (ω : Ω) : ℝ :=
  (bOf w 0 ω + bOf w 1 ω + bOf w 2 ω) / 3

noncomputable def COf (w : Fin 3 → Ω → ℝ) (i : Fin 3) (ω : Ω) : ℝ :=
  w i ω - 2 / 3

noncomputable def EOf (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ) (i j : Fin 3) : ℝ :=
  ∑ ω : Ω, q ω * bOf w i ω * bOf w j ω / SOf w ω

noncomputable def AMat (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then ∑ ω : Ω, q ω * bOf w i ω else 0) - (1 / 3) * EOf q w i j

noncomputable def BMat (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ) (i j : Fin 3) : ℝ :=
  ∑ ω : Ω, q ω * COf w i ω * bOf w j ω / SOf w ω

noncomputable def eqJac (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ) (i j : Fin 3) : ℝ :=
  AMat q w i j + BMat q w i j

/-- **FLAGSHIP THEOREM: Unconditional `det(J_r) > 0` for `n = 3, δ = (1/3, 1/3, 1/3)`
    on EVERY finite state space `Ω`.** -/
theorem sym_n3_detJr_pos (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ)
    (hΩ : Nonempty Ω)
    (hq : ∀ ω, 0 < q ω)
    (_hqsum : ∑ ω : Ω, q ω = 1)
    (hw : ∀ i ω, 0 < w i ω)
    (hwsum : ∀ ω, w 0 ω + w 1 ω + w 2 ω = 2)
    (_hmean : ∀ i, ∑ ω : Ω, q ω * w i ω = 2 / 3) :
    0 < detJr (eqJac q w) := by
  have hb_pos : ∀ i ω, 0 < bOf w i ω := fun i ω =>
    div_pos (hw i ω) (by linarith [hw i ω])
  have hS_pos : ∀ ω, 0 < SOf w ω := fun ω => by
    dsimp only [SOf]; linarith [hb_pos 0 ω, hb_pos 1 ω, hb_pos 2 ω]
  have hCsum : ∀ ω, COf w 0 ω + COf w 1 ω + COf w 2 ω = 0 := fun ω => by
    dsimp only [COf]; linarith [hwsum ω]
  have hcol : ∀ j : Fin 3, eqJac q w 0 j + eqJac q w 1 j + eqJac q w 2 j = 0 := by
    intro j
    have hAcol : AMat q w 0 j + AMat q w 1 j + AMat q w 2 j = 0 := by
      have hEb : EOf q w 0 j + EOf q w 1 j + EOf q w 2 j = 3 * ∑ ω : Ω, q ω * bOf w j ω := by
        simp only [EOf, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have hb3_ne : bOf w 0 ω + bOf w 1 ω + bOf w 2 ω ≠ 0 := by
          linarith [hb_pos 0 ω, hb_pos 1 ω, hb_pos 2 ω]
        dsimp only [SOf]
        field_simp [hb3_ne]
      fin_cases j
      · have h0 : EOf q w 0 0 + EOf q w 1 0 + EOf q w 2 0 = 3 * ∑ ω : Ω, q ω * bOf w 0 ω := hEb
        simp only [AMat, Fin.zero_eta, ↓reduceIte, Fin.reduceEq]; linarith
      · have h1 : EOf q w 0 1 + EOf q w 1 1 + EOf q w 2 1 = 3 * ∑ ω : Ω, q ω * bOf w 1 ω := hEb
        simp only [AMat, Fin.mk_one, ↓reduceIte, Fin.reduceEq]; linarith
      · have h2 : EOf q w 0 2 + EOf q w 1 2 + EOf q w 2 2 = 3 * ∑ ω : Ω, q ω * bOf w 2 ω := hEb
        simp only [AMat, Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq]; linarith
    have hBcol : BMat q w 0 j + BMat q w 1 j + BMat q w 2 j = 0 := by
      simp only [BMat]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun ω _ => ?_
      have h := hCsum ω
      calc q ω * COf w 0 ω * bOf w j ω / SOf w ω +
           q ω * COf w 1 ω * bOf w j ω / SOf w ω +
           q ω * COf w 2 ω * bOf w j ω / SOf w ω
        _ = q ω * (COf w 0 ω + COf w 1 ω + COf w 2 ω) * bOf w j ω / SOf w ω := by ring
        _ = 0 := by rw [h]; ring
    simp only [eqJac]; linarith
  refine detJr_pos_of_quad_pos (eqJac q w) (hcol 0) (hcol 1) (hcol 2) fun v hvsum hvne => ?_
  have hrewrite :
      ∑ i : Fin 3, ∑ j : Fin 3, v i * eqJac q w i j * v j =
      ∑ ω : Ω, q ω * (∑ i : Fin 3, ∑ j : Fin 3, v i *
        ((if i = j then bOf w i ω else 0) + (w i ω + 1 / 3 - 1 - bOf w i ω / 3) * bOf w j ω / SOf w ω) *
        v j) := by
    have hentry : ∀ i j : Fin 3, eqJac q w i j =
        ∑ ω : Ω, q ω * ((if i = j then bOf w i ω else 0) +
          (w i ω + 1 / 3 - 1 - bOf w i ω / 3) * bOf w j ω / SOf w ω) := by
      intro i j
      simp only [eqJac, AMat, BMat, EOf, COf]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
      · simp only [hij, ite_false, zero_sub, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => by ring
    simp only [Fin.sum_univ_three, hentry, Finset.mul_sum, Finset.sum_mul]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hrewrite]
  exact Finset.sum_pos (fun ω _ =>
    mul_pos (hq ω) (sym_n3_pointwise_quad_pos (fun i => w i ω) v
      (hw 0 ω) (hw 1 ω) (hw 2 ω) (hwsum ω) hvsum hvne))
    Finset.univ_nonempty

omit [Fintype Ω] in
/-- Helper identity: `∑_i C_i(ω) b_i(ω) = 2 - 3 S_ω` at `δ = (1/3, 1/3, 1/3)`. -/
private lemma Cb_sum_eq (w : Fin 3 → Ω → ℝ) (hw : ∀ i ω, 0 < w i ω)
    (hwsum : ∀ ω, w 0 ω + w 1 ω + w 2 ω = 2) (ω : Ω) :
    COf w 0 ω * bOf w 0 ω + COf w 1 ω * bOf w 1 ω + COf w 2 ω * bOf w 2 ω =
    2 - 3 * SOf w ω := by
  have hb_u : ∀ i : Fin 3, bOf w i ω = 1 - (1 / 3) * (1 / (w i ω + 1 / 3)) := fun i => by
    set u := w i ω + 1 / 3
    have hne : u ≠ 0 := by dsimp only [u]; linarith [hw i ω]
    have hw_eq : w i ω = u - 1 / 3 := by dsimp only [u]; ring
    show w i ω / u = 1 - (1 / 3) * (1 / u)
    rw [hw_eq]; field_simp [hne]
  have hterm : ∀ i : Fin 3, COf w i ω * bOf w i ω =
      (w i ω - 2 / 3) - (1 / 3) * (1 - 1 / (w i ω + 1 / 3)) := fun i => by
    set u := w i ω + 1 / 3
    have hne : u ≠ 0 := by dsimp only [u]; linarith [hw i ω]
    have hw_eq : w i ω = u - 1 / 3 := by dsimp only [u]; ring
    dsimp only [COf]
    rw [hb_u i]
    show (w i ω - 2 / 3) * (1 - (1 / 3) * (1 / u)) = (w i ω - 2 / 3) - (1 / 3) * (1 - 1 / u)
    rw [hw_eq]; field_simp [hne]; ring
  rw [hterm 0, hterm 1, hterm 2]
  dsimp only [SOf]
  rw [hb_u 0, hb_u 1, hb_u 2]
  linear_combination hwsum ω

/-- **Bonus Theorem:** `tr(B) = B_{00} + B_{11} + B_{22} = E^q[2/S - 3] ≥ 0` on every finite `Ω`. -/
theorem sym_n3_tr_B_nonneg (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ)
    (hq : ∀ ω, 0 ≤ q ω)
    (_hqsum : ∑ ω : Ω, q ω = 1)
    (hw : ∀ i ω, 0 < w i ω)
    (hwsum : ∀ ω, w 0 ω + w 1 ω + w 2 ω = 2) :
    0 ≤ BMat q w 0 0 + BMat q w 1 1 + BMat q w 2 2 := by
  have hb_pos : ∀ i ω, 0 < bOf w i ω := fun i ω =>
    div_pos (hw i ω) (by linarith [hw i ω])
  have hS_pos : ∀ ω, 0 < SOf w ω := fun ω => by
    dsimp only [SOf]; linarith [hb_pos 0 ω, hb_pos 1 ω, hb_pos 2 ω]
  have hS_le : ∀ ω, SOf w ω ≤ 2 / 3 := by
    intro ω
    set u0 := w 0 ω + 1 / 3
    set u1 := w 1 ω + 1 / 3
    set u2 := w 2 ω + 1 / 3
    have hu0 : 0 < u0 := by dsimp only [u0]; linarith [hw 0 ω]
    have hu1 : 0 < u1 := by dsimp only [u1]; linarith [hw 1 ω]
    have hu2 : 0 < u2 := by dsimp only [u2]; linarith [hw 2 ω]
    have husum : u0 + u1 + u2 = 3 := by dsimp only [u0, u1, u2]; linarith [hwsum ω]
    have hsum_inv : 3 ≤ 1 / u0 + 1 / u1 + 1 / u2 := by
      have h01 : 0 ≤ (u0 - u1) ^ 2 / (u0 * u1) := by positivity
      have h12 : 0 ≤ (u1 - u2) ^ 2 / (u1 * u2) := by positivity
      have h20 : 0 ≤ (u2 - u0) ^ 2 / (u2 * u0) := by positivity
      have hid : (u0 + u1 + u2) * (1 / u0 + 1 / u1 + 1 / u2) - 9 =
          (u0 - u1) ^ 2 / (u0 * u1) + (u1 - u2) ^ 2 / (u1 * u2) +
          (u2 - u0) ^ 2 / (u2 * u0) := by
        field_simp [ne_of_gt hu0, ne_of_gt hu1, ne_of_gt hu2]
        ring
      rw [husum] at hid
      linarith
    have hSeq : SOf w ω = 1 - (1 / u0 + 1 / u1 + 1 / u2) / 9 := by
      have hb_u : ∀ i : Fin 3, bOf w i ω = 1 - (1 / 3) * (1 / (w i ω + 1 / 3)) := fun i => by
        set u := w i ω + 1 / 3
        have hne : u ≠ 0 := by dsimp only [u]; linarith [hw i ω]
        have hw_eq : w i ω = u - 1 / 3 := by dsimp only [u]; ring
        show w i ω / u = 1 - (1 / 3) * (1 / u)
        rw [hw_eq]; field_simp [hne]
      dsimp only [SOf]
      rw [hb_u 0, hb_u 1, hb_u 2]
      dsimp only [u0, u1, u2]
      ring
    linarith
  have htr_eq : BMat q w 0 0 + BMat q w 1 1 + BMat q w 2 2 =
      ∑ ω : Ω, q ω * (2 / SOf w ω - 3) := by
    simp only [BMat]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hSne := ne_of_gt (hS_pos ω)
    have hnum := Cb_sum_eq w hw hwsum ω
    calc q ω * COf w 0 ω * bOf w 0 ω / SOf w ω +
         q ω * COf w 1 ω * bOf w 1 ω / SOf w ω +
         q ω * COf w 2 ω * bOf w 2 ω / SOf w ω
      _ = q ω * (COf w 0 ω * bOf w 0 ω + COf w 1 ω * bOf w 1 ω + COf w 2 ω * bOf w 2 ω) / SOf w ω := by
            ring
      _ = q ω * (2 - 3 * SOf w ω) / SOf w ω := by rw [hnum]
      _ = q ω * (2 / SOf w ω - 3) := by field_simp [hSne]
  rw [htr_eq]
  refine Finset.sum_nonneg fun ω _ => mul_nonneg (hq ω) ?_
  have hdiv : (3 : ℝ) ≤ 2 / SOf w ω := by
    rw [le_div_iff₀ (hS_pos ω)]
    linarith [hS_le ω]
  linarith

/-- **Bonus Theorem:** `tr(J_r) = J_{00} + J_{11} + J_{22} ≥ 4/3` on every finite `Ω`. -/
theorem sym_n3_tr_Jr_ge_four_thirds (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ)
    (hq : ∀ ω, 0 ≤ q ω)
    (hqsum : ∑ ω : Ω, q ω = 1)
    (hw : ∀ i ω, 0 < w i ω)
    (hwsum : ∀ ω, w 0 ω + w 1 ω + w 2 ω = 2) :
    (4 : ℝ) / 3 ≤ eqJac q w 0 0 + eqJac q w 1 1 + eqJac q w 2 2 := by
  have hb_pos : ∀ i ω, 0 < bOf w i ω := fun i ω =>
    div_pos (hw i ω) (by linarith [hw i ω])
  have hS_pos : ∀ ω, 0 < SOf w ω := fun ω => by
    dsimp only [SOf]; linarith [hb_pos 0 ω, hb_pos 1 ω, hb_pos 2 ω]
  have htr_eq : eqJac q w 0 0 + eqJac q w 1 1 + eqJac q w 2 2 =
      ∑ ω : Ω, q ω * (3 * SOf w ω - 3 + (2 - (bOf w 0 ω ^ 2 + bOf w 1 ω ^ 2 + bOf w 2 ω ^ 2) / 3) / SOf w ω) := by
    simp only [eqJac, AMat, BMat, EOf, ↓reduceIte]
    have hsum_eq :
        (∑ ω, q ω * bOf w 0 ω) - 1 / 3 * (∑ ω, q ω * bOf w 0 ω * bOf w 0 ω / SOf w ω) +
        (∑ ω, q ω * COf w 0 ω * bOf w 0 ω / SOf w ω) +
        ((∑ ω, q ω * bOf w 1 ω) - 1 / 3 * (∑ ω, q ω * bOf w 1 ω * bOf w 1 ω / SOf w ω) +
         (∑ ω, q ω * COf w 1 ω * bOf w 1 ω / SOf w ω)) +
        ((∑ ω, q ω * bOf w 2 ω) - 1 / 3 * (∑ ω, q ω * bOf w 2 ω * bOf w 2 ω / SOf w ω) +
         (∑ ω, q ω * COf w 2 ω * bOf w 2 ω / SOf w ω)) =
        ∑ ω, (q ω * (bOf w 0 ω + bOf w 1 ω + bOf w 2 ω) -
              (1 / 3) * q ω * (bOf w 0 ω ^ 2 + bOf w 1 ω ^ 2 + bOf w 2 ω ^ 2) / SOf w ω +
              q ω * (COf w 0 ω * bOf w 0 ω + COf w 1 ω * bOf w 1 ω + COf w 2 ω * bOf w 2 ω) / SOf w ω) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hSne := ne_of_gt (hS_pos ω)
    have hnum := Cb_sum_eq w hw hwsum ω
    have hbS : bOf w 0 ω + bOf w 1 ω + bOf w 2 ω = 3 * SOf w ω := by dsimp only [SOf]; ring
    rw [hnum, hbS]
    field_simp [hSne]
    ring
  rw [htr_eq]
  have hge : ∑ ω : Ω, q ω * ((4 : ℝ) / 3) ≤
      ∑ ω : Ω, q ω * (3 * SOf w ω - 3 + (2 - (bOf w 0 ω ^ 2 + bOf w 1 ω ^ 2 + bOf w 2 ω ^ 2) / 3) / SOf w ω) :=
    Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (sym_n3_tr_Mr_ge_four_thirds (fun i => w i ω)
        (hw 0 ω) (hw 1 ω) (hw 2 ω) (hwsum ω)) (hq ω)
  have hconst : ∑ ω : Ω, q ω * ((4 : ℝ) / 3) = 4 / 3 := by
    rw [← Finset.sum_mul, hqsum, one_mul]
  linarith

end FiniteState

end AKN3Sym
