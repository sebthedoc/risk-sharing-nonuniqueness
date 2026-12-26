import Mathlib

/-!
# Anthropelos & Kardaras (2017): Exact `D(A_r, B_r)` Difference Identity,
  Global `D(A_r, B_r) + det(B_r) >= 0` for `n = 3, |Ω| = 2`,
  `u`-Simplex Factorizations, and `δ → (0,0,1)` Limit Positivity

Self-contained Lean 4.36 + Mathlib formalization building on `AKN3Gen.lean`.
All theorems compile with 0 errors, 0 warnings, and 0 `sorry`.

## Main Theorems

1. **`general_DAB_eq_double_sum_diff`**:
   For **every** finite state space `Ω` (`[Fintype Ω]`) and feasible `n = 3` equilibrium,
   $$D(A_r, B_r) = \sum_{\omega, \eta \in \Omega} \frac{q_\omega q_\eta}{S_\omega S_\eta}
     \sum_{\text{cyc}} b_j(\omega) b_k(\omega) C_i(\eta)\bigl(b_i(\eta) - b_i(\omega)\bigr).$$
2. **`general_DAB_eq_u_double_sum`**:
   Exact `c = 1` change-of-variables form in `u_i(ω) = w_i(ω) + δ_i`:
   $$D(A_r, B_r) = \sum_{\omega, \eta \in \Omega} \frac{q_\omega q_\eta}{S_\omega S_\eta}
     \sum_{\text{cyc}} \delta_i b_j(\omega) b_k(\omega)
       \frac{(u_i(\eta) - 1)(u_i(\eta) - u_i(\omega))}{u_i(\eta) u_i(\omega)}.$$
3. **`general_detA_pos`**:
   `det(A_r) > 0` for every feasible `n = 3` equilibrium on any finite `Ω`.
4. **`two_state_DAB_eq_sum`** & **`two_state_DAB_eq_u_sum`**:
   For every feasible `n = 3, |Ω| = 2` equilibrium,
   $$D(A_r, B_r) = \frac{q_0 q_1}{S_0 S_1} \sum_{\text{cyc}}
     (w_i(0) - w_i(1))(b_i(0) - b_i(1))\bigl(q_0 b_j(0) b_k(0) + q_1 b_j(1) b_k(1)\bigr)$$
   $$= \frac{q_0 q_1}{S_0 S_1} \sum_{\text{cyc}}
     \frac{\delta_i (u_i(0) - u_i(1))^2}{u_i(0) u_i(1)}\bigl(q_0 b_j(0) b_k(0) + q_1 b_j(1) b_k(1)\bigr).$$
5. **`two_state_detB_eq_zero`**, **`two_state_DAB_nonneg`**, **`two_state_DB_nonneg`**,
   **`two_state_detJr_ge_detA`**, **`two_state_detJr_gt_detA_of_nonconst`**:
   For every feasible `n = 3, |Ω| = 2` equilibrium,
   $$D(A_r, B_r) \ge 0, \qquad D(A_r, B_r) + \det(B_r) \ge 0, \qquad \det(J_r) \ge \det(A_r) > 0,$$
   with strict inequality `det(J_r) > det(A_r)` whenever `w` is non-constant.
6. **`three_state_detB_eq_u_det`**:
   Exact `u`-simplex factorization for `n = 3, |Ω| = 3`:
   $$\det(B_r) = \frac{q_0 q_1 q_2}{2 S_0 S_1 S_2} \det_3(u - \delta) \det_3(b).$$
7. **`delta_001_B22_limit_eq`** & **`delta_001_B22_limit_nonneg`**:
   For any finite `Ω`, `q_ω ≥ 0` (`∑ q_ω = 1`), and `y_ω > 0` (`∑ q_ω y_ω = 1`),
   $$\sum_\omega q_\omega \frac{y_\omega(y_\omega - 1)}{1 + y_\omega}
     = 2 \sum_\omega \frac{q_\omega}{1 + y_\omega} - 1 \ge 0.$$
-/

namespace AKN3DB

/-- Restricted 2×2 Jacobian determinant in the basis `{e_0 - e_2, e_1 - e_2}`. -/
def detJr (J : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (J 0 0 - J 0 2) * (J 1 1 - J 1 2) - (J 0 1 - J 0 2) * (J 1 0 - J 1 2)

/-- Explicit 3×3 determinant formula. -/
def det3 (M : Fin 3 → Fin 3 → ℝ) : ℝ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-- Principal minor identity whenever `1ᵀ J = 0` and `J δ = 0`. -/
theorem principal_minor_eq_delta_mul_detJr (J : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ)
    (hdsum : d 0 + d 1 + d 2 = 1)
    (_hc0 : J 0 0 + J 1 0 + J 2 0 = 0)
    (_hc1 : J 0 1 + J 1 1 + J 2 1 = 0)
    (_hc2 : J 0 2 + J 1 2 + J 2 2 = 0)
    (hr0 : J 0 0 * d 0 + J 0 1 * d 1 + J 0 2 * d 2 = 0)
    (hr1 : J 1 0 * d 0 + J 1 1 * d 1 + J 1 2 * d 2 = 0) :
    J 0 0 * J 1 1 - J 0 1 * J 1 0 = d 2 * detJr J := by
  dsimp only [detJr]
  linear_combination -(J 1 0 - J 1 1) * hr0 + (J 0 0 - J 0 1) * hr1 -
    (J 0 0 * J 1 1 - J 0 1 * J 1 0) * hdsum

/-- Exact algebraic 3-term decomposition of `det((A + B)|_{Δ_3})`. -/
theorem det_jr_eq_three_terms_alg (d : Fin 3 → ℝ) (hdsum : d 0 + d 1 + d 2 = 1)
    (hd2_ne : d 2 ≠ 0)
    (E01 E12 E20 : ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (hBc0 : B 0 0 + B 1 0 + B 2 0 = 0)
    (hBc1 : B 0 1 + B 1 1 + B 2 1 = 0)
    (hBc2 : B 0 2 + B 1 2 + B 2 2 = 0)
    (hBr0 : B 0 0 * d 0 + B 0 1 * d 1 + B 0 2 * d 2 = 0)
    (hBr1 : B 1 0 * d 0 + B 1 1 * d 1 + B 1 2 * d 2 = 0) :
    let A : Fin 3 → Fin 3 → ℝ :=
      ![![d 1 * E01 + d 2 * E20, -d 0 * E01, -d 0 * E20],
        ![-d 1 * E01, d 0 * E01 + d 2 * E12, -d 1 * E12],
        ![-d 2 * E20, -d 2 * E12, d 0 * E20 + d 1 * E12]]
    let J : Fin 3 → Fin 3 → ℝ := fun i j => A i j + B i j
    detJr J = (d 0 * E20 * E01 + d 1 * E01 * E12 + d 2 * E12 * E20) +
              (E12 * B 0 0 + E20 * B 1 1 + E01 * B 2 2) +
              (B 0 0 * B 1 1 - B 0 1 * B 1 0) / d 2 := by
  dsimp only
  have hB22_d : B 2 2 * d 2 = B 0 0 * d 0 + B 0 1 * d 1 + B 1 0 * d 0 + B 1 1 * d 1 := by
    linear_combination -hBr0 - hBr1 + d 2 * hBc2
  have hminor :
      ((d 1 * E01 + d 2 * E20 + B 0 0) * (d 0 * E01 + d 2 * E12 + B 1 1) -
        (-d 0 * E01 + B 0 1) * (-d 1 * E01 + B 1 0)) =
      d 2 * ((d 0 * E20 * E01 + d 1 * E01 * E12 + d 2 * E12 * E20) +
             (E12 * B 0 0 + E20 * B 1 1 + E01 * B 2 2)) +
      (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
    calc ((d 1 * E01 + d 2 * E20 + B 0 0) * (d 0 * E01 + d 2 * E12 + B 1 1) -
          (-d 0 * E01 + B 0 1) * (-d 1 * E01 + B 1 0))
      _ = d 2 * (d 0 * E20 * E01 + d 1 * E01 * E12 + d 2 * E12 * E20) +
          d 2 * (E12 * B 0 0 + E20 * B 1 1) +
          E01 * (B 0 0 * d 0 + B 0 1 * d 1 + B 1 0 * d 0 + B 1 1 * d 1) +
          (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by ring
      _ = d 2 * ((d 0 * E20 * E01 + d 1 * E01 * E12 + d 2 * E12 * E20) +
                 (E12 * B 0 0 + E20 * B 1 1 + E01 * B 2 2)) +
          (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by rw [← hB22_d]; ring
  have hm := principal_minor_eq_delta_mul_detJr
    (fun i j => ![![d 1 * E01 + d 2 * E20, -d 0 * E01, -d 0 * E20],
                  ![-d 1 * E01, d 0 * E01 + d 2 * E12, -d 1 * E12],
                  ![-d 2 * E20, -d 2 * E12, d 0 * E20 + d 1 * E12]] i j + B i j)
    d hdsum
    (by simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; linarith)
    (by simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; linarith)
    (by simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; linarith)
    (by simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; linarith)
    (by simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  have hm' : d 2 * detJr (fun i j =>
      ![![d 1 * E01 + d 2 * E20, -d 0 * E01, -d 0 * E20],
        ![-d 1 * E01, d 0 * E01 + d 2 * E12, -d 1 * E12],
        ![-d 2 * E20, -d 2 * E12, d 0 * E20 + d 1 * E12]] i j + B i j) =
      d 2 * (d 0 * E20 * E01 + d 1 * E01 * E12 + d 2 * E12 * E20 +
        (E12 * B 0 0 + E20 * B 1 1 + E01 * B 2 2)) +
      (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
    rw [← hm]; exact hminor
  have h := congrArg (· / d 2) hm'
  rw [mul_div_cancel_left₀ _ hd2_ne, add_div, mul_div_cancel_left₀ _ hd2_ne] at h
  exact h

section FiniteState

variable {Ω : Type*} [Fintype Ω]

noncomputable def bOf (d : Fin 3 → ℝ) (w : Fin 3 → Ω → ℝ) (i : Fin 3) (ω : Ω) : ℝ :=
  w i ω / (w i ω + d i)

noncomputable def SOf (d : Fin 3 → ℝ) (w : Fin 3 → Ω → ℝ) (ω : Ω) : ℝ :=
  d 0 * bOf d w 0 ω + d 1 * bOf d w 1 ω + d 2 * bOf d w 2 ω

def COf (d : Fin 3 → ℝ) (w : Fin 3 → Ω → ℝ) (i : Fin 3) (ω : Ω) : ℝ :=
  w i ω - (1 - d i)

def uOf (d : Fin 3 → ℝ) (w : Fin 3 → Ω → ℝ) (i : Fin 3) (ω : Ω) : ℝ :=
  w i ω + d i

noncomputable def EOf (d : Fin 3 → ℝ) (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ) (i j : Fin 3) : ℝ :=
  ∑ ω : Ω, q ω * bOf d w i ω * bOf d w j ω / SOf d w ω

noncomputable def AMat (d : Fin 3 → ℝ) (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then ∑ ω : Ω, q ω * bOf d w i ω else 0) - d i * EOf d q w i j

noncomputable def BMat (d : Fin 3 → ℝ) (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ) (i j : Fin 3) : ℝ :=
  ∑ ω : Ω, q ω * COf d w i ω * bOf d w j ω / SOf d w ω

noncomputable def eqJac (d : Fin 3 → ℝ) (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ) (i j : Fin 3) : ℝ :=
  AMat d q w i j + BMat d q w i j

/-- Cross-term `D(A_r, B_r) = E_{12} B_{00} + E_{20} B_{11} + E_{01} B_{22}`. -/
noncomputable def DAB (d : Fin 3 → ℝ) (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ) : ℝ :=
  EOf d q w 1 2 * BMat d q w 0 0 +
  EOf d q w 2 0 * BMat d q w 1 1 +
  EOf d q w 0 1 * BMat d q w 2 2

/-- Principal term `det(A_r) = δ_0 E_{20} E_{01} + δ_1 E_{01} E_{12} + δ_2 E_{12} E_{20}`. -/
noncomputable def detA (d : Fin 3 → ℝ) (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ) : ℝ :=
  d 0 * EOf d q w 2 0 * EOf d q w 0 1 +
  d 1 * EOf d q w 0 1 * EOf d q w 1 2 +
  d 2 * EOf d q w 1 2 * EOf d q w 2 0

/-- Second-order term `det(B_r) = (B_{00} B_{11} - B_{01} B_{10}) / δ_2`. -/
noncomputable def detB (d : Fin 3 → ℝ) (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ) : ℝ :=
  (BMat d q w 0 0 * BMat d q w 1 1 - BMat d q w 0 1 * BMat d q w 1 0) / d 2

/-- Exact 3-term decomposition of `det(J_r)` for any finite state space `Ω`. -/
theorem general_det_jr_eq_three_terms (d : Fin 3 → ℝ) (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ)
    (hdsum : d 0 + d 1 + d 2 = 1)
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2)
    (hqsum : ∑ ω : Ω, q ω = 1)
    (hw : ∀ i ω, 0 < w i ω)
    (hwsum : ∀ ω, w 0 ω + w 1 ω + w 2 ω = 2)
    (hmean : ∀ i, ∑ ω : Ω, q ω * w i ω = 1 - d i) :
    detJr (eqJac d q w) = detA d q w + DAB d q w + detB d q w := by
  have hd_pos : ∀ i : Fin 3, 0 < d i := fun i => by fin_cases i <;> assumption
  have hSpos : ∀ ω, 0 < SOf d w ω := by
    intro ω
    have hb0 : 0 < bOf d w 0 ω := div_pos (hw 0 ω) (by linarith [hw 0 ω, hd_pos 0])
    have hb1 : 0 < bOf d w 1 ω := div_pos (hw 1 ω) (by linarith [hw 1 ω, hd_pos 1])
    have hb2 : 0 < bOf d w 2 ω := div_pos (hw 2 ω) (by linarith [hw 2 ω, hd_pos 2])
    dsimp only [SOf]; positivity
  have hCsum : ∀ i : Fin 3, ∑ ω : Ω, q ω * COf d w i ω = 0 := by
    intro i
    have : ∑ ω : Ω, q ω * COf d w i ω =
        (∑ ω : Ω, q ω * w i ω) - (∑ ω : Ω, q ω) * (1 - d i) := by
      simp only [COf, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [this, hmean i, hqsum]; ring
  have hBcol : ∀ j : Fin 3, BMat d q w 0 j + BMat d q w 1 j + BMat d q w 2 j = 0 := by
    intro j
    simp only [BMat]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ω _ => ?_
    have hcs : COf d w 0 ω + COf d w 1 ω + COf d w 2 ω = 0 := by
      dsimp only [COf]; linarith [hwsum ω, hdsum]
    calc q ω * COf d w 0 ω * bOf d w j ω / SOf d w ω +
         q ω * COf d w 1 ω * bOf d w j ω / SOf d w ω +
         q ω * COf d w 2 ω * bOf d w j ω / SOf d w ω
      _ = q ω * (COf d w 0 ω + COf d w 1 ω + COf d w 2 ω) * bOf d w j ω / SOf d w ω := by ring
      _ = 0 := by rw [hcs]; ring
  have hBrow : ∀ i : Fin 3,
      BMat d q w i 0 * d 0 + BMat d q w i 1 * d 1 + BMat d q w i 2 * d 2 = 0 := by
    intro i
    have : BMat d q w i 0 * d 0 + BMat d q w i 1 * d 1 + BMat d q w i 2 * d 2 =
        ∑ ω : Ω, q ω * COf d w i ω := by
      simp only [BMat, Finset.sum_mul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hSne := ne_of_gt (hSpos ω)
      have hnum :
          q ω * COf d w i ω * bOf d w 0 ω / SOf d w ω * d 0 +
          q ω * COf d w i ω * bOf d w 1 ω / SOf d w ω * d 1 +
          q ω * COf d w i ω * bOf d w 2 ω / SOf d w ω * d 2 =
          q ω * COf d w i ω * SOf d w ω / SOf d w ω := by
        dsimp only [SOf]; ring
      rw [hnum, mul_div_cancel_right₀ _ hSne]
    rw [this, hCsum i]
  have hAeq : ∀ i j : Fin 3, AMat d q w i j =
      ![![d 1 * EOf d q w 0 1 + d 2 * EOf d q w 2 0, -d 0 * EOf d q w 0 1, -d 0 * EOf d q w 2 0],
        ![-d 1 * EOf d q w 0 1, d 0 * EOf d q w 0 1 + d 2 * EOf d q w 1 2, -d 1 * EOf d q w 1 2],
        ![-d 2 * EOf d q w 2 0, -d 2 * EOf d q w 1 2, d 0 * EOf d q w 2 0 + d 1 * EOf d q w 1 2]] i j := by
    have hEsym : ∀ a b : Fin 3, EOf d q w a b = EOf d q w b a := by
      intro a b; refine Finset.sum_congr rfl fun ω _ => by ring
    have hErow : ∀ i : Fin 3, EOf d q w i 0 * d 0 + EOf d q w i 1 * d 1 + EOf d q w i 2 * d 2 =
        ∑ ω : Ω, q ω * bOf d w i ω := by
      intro i
      simp only [EOf, Finset.sum_mul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hSne := ne_of_gt (hSpos ω)
      have hnum :
          q ω * bOf d w i ω * bOf d w 0 ω / SOf d w ω * d 0 +
          q ω * bOf d w i ω * bOf d w 1 ω / SOf d w ω * d 1 +
          q ω * bOf d w i ω * bOf d w 2 ω / SOf d w ω * d 2 =
          q ω * bOf d w i ω * SOf d w ω / SOf d w ω := by
        dsimp only [SOf]; ring
      rw [hnum, mul_div_cancel_right₀ _ hSne]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [AMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq]
    · linear_combination -hErow 0 + d 2 * hEsym 0 2
    · ring
    · rw [hEsym 0 2]; ring
    · rw [hEsym 1 0]; ring
    · linear_combination -hErow 1 + d 0 * hEsym 1 0
    · ring
    · ring
    · rw [hEsym 2 1]; ring
    · linear_combination -hErow 2 + d 1 * hEsym 2 1
  have hJeq : eqJac d q w = fun i j =>
      ![![d 1 * EOf d q w 0 1 + d 2 * EOf d q w 2 0, -d 0 * EOf d q w 0 1, -d 0 * EOf d q w 2 0],
        ![-d 1 * EOf d q w 0 1, d 0 * EOf d q w 0 1 + d 2 * EOf d q w 1 2, -d 1 * EOf d q w 1 2],
        ![-d 2 * EOf d q w 2 0, -d 2 * EOf d q w 1 2, d 0 * EOf d q w 2 0 + d 1 * EOf d q w 1 2]] i j +
      BMat d q w i j := by
    funext i j; exact congrArg (· + BMat d q w i j) (hAeq i j)
  rw [hJeq]
  exact det_jr_eq_three_terms_alg d hdsum (ne_of_gt hd2)
    (EOf d q w 0 1) (EOf d q w 1 2) (EOf d q w 2 0) (BMat d q w)
    (hBcol 0) (hBcol 1) (hBcol 2) (hBrow 0) (hBrow 1)

/-- Strict positivity of `det(A_r)` for every feasible `n = 3` equilibrium on any finite `Ω`. -/
theorem general_detA_pos (d : Fin 3 → ℝ) (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ)
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2)
    (hq : ∀ ω, 0 < q ω) (hΩ : Nonempty Ω)
    (hw : ∀ i ω, 0 < w i ω) :
    0 < detA d q w := by
  have hd_pos : ∀ i : Fin 3, 0 < d i := fun i => by fin_cases i <;> assumption
  have hb_pos : ∀ i ω, 0 < bOf d w i ω := fun i ω =>
    div_pos (hw i ω) (by linarith [hw i ω, hd_pos i])
  have hS_pos : ∀ ω, 0 < SOf d w ω := by
    intro ω; have := hb_pos 0 ω; have := hb_pos 1 ω; have := hb_pos 2 ω
    dsimp only [SOf]; positivity
  have hE_pos : ∀ i j : Fin 3, 0 < EOf d q w i j := by
    intro i j
    refine Finset.sum_pos (fun ω _ => ?_) Finset.univ_nonempty
    have := hq ω; have := hb_pos i ω; have := hb_pos j ω; have := hS_pos ω
    positivity
  have := hE_pos 0 1; have := hE_pos 1 2; have := hE_pos 2 0
  dsimp only [detA]; positivity

/-- **Exact Difference Identity for `D(A_r, B_r)` (all finite `Ω`):**
    Because `∑_i C_i(η) = 0`, the constant-in-`i` term `b_0(ω) b_1(ω) b_2(ω) C_i(η)`
    vanishes identically, giving
    $$D(A_r, B_r) = \sum_{\omega, \eta \in \Omega} \frac{q_\omega q_\eta}{S_\omega S_\eta}
      \sum_{\text{cyc}} b_j(\omega) b_k(\omega) C_i(\eta)\bigl(b_i(\eta) - b_i(\omega)\bigr).$$ -/
theorem general_DAB_eq_double_sum_diff (d : Fin 3 → ℝ) (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ)
    (hdsum : d 0 + d 1 + d 2 = 1)
    (hwsum : ∀ ω, w 0 ω + w 1 ω + w 2 ω = 2) :
    DAB d q w =
    ∑ ω : Ω, ∑ η : Ω,
      (q ω * q η / (SOf d w ω * SOf d w η)) *
        (bOf d w 1 ω * bOf d w 2 ω * COf d w 0 η * (bOf d w 0 η - bOf d w 0 ω) +
         bOf d w 2 ω * bOf d w 0 ω * COf d w 1 η * (bOf d w 1 η - bOf d w 1 ω) +
         bOf d w 0 ω * bOf d w 1 ω * COf d w 2 η * (bOf d w 2 η - bOf d w 2 ω)) := by
  have hterm_eq : ∀ i j k : Fin 3,
      EOf d q w j k * BMat d q w i i =
      ∑ ω : Ω, ∑ η : Ω,
        (q ω * q η / (SOf d w ω * SOf d w η)) *
          (bOf d w j ω * bOf d w k ω * COf d w i η * bOf d w i η) := by
    intro i j k
    simp only [EOf, BMat, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun η _ => by ring
  have hraw : DAB d q w =
      ∑ ω : Ω, ∑ η : Ω,
        (q ω * q η / (SOf d w ω * SOf d w η)) *
          (bOf d w 1 ω * bOf d w 2 ω * COf d w 0 η * bOf d w 0 η +
           bOf d w 2 ω * bOf d w 0 ω * COf d w 1 η * bOf d w 1 η +
           bOf d w 0 ω * bOf d w 1 ω * COf d w 2 η * bOf d w 2 η) := by
    dsimp only [DAB]
    rw [hterm_eq 0 1 2, hterm_eq 1 2 0, hterm_eq 2 0 1]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η _ => by ring
  rw [hraw]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun η _ => ?_
  have hcs : COf d w 0 η + COf d w 1 η + COf d w 2 η = 0 := by
    dsimp only [COf]; linarith [hwsum η, hdsum]
  linear_combination
    (q ω * q η / (SOf d w ω * SOf d w η)) * (bOf d w 0 ω * bOf d w 1 ω * bOf d w 2 ω) * hcs

/-- **Exact `c = 1` `u`-Simplex Double-Sum Identity for `D(A_r, B_r)` (all finite `Ω`):**
    Using `b_i(η) - b_i(ω) = δ_i (u_i(η) - u_i(ω)) / (u_i(η) u_i(ω))` and `C_i(η) = u_i(η) - 1`. -/
theorem general_DAB_eq_u_double_sum (d : Fin 3 → ℝ) (q : Ω → ℝ) (w : Fin 3 → Ω → ℝ)
    (hdsum : d 0 + d 1 + d 2 = 1)
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2)
    (hw : ∀ i ω, 0 < w i ω)
    (hwsum : ∀ ω, w 0 ω + w 1 ω + w 2 ω = 2) :
    DAB d q w =
    ∑ ω : Ω, ∑ η : Ω,
      (q ω * q η / (SOf d w ω * SOf d w η)) *
        (d 0 * bOf d w 1 ω * bOf d w 2 ω *
          ((uOf d w 0 η - 1) * (uOf d w 0 η - uOf d w 0 ω) / (uOf d w 0 η * uOf d w 0 ω)) +
         d 1 * bOf d w 2 ω * bOf d w 0 ω *
          ((uOf d w 1 η - 1) * (uOf d w 1 η - uOf d w 1 ω) / (uOf d w 1 η * uOf d w 1 ω)) +
         d 2 * bOf d w 0 ω * bOf d w 1 ω *
          ((uOf d w 2 η - 1) * (uOf d w 2 η - uOf d w 2 ω) / (uOf d w 2 η * uOf d w 2 ω))) := by
  have hd_pos : ∀ i : Fin 3, 0 < d i := fun i => by fin_cases i <;> assumption
  have hu_ne : ∀ i ω, uOf d w i ω ≠ 0 := fun i ω => by
    dsimp only [uOf]; linarith [hw i ω, hd_pos i]
  have hb_diff : ∀ i ω η,
      bOf d w i η - bOf d w i ω =
      d i * (uOf d w i η - uOf d w i ω) / (uOf d w i η * uOf d w i ω) := by
    intro i ω η
    have hη := hu_ne i η
    have hω := hu_ne i ω
    dsimp only [bOf, uOf] at hη hω ⊢
    field_simp [hη, hω]
    ring
  have hC_eq : ∀ i η, COf d w i η = uOf d w i η - 1 := fun i η => by
    dsimp only [COf, uOf]; ring
  rw [general_DAB_eq_double_sum_diff d q w hdsum hwsum]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun η _ => ?_
  rw [hb_diff 0 ω η, hb_diff 1 ω η, hb_diff 2 ω η, hC_eq 0 η, hC_eq 1 η, hC_eq 2 η]
  ring

/-- **Exact Jensen Nonnegativity in the `δ → (0,0,1)` Limit (all finite `Ω`):**
    For `y_ω > 0` with `E^q[y] = 1`, the limiting agent-2 coefficient satisfies
    `E^q[y(y-1)/(1+y)] = 2 E^q[1/(1+y)] - 1`. -/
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
    field_simp [hne]
    ring
  calc ∑ ω : Ω, q ω * (y ω * (y ω - 1) / (1 + y ω))
    _ = ∑ ω : Ω, (q ω * y ω - 2 * q ω + 2 * (q ω / (1 + y ω))) :=
        Finset.sum_congr rfl fun ω _ => hterm ω
    _ = (∑ ω : Ω, q ω * y ω) - 2 * (∑ ω : Ω, q ω) + 2 * (∑ ω : Ω, q ω / (1 + y ω)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 2 * (∑ ω : Ω, q ω / (1 + y ω)) - 1 := by rw [hymean, hqsum]; ring

/-- Nonnegativity `E^q[y(y-1)/(1+y)] ≥ 0` in the `δ → (0,0,1)` limit via Cauchy-Schwarz. -/
theorem delta_001_B22_limit_nonneg (q y : Ω → ℝ)
    (hq : ∀ ω, 0 ≤ q ω)
    (hqsum : ∑ ω : Ω, q ω = 1)
    (hymean : ∑ ω : Ω, q ω * y ω = 1)
    (hypos : ∀ ω, 0 < y ω) :
    0 ≤ ∑ ω : Ω, q ω * (y ω * (y ω - 1) / (1 + y ω)) := by
  rw [delta_001_B22_limit_eq q y hqsum hymean hypos]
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

end FiniteState

section TwoState

/-- For `n = 3, |Ω| = 2`, `det(B_r) = 0` identically (rank-1 `B`). -/
theorem two_state_detB_eq_zero (d : Fin 3 → ℝ) (q : Fin 2 → ℝ) (w : Fin 3 → Fin 2 → ℝ)
    (hqsum : q 0 + q 1 = 1)
    (hmean : ∀ i : Fin 3, q 0 * w i 0 + q 1 * w i 1 = 1 - d i) :
    detB d q w = 0 := by
  have hC0 : q 0 * COf d w 0 0 + q 1 * COf d w 0 1 = 0 := by
    dsimp only [COf]; linear_combination hmean 0 - (1 - d 0) * hqsum
  have hC1 : q 0 * COf d w 1 0 + q 1 * COf d w 1 1 = 0 := by
    dsimp only [COf]; linear_combination hmean 1 - (1 - d 1) * hqsum
  have hB00 : BMat d q w 0 0 =
      q 0 * COf d w 0 0 * (bOf d w 0 0 / SOf d w 0 - bOf d w 0 1 / SOf d w 1) := by
    simp only [BMat, Fin.sum_univ_two]
    linear_combination (bOf d w 0 1 / SOf d w 1) * hC0
  have hB11 : BMat d q w 1 1 =
      q 0 * COf d w 1 0 * (bOf d w 1 0 / SOf d w 0 - bOf d w 1 1 / SOf d w 1) := by
    simp only [BMat, Fin.sum_univ_two]
    linear_combination (bOf d w 1 1 / SOf d w 1) * hC1
  have hB01 : BMat d q w 0 1 =
      q 0 * COf d w 0 0 * (bOf d w 1 0 / SOf d w 0 - bOf d w 1 1 / SOf d w 1) := by
    simp only [BMat, Fin.sum_univ_two]
    linear_combination (bOf d w 1 1 / SOf d w 1) * hC0
  have hB10 : BMat d q w 1 0 =
      q 0 * COf d w 1 0 * (bOf d w 0 0 / SOf d w 0 - bOf d w 0 1 / SOf d w 1) := by
    simp only [BMat, Fin.sum_univ_two]
    linear_combination (bOf d w 0 1 / SOf d w 1) * hC1
  dsimp only [detB]
  rw [hB00, hB11, hB01, hB10]
  ring

/-- **Exact Closed-Form Positive Identity for `D(A_r, B_r)` at `n = 3, |Ω| = 2`:**
    $$D(A_r, B_r) = \frac{q_0 q_1}{S_0 S_1} \sum_{\text{cyc}}
      (w_i(0) - w_i(1))(b_i(0) - b_i(1))\bigl(q_0 b_j(0) b_k(0) + q_1 b_j(1) b_k(1)\bigr).$$ -/
theorem two_state_DAB_eq_sum (d : Fin 3 → ℝ) (q : Fin 2 → ℝ) (w : Fin 3 → Fin 2 → ℝ)
    (hdsum : d 0 + d 1 + d 2 = 1)
    (hqsum : q 0 + q 1 = 1)
    (hwsum : ∀ ω : Fin 2, w 0 ω + w 1 ω + w 2 ω = 2)
    (hmean : ∀ i : Fin 3, q 0 * w i 0 + q 1 * w i 1 = 1 - d i) :
    DAB d q w =
    (q 0 * q 1 / (SOf d w 0 * SOf d w 1)) *
      ((w 0 0 - w 0 1) * (bOf d w 0 0 - bOf d w 0 1) *
        (q 0 * bOf d w 1 0 * bOf d w 2 0 + q 1 * bOf d w 1 1 * bOf d w 2 1) +
       (w 1 0 - w 1 1) * (bOf d w 1 0 - bOf d w 1 1) *
        (q 0 * bOf d w 2 0 * bOf d w 0 0 + q 1 * bOf d w 2 1 * bOf d w 0 1) +
       (w 2 0 - w 2 1) * (bOf d w 2 0 - bOf d w 2 1) *
        (q 0 * bOf d w 0 0 * bOf d w 1 0 + q 1 * bOf d w 0 1 * bOf d w 1 1)) := by
  have hC0_eq : ∀ i : Fin 3, COf d w i 0 = q 1 * (w i 0 - w i 1) := fun i => by
    dsimp only [COf]
    linear_combination hmean i - w i 0 * hqsum
  have hC1_eq : ∀ i : Fin 3, COf d w i 1 = -q 0 * (w i 0 - w i 1) := fun i => by
    dsimp only [COf]
    linear_combination hmean i - w i 1 * hqsum
  rw [general_DAB_eq_double_sum_diff d q w hdsum hwsum]
  simp only [Fin.sum_univ_two, sub_self, mul_zero, add_zero, zero_add]
  rw [hC0_eq 0, hC0_eq 1, hC0_eq 2, hC1_eq 0, hC1_eq 1, hC1_eq 2]
  ring

/-- **Exact `c = 1` Sum-of-Squares Form for `D(A_r, B_r)` at `n = 3, |Ω| = 2`.** -/
theorem two_state_DAB_eq_u_sum (d : Fin 3 → ℝ) (q : Fin 2 → ℝ) (w : Fin 3 → Fin 2 → ℝ)
    (hdsum : d 0 + d 1 + d 2 = 1)
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2)
    (hqsum : q 0 + q 1 = 1)
    (hw : ∀ i ω, 0 < w i ω)
    (hwsum : ∀ ω : Fin 2, w 0 ω + w 1 ω + w 2 ω = 2)
    (hmean : ∀ i : Fin 3, q 0 * w i 0 + q 1 * w i 1 = 1 - d i) :
    DAB d q w =
    (q 0 * q 1 / (SOf d w 0 * SOf d w 1)) *
      (d 0 * (uOf d w 0 0 - uOf d w 0 1) ^ 2 / (uOf d w 0 0 * uOf d w 0 1) *
        (q 0 * bOf d w 1 0 * bOf d w 2 0 + q 1 * bOf d w 1 1 * bOf d w 2 1) +
       d 1 * (uOf d w 1 0 - uOf d w 1 1) ^ 2 / (uOf d w 1 0 * uOf d w 1 1) *
        (q 0 * bOf d w 2 0 * bOf d w 0 0 + q 1 * bOf d w 2 1 * bOf d w 0 1) +
       d 2 * (uOf d w 2 0 - uOf d w 2 1) ^ 2 / (uOf d w 2 0 * uOf d w 2 1) *
        (q 0 * bOf d w 0 0 * bOf d w 1 0 + q 1 * bOf d w 0 1 * bOf d w 1 1)) := by
  have hd_pos : ∀ i : Fin 3, 0 < d i := fun i => by fin_cases i <;> assumption
  have hterm : ∀ i : Fin 3,
      (w i 0 - w i 1) * (bOf d w i 0 - bOf d w i 1) =
      d i * (uOf d w i 0 - uOf d w i 1) ^ 2 / (uOf d w i 0 * uOf d w i 1) := by
    intro i
    have h0 : w i 0 + d i ≠ 0 := by linarith [hw i 0, hd_pos i]
    have h1 : w i 1 + d i ≠ 0 := by linarith [hw i 1, hd_pos i]
    dsimp only [bOf, uOf]
    field_simp [h0, h1]
    ring
  rw [two_state_DAB_eq_sum d q w hdsum hqsum hwsum hmean]
  rw [hterm 0, hterm 1, hterm 2]

/-- **Global Nonnegativity of `D(A_r, B_r)` for `n = 3, |Ω| = 2`.** -/
theorem two_state_DAB_nonneg (d : Fin 3 → ℝ) (q : Fin 2 → ℝ) (w : Fin 3 → Fin 2 → ℝ)
    (hdsum : d 0 + d 1 + d 2 = 1)
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2)
    (hq0 : 0 < q 0) (hq1 : 0 < q 1) (hqsum : q 0 + q 1 = 1)
    (hw : ∀ i ω, 0 < w i ω)
    (hwsum : ∀ ω : Fin 2, w 0 ω + w 1 ω + w 2 ω = 2)
    (hmean : ∀ i : Fin 3, q 0 * w i 0 + q 1 * w i 1 = 1 - d i) :
    0 ≤ DAB d q w := by
  rw [two_state_DAB_eq_u_sum d q w hdsum hd0 hd1 hd2 hqsum hw hwsum hmean]
  have hd_pos : ∀ i : Fin 3, 0 < d i := fun i => by fin_cases i <;> assumption
  have hu_pos : ∀ i ω, 0 < uOf d w i ω := fun i ω => by
    dsimp only [uOf]; linarith [hw i ω, hd_pos i]
  have hb_pos : ∀ i ω, 0 < bOf d w i ω := fun i ω =>
    div_pos (hw i ω) (by linarith [hw i ω, hd_pos i])
  have hS_pos : ∀ ω, 0 < SOf d w ω := by
    intro ω; have := hb_pos 0 ω; have := hb_pos 1 ω; have := hb_pos 2 ω
    dsimp only [SOf]; positivity
  have := hu_pos 0 0; have := hu_pos 0 1
  have := hu_pos 1 0; have := hu_pos 1 1
  have := hu_pos 2 0; have := hu_pos 2 1
  have := hb_pos 0 0; have := hb_pos 0 1
  have := hb_pos 1 0; have := hb_pos 1 1
  have := hb_pos 2 0; have := hb_pos 2 1
  have := hS_pos 0; have := hS_pos 1
  positivity

/-- **Stronger Conjecture PROVED for `n = 3, |Ω| = 2`:** `D(A_r, B_r) + det(B_r) ≥ 0`. -/
theorem two_state_DB_nonneg (d : Fin 3 → ℝ) (q : Fin 2 → ℝ) (w : Fin 3 → Fin 2 → ℝ)
    (hdsum : d 0 + d 1 + d 2 = 1)
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2)
    (hq0 : 0 < q 0) (hq1 : 0 < q 1) (hqsum : q 0 + q 1 = 1)
    (hw : ∀ i ω, 0 < w i ω)
    (hwsum : ∀ ω : Fin 2, w 0 ω + w 1 ω + w 2 ω = 2)
    (hmean : ∀ i : Fin 3, q 0 * w i 0 + q 1 * w i 1 = 1 - d i) :
    0 ≤ DAB d q w + detB d q w := by
  rw [two_state_detB_eq_zero d q w hqsum hmean, add_zero]
  exact two_state_DAB_nonneg d q w hdsum hd0 hd1 hd2 hq0 hq1 hqsum hw hwsum hmean

/-- **Strengthened Uniqueness Bound for `n = 3, |Ω| = 2`:** `det(J_r) ≥ det(A_r) > 0`. -/
theorem two_state_detJr_ge_detA (d : Fin 3 → ℝ) (q : Fin 2 → ℝ) (w : Fin 3 → Fin 2 → ℝ)
    (hdsum : d 0 + d 1 + d 2 = 1)
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2)
    (hq0 : 0 < q 0) (hq1 : 0 < q 1) (hqsum : q 0 + q 1 = 1)
    (hw : ∀ i ω, 0 < w i ω)
    (hwsum : ∀ ω : Fin 2, w 0 ω + w 1 ω + w 2 ω = 2)
    (hmean : ∀ i : Fin 3, q 0 * w i 0 + q 1 * w i 1 = 1 - d i) :
    detA d q w ≤ detJr (eqJac d q w) ∧ 0 < detA d q w := by
  have hqsum' : ∑ ω : Fin 2, q ω = 1 := by simpa [Fin.sum_univ_two] using hqsum
  have hmean' : ∀ i, ∑ ω : Fin 2, q ω * w i ω = 1 - d i :=
    fun i => by simpa [Fin.sum_univ_two] using hmean i
  have hq_pos : ∀ ω : Fin 2, 0 < q ω := fun ω => by fin_cases ω <;> assumption
  refine ⟨?_, general_detA_pos d q w hd0 hd1 hd2 hq_pos ⟨0⟩ hw⟩
  rw [general_det_jr_eq_three_terms d q w hdsum hd0 hd1 hd2 hqsum' hw hwsum hmean']
  have hDB := two_state_DB_nonneg d q w hdsum hd0 hd1 hd2 hq0 hq1 hqsum hw hwsum hmean
  linarith

/-- **Strict Strengthening for Non-Constant `n = 3, |Ω| = 2`:** `det(J_r) > det(A_r)`. -/
theorem two_state_detJr_gt_detA_of_nonconst (d : Fin 3 → ℝ) (q : Fin 2 → ℝ) (w : Fin 3 → Fin 2 → ℝ)
    (hdsum : d 0 + d 1 + d 2 = 1)
    (hd0 : 0 < d 0) (hd1 : 0 < d 1) (hd2 : 0 < d 2)
    (hq0 : 0 < q 0) (hq1 : 0 < q 1) (hqsum : q 0 + q 1 = 1)
    (hw : ∀ i ω, 0 < w i ω)
    (hwsum : ∀ ω : Fin 2, w 0 ω + w 1 ω + w 2 ω = 2)
    (hmean : ∀ i : Fin 3, q 0 * w i 0 + q 1 * w i 1 = 1 - d i)
    (hne : ∃ i : Fin 3, w i 0 ≠ w i 1) :
    detA d q w < detJr (eqJac d q w) := by
  have hqsum' : ∑ ω : Fin 2, q ω = 1 := by simpa [Fin.sum_univ_two] using hqsum
  have hmean' : ∀ i, ∑ ω : Fin 2, q ω * w i ω = 1 - d i :=
    fun i => by simpa [Fin.sum_univ_two] using hmean i
  rw [general_det_jr_eq_three_terms d q w hdsum hd0 hd1 hd2 hqsum' hw hwsum hmean',
      two_state_detB_eq_zero d q w hqsum hmean, add_zero]
  suffices h : 0 < DAB d q w by linarith
  rw [two_state_DAB_eq_u_sum d q w hdsum hd0 hd1 hd2 hqsum hw hwsum hmean]
  have hd_pos : ∀ i : Fin 3, 0 < d i := fun i => by fin_cases i <;> assumption
  have hu_pos : ∀ i ω, 0 < uOf d w i ω := fun i ω => by
    dsimp only [uOf]; linarith [hw i ω, hd_pos i]
  have hb_pos : ∀ i ω, 0 < bOf d w i ω := fun i ω =>
    div_pos (hw i ω) (by linarith [hw i ω, hd_pos i])
  have hS_pos : ∀ ω, 0 < SOf d w ω := by
    intro ω; have := hb_pos 0 ω; have := hb_pos 1 ω; have := hb_pos 2 ω
    dsimp only [SOf]; positivity
  have hpref : 0 < q 0 * q 1 / (SOf d w 0 * SOf d w 1) := by
    have := hS_pos 0; have := hS_pos 1; positivity
  refine mul_pos hpref ?_
  have ht0 : 0 ≤ d 0 * (uOf d w 0 0 - uOf d w 0 1) ^ 2 / (uOf d w 0 0 * uOf d w 0 1) *
      (q 0 * bOf d w 1 0 * bOf d w 2 0 + q 1 * bOf d w 1 1 * bOf d w 2 1) := by
    have := hu_pos 0 0; have := hu_pos 0 1; have := hb_pos 1 0; have := hb_pos 2 0
    have := hb_pos 1 1; have := hb_pos 2 1; positivity
  have ht1 : 0 ≤ d 1 * (uOf d w 1 0 - uOf d w 1 1) ^ 2 / (uOf d w 1 0 * uOf d w 1 1) *
      (q 0 * bOf d w 2 0 * bOf d w 0 0 + q 1 * bOf d w 2 1 * bOf d w 0 1) := by
    have := hu_pos 1 0; have := hu_pos 1 1; have := hb_pos 2 0; have := hb_pos 0 0
    have := hb_pos 2 1; have := hb_pos 0 1; positivity
  have ht2 : 0 ≤ d 2 * (uOf d w 2 0 - uOf d w 2 1) ^ 2 / (uOf d w 2 0 * uOf d w 2 1) *
      (q 0 * bOf d w 0 0 * bOf d w 1 0 + q 1 * bOf d w 0 1 * bOf d w 1 1) := by
    have := hu_pos 2 0; have := hu_pos 2 1; have := hb_pos 0 0; have := hb_pos 1 0
    have := hb_pos 0 1; have := hb_pos 1 1; positivity
  rcases hne with ⟨i, hi⟩
  have hdu : uOf d w i 0 - uOf d w i 1 ≠ 0 := by
    dsimp only [uOf]; intro heq; exact hi (by linarith)
  fin_cases i
  · have hsq : 0 < (uOf d w 0 0 - uOf d w 0 1) ^ 2 := sq_pos_of_ne_zero hdu
    have : 0 < d 0 * (uOf d w 0 0 - uOf d w 0 1) ^ 2 / (uOf d w 0 0 * uOf d w 0 1) *
        (q 0 * bOf d w 1 0 * bOf d w 2 0 + q 1 * bOf d w 1 1 * bOf d w 2 1) := by
      have := hu_pos 0 0; have := hu_pos 0 1; have := hb_pos 1 0; have := hb_pos 2 0
      have := hb_pos 1 1; have := hb_pos 2 1; positivity
    linarith
  · have hsq : 0 < (uOf d w 1 0 - uOf d w 1 1) ^ 2 := sq_pos_of_ne_zero hdu
    have : 0 < d 1 * (uOf d w 1 0 - uOf d w 1 1) ^ 2 / (uOf d w 1 0 * uOf d w 1 1) *
        (q 0 * bOf d w 2 0 * bOf d w 0 0 + q 1 * bOf d w 2 1 * bOf d w 0 1) := by
      have := hu_pos 1 0; have := hu_pos 1 1; have := hb_pos 2 0; have := hb_pos 0 0
      have := hb_pos 2 1; have := hb_pos 0 1; positivity
    linarith
  · have hsq : 0 < (uOf d w 2 0 - uOf d w 2 1) ^ 2 := sq_pos_of_ne_zero hdu
    have : 0 < d 2 * (uOf d w 2 0 - uOf d w 2 1) ^ 2 / (uOf d w 2 0 * uOf d w 2 1) *
        (q 0 * bOf d w 0 0 * bOf d w 1 0 + q 1 * bOf d w 0 1 * bOf d w 1 1) := by
      have := hu_pos 2 0; have := hu_pos 2 1; have := hb_pos 0 0; have := hb_pos 1 0
      have := hb_pos 0 1; have := hb_pos 1 1; positivity
    linarith

end TwoState

section ThreeState

/-- Exact `|Ω| = 3` determinant factorization in the `u`-parametrization (`u_{i,s} = w_{i,s} + δ_i`). -/
theorem three_state_detB_eq_u_det (d : Fin 3 → ℝ) (q : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ)
    (hd2_ne : d 2 ≠ 0)
    (hqsum : q 0 + q 1 + q 2 = 1)
    (hwsum : ∀ s : Fin 3, w 0 s + w 1 s + w 2 s = 2)
    (hmean : ∀ i : Fin 3, q 0 * w i 0 + q 1 * w i 1 + q 2 * w i 2 = 1 - d i)
    (hS0 : SOf d w 0 ≠ 0) (hS1 : SOf d w 1 ≠ 0) (hS2 : SOf d w 2 ≠ 0) :
    detB d q w =
    (q 0 * q 1 * q 2 / (2 * SOf d w 0 * SOf d w 1 * SOf d w 2)) *
      det3 (fun i s => uOf d w i s - d i) * det3 (bOf d w) := by
  have hCmean : ∀ i : Fin 3, q 0 * COf d w i 0 + q 1 * COf d w i 1 + q 2 * COf d w i 2 = 0 := by
    intro i; dsimp only [COf]; linear_combination hmean i - (1 - d i) * hqsum
  have hB00 : BMat d q w 0 0 =
      q 0 * COf d w 0 0 * bOf d w 0 0 / SOf d w 0 +
      q 1 * COf d w 0 1 * bOf d w 0 1 / SOf d w 1 +
      q 2 * COf d w 0 2 * bOf d w 0 2 / SOf d w 2 := by
    simp only [BMat, Fin.sum_univ_three]
  have hB11 : BMat d q w 1 1 =
      q 0 * COf d w 1 0 * bOf d w 1 0 / SOf d w 0 +
      q 1 * COf d w 1 1 * bOf d w 1 1 / SOf d w 1 +
      q 2 * COf d w 1 2 * bOf d w 1 2 / SOf d w 2 := by
    simp only [BMat, Fin.sum_univ_three]
  have hB01 : BMat d q w 0 1 =
      q 0 * COf d w 0 0 * bOf d w 1 0 / SOf d w 0 +
      q 1 * COf d w 0 1 * bOf d w 1 1 / SOf d w 1 +
      q 2 * COf d w 0 2 * bOf d w 1 2 / SOf d w 2 := by
    simp only [BMat, Fin.sum_univ_three]
  have hB10 : BMat d q w 1 0 =
      q 0 * COf d w 1 0 * bOf d w 0 0 / SOf d w 0 +
      q 1 * COf d w 1 1 * bOf d w 0 1 / SOf d w 1 +
      q 2 * COf d w 1 2 * bOf d w 0 2 / SOf d w 2 := by
    simp only [BMat, Fin.sum_univ_three]
  set m01 := COf d w 0 0 * COf d w 1 1 - COf d w 1 0 * COf d w 0 1
  set m12 := COf d w 0 1 * COf d w 1 2 - COf d w 1 1 * COf d w 0 2
  set m20 := COf d w 0 2 * COf d w 1 0 - COf d w 1 2 * COf d w 0 0
  have hprop01 : q 0 * m01 = q 2 * m12 := by
    dsimp only [m01, m12]
    linear_combination COf d w 1 1 * hCmean 0 - COf d w 0 1 * hCmean 1
  have hprop12 : q 1 * m12 = q 0 * m20 := by
    dsimp only [m12, m20]
    linear_combination COf d w 1 2 * hCmean 0 - COf d w 0 2 * hCmean 1
  have hprop20 : q 2 * m20 = q 1 * m01 := by
    dsimp only [m20, m01]
    linear_combination COf d w 1 0 * hCmean 0 - COf d w 0 0 * hCmean 1
  have hw_eq : (fun i s => uOf d w i s - d i) = w := by
    funext i s; dsimp only [uOf]; ring
  rw [hw_eq]
  have hγ : 2 * (m01 + m12 + m20) = det3 w := by
    dsimp only [m01, m12, m20, COf, det3]
    have h20 : w 2 0 = 2 - w 0 0 - w 1 0 := by linarith [hwsum 0]
    have h21 : w 2 1 = 2 - w 0 1 - w 1 1 := by linarith [hwsum 1]
    have h22 : w 2 2 = 2 - w 0 2 - w 1 2 := by linarith [hwsum 2]
    rw [h20, h21, h22]
    ring
  have hb_det :
      SOf d w 2 * (bOf d w 0 0 * bOf d w 1 1 - bOf d w 1 0 * bOf d w 0 1) +
      SOf d w 0 * (bOf d w 0 1 * bOf d w 1 2 - bOf d w 1 1 * bOf d w 0 2) +
      SOf d w 1 * (bOf d w 0 2 * bOf d w 1 0 - bOf d w 1 2 * bOf d w 0 0) =
      d 2 * det3 (bOf d w) := by
    dsimp only [SOf, det3]
    ring
  have hm01_eq : m01 = q 2 * (m01 + m12 + m20) := by
    linear_combination -m01 * hqsum + hprop01 - hprop20
  have hm12_eq : m12 = q 0 * (m01 + m12 + m20) := by
    linear_combination -m12 * hqsum - hprop01 + hprop12
  have hm20_eq : m20 = q 1 * (m01 + m12 + m20) := by
    linear_combination -m20 * hqsum - hprop12 + hprop20
  dsimp only [detB]
  rw [hB00, hB11, hB01, hB10]
  have hnum :
      (q 0 * COf d w 0 0 * bOf d w 0 0 / SOf d w 0 +
       q 1 * COf d w 0 1 * bOf d w 0 1 / SOf d w 1 +
       q 2 * COf d w 0 2 * bOf d w 0 2 / SOf d w 2) *
      (q 0 * COf d w 1 0 * bOf d w 1 0 / SOf d w 0 +
       q 1 * COf d w 1 1 * bOf d w 1 1 / SOf d w 1 +
       q 2 * COf d w 1 2 * bOf d w 1 2 / SOf d w 2) -
      (q 0 * COf d w 0 0 * bOf d w 1 0 / SOf d w 0 +
       q 1 * COf d w 0 1 * bOf d w 1 1 / SOf d w 1 +
       q 2 * COf d w 0 2 * bOf d w 1 2 / SOf d w 2) *
      (q 0 * COf d w 1 0 * bOf d w 0 0 / SOf d w 0 +
       q 1 * COf d w 1 1 * bOf d w 0 1 / SOf d w 1 +
       q 2 * COf d w 1 2 * bOf d w 0 2 / SOf d w 2) =
      (q 0 * q 1 * m01 * SOf d w 2 * (bOf d w 0 0 * bOf d w 1 1 - bOf d w 1 0 * bOf d w 0 1) +
       q 1 * q 2 * m12 * SOf d w 0 * (bOf d w 0 1 * bOf d w 1 2 - bOf d w 1 1 * bOf d w 0 2) +
       q 2 * q 0 * m20 * SOf d w 1 * (bOf d w 0 2 * bOf d w 1 0 - bOf d w 1 2 * bOf d w 0 0)) /
      (SOf d w 0 * SOf d w 1 * SOf d w 2) := by
    field_simp [hS0, hS1, hS2]
    dsimp only [m01, m12, m20]
    ring
  rw [hnum]
  have hfactor :
      q 0 * q 1 * m01 * SOf d w 2 * (bOf d w 0 0 * bOf d w 1 1 - bOf d w 1 0 * bOf d w 0 1) +
      q 1 * q 2 * m12 * SOf d w 0 * (bOf d w 0 1 * bOf d w 1 2 - bOf d w 1 1 * bOf d w 0 2) +
      q 2 * q 0 * m20 * SOf d w 1 * (bOf d w 0 2 * bOf d w 1 0 - bOf d w 1 2 * bOf d w 0 0) =
      q 0 * q 1 * q 2 * (m01 + m12 + m20) * (d 2 * det3 (bOf d w)) := by
    rw [← hb_det]
    linear_combination
      q 0 * q 1 * SOf d w 2 * (bOf d w 0 0 * bOf d w 1 1 - bOf d w 1 0 * bOf d w 0 1) * hm01_eq +
      q 1 * q 2 * SOf d w 0 * (bOf d w 0 1 * bOf d w 1 2 - bOf d w 1 1 * bOf d w 0 2) * hm12_eq +
      q 2 * q 0 * SOf d w 1 * (bOf d w 0 2 * bOf d w 1 0 - bOf d w 1 2 * bOf d w 0 0) * hm20_eq
  rw [hfactor]
  field_simp [hd2_ne, hS0, hS1, hS2]
  rw [← hγ]
  ring

end ThreeState

end AKN3DB
