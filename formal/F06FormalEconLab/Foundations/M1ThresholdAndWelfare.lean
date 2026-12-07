import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace F06FormalEconLab.Foundations

/-!
F06 Rochet-Chone Square Screening Model — M1 Machine-Verified Foundation Suite.
Directly reused from Wave 9 verified artifact (`F06_M1_Verified.lean`).
Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero custom axioms.
-/

/-- E2 sufficient existence energy bound: for all `a >= 9`, `phi(a - 4/5) > 2*a + 2/3`. -/
theorem f06_sufficient_bound_a_ge_9 (a : ℝ) (ha : 9 ≤ a) :
    2 * a + 2 / 3 < (8 / 25) * (a - 4 / 5) ^ 2 - (64 / 375) * (a - 4 / 5) := by
  have hsq : 0 ≤ (a - 9) ^ 2 := sq_nonneg (a - 9)
  have hdiff :
      (8 / 25) * (a - 4 / 5) ^ 2 - (64 / 375) * (a - 4 / 5) - (2 * a + 2 / 3) =
        (8 / 25) * (a - 9) ^ 2 + (1154 / 375) * (a - 9) + 544 / 375 := by
    ring
  linarith

/-- Exact D1 exclusion triangle boundary identity, upper bound `L <= sqrt(2/3)`, and strict antitone property. -/
theorem f06_exclusion_boundary_identity (a L : ℝ) (ha : 0 ≤ a) (hL : 0 < L)
    (heq : (3 / 2) * L ^ 2 + 2 * a * L = 1) :
    L = (Real.sqrt (4 * a ^ 2 + 6) - 2 * a) / 3 ∧ L ≤ Real.sqrt (2 / 3) := by
  have hdisc_pos : 0 < 4 * a ^ 2 + 6 := by positivity
  have hsq_eq : (3 * L + 2 * a) ^ 2 = (Real.sqrt (4 * a ^ 2 + 6)) ^ 2 := by
    rw [Real.sq_sqrt (le_of_lt hdisc_pos)]
    linarith [show (3 * L + 2 * a) ^ 2 = 6 * ((3 / 2) * L ^ 2 + 2 * a * L) + 4 * a ^ 2 by ring]
  have hsum_pos : 0 < 3 * L + 2 * a := by linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (4 * a ^ 2 + 6) := Real.sqrt_nonneg _
  have hlin : 3 * L + 2 * a = Real.sqrt (4 * a ^ 2 + 6) := by
    nlinarith
  refine ⟨by linarith, ?_⟩
  have h23_nonneg : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have hLsq : L ^ 2 ≤ (Real.sqrt (2 / 3)) ^ 2 := by
    rw [Real.sq_sqrt h23_nonneg]
    have haL : 0 ≤ 2 * a * L := by positivity
    linarith
  have hsqrt23_nonneg : 0 ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg _
  nlinarith

theorem f06_exclusion_boundary_strict_antitone (a₁ a₂ L₁ L₂ : ℝ)
    (ha₁ : 0 ≤ a₁) (ha : a₁ < a₂) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h1 : (3 / 2) * L₁ ^ 2 + 2 * a₁ * L₁ = 1)
    (h2 : (3 / 2) * L₂ ^ 2 + 2 * a₂ * L₂ = 1) :
    L₂ < L₁ := by
  have hfactor :
      ((3 / 2) * (L₁ + L₂) + 2 * a₁) * (L₁ - L₂) = 2 * (a₂ - a₁) * L₂ := by
    nlinarith
  have hcoeff_pos : 0 < (3 / 2) * (L₁ + L₂) + 2 * a₁ := by nlinarith
  have hrhs_pos : 0 < 2 * (a₂ - a₁) * L₂ := by nlinarith
  nlinarith

/-- B4 Case 2 and Chapter 4 symmetric PSD Hessian bounds (`trace = 3`, `det <= 9/4`, `q' <= 3`). -/
theorem f06_diagonal_hessian_trace_and_det_bound (α β : ℝ)
    (htrace : 2 * α = 3) (hpsd : 0 ≤ α ^ 2 - β ^ 2) :
    α + β ≤ 3 ∧ α ^ 2 - β ^ 2 ≤ 9 / 4 := by
  have hα : α = 3 / 2 := by linarith
  subst hα
  have hβsq : β ^ 2 ≤ 9 / 4 := by linarith
  have hβ_le : β ≤ 3 / 2 := by nlinarith [sq_nonneg (β - 3 / 2)]
  exact ⟨by linarith, by nlinarith [sq_nonneg β]⟩

/-- Section 3 / Continuation threshold map `tau(s) = 1/(2s) - 3s/4` nonnegativity, root, and strict antitone property. -/
theorem f06_threshold_map_strict_antitone (s₁ s₂ : ℝ)
    (hs₁ : 0 < s₁) (hs : s₁ < s₂) (hs₂_ub : s₂ ^ 2 ≤ 2 / 3) :
    0 ≤ 1 / (2 * s₂) - 3 * s₂ / 4 ∧
      1 / (2 * s₂) - 3 * s₂ / 4 < 1 / (2 * s₁) - 3 * s₁ / 4 ∧
      1 / (2 * Real.sqrt (2 / 3)) - 3 * Real.sqrt (2 / 3) / 4 = 0 := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ hs
  have h_nonneg : 0 ≤ 1 / (2 * s₂) - 3 * s₂ / 4 := by
    rw [sub_nonneg]
    field_simp
    nlinarith
  have h_antitone : 1 / (2 * s₂) - 3 * s₂ / 4 < 1 / (2 * s₁) - 3 * s₁ / 4 := by
    rw [sub_lt_sub_iff]
    field_simp
    nlinarith
  have h_pos_sqrt : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have h_sq_sqrt : (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have h_root : 1 / (2 * Real.sqrt (2 / 3)) - 3 * Real.sqrt (2 / 3) / 4 = 0 := by
    field_simp
    linarith
  exact ⟨h_nonneg, h_antitone, h_root⟩

/-- Section E2 pointwise positive-part quadratic lower bound `X^2 - 2*X*Y <= (max (X - Y) 0)^2`. -/
theorem f06_pointwise_pos_part_ineq (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 < Y) :
    X ^ 2 - 2 * X * Y ≤ (max (X - Y) 0) ^ 2 := by
  by_cases hle : X ≤ Y
  · have hmax : max (X - Y) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
    rw [hmax]
    nlinarith
  · have hge : 0 ≤ X - Y := by linarith
    have hmax : max (X - Y) 0 = X - Y := max_eq_left hge
    rw [hmax]
    nlinarith [sq_nonneg Y]

/-- Chapter 7 post-onset marginal welfare identity and strict separate-selling gap signs (for `0 < zeta^2 <= 2/3`),
    plus the exact rational certificate for the unconditional lower bracket `a_* > 2949/100000`. -/
theorem f06_post_onset_welfare_and_lower_cert (a ζ : ℝ)
    (ha : 1 ≤ a) (hζ : 0 < ζ) (hbal : 2 * a * ζ + (3 / 2) * ζ ^ 2 = 1) :
    let piPrime := (1 - ζ ^ 2 / 2) * (2 * a + ζ)
    let cPrime := 1 - ζ + ζ ^ 3 / 6
    let wPrime := 2 * a + 1 - a * ζ ^ 2 - ζ ^ 3 / 3
    let piSep := 2 * a
    let cSep := (1 : ℝ)
    let wSep := 2 * a + 1
    piPrime + cPrime = wPrime ∧
      0 < piPrime - piSep ∧
      piPrime - piSep = ζ / 2 + ζ ^ 3 / 4 ∧
      cPrime - cSep < 0 ∧
      wPrime - wSep = -ζ / 2 + 5 * ζ ^ 3 / 12 ∧
      ((3 / 2 : ℝ) * (79707 / 100000 - (2 - 2949 / 100000) / 3) ^ 2 +
          (2949 / 100000) * (1 / 10000000 - 1) > 0 ∧
        1 - (3 / 2 : ℝ) * (79707 / 100000 + 1 / 10000000) ^ 2 -
          2 * (2949 / 100000) * (79707 / 100000 + 1 / 10000000) > 0) := by
  have h_az : a * ζ = 1 / 2 - (3 / 4) * ζ ^ 2 := by linarith
  have h_az2 : a * ζ ^ 2 = ζ / 2 - (3 / 4) * ζ ^ 3 := by
    calc
      a * ζ ^ 2 = (a * ζ) * ζ := by ring
      _ = (1 / 2 - (3 / 4) * ζ ^ 2) * ζ := by rw [h_az]
      _ = ζ / 2 - (3 / 4) * ζ ^ 3 := by ring
  have h_sum :
      (1 - ζ ^ 2 / 2) * (2 * a + ζ) + (1 - ζ + ζ ^ 3 / 6) =
        2 * a + 1 - a * ζ ^ 2 - ζ ^ 3 / 3 := by
    ring
  have h_pi_diff :
      (1 - ζ ^ 2 / 2) * (2 * a + ζ) - 2 * a = ζ / 2 + ζ ^ 3 / 4 := by
    linarith [h_az2]
  have h_pi_pos : 0 < (1 - ζ ^ 2 / 2) * (2 * a + ζ) - 2 * a := by
    rw [h_pi_diff]
    positivity
  have h_z2_lt : ζ ^ 2 ≤ 2 / 3 := by
    have h2az : 2 ≤ 2 * a := by linarith
    nlinarith
  have h_cs_neg : 1 - ζ + ζ ^ 3 / 6 - 1 < 0 := by
    have hcube : ζ ^ 3 ≤ (2 / 3) * ζ := by nlinarith
    linarith
  have h_w_diff :
      (2 * a + 1 - a * ζ ^ 2 - ζ ^ 3 / 3) - (2 * a + 1) =
        -ζ / 2 + 5 * ζ ^ 3 / 12 := by
    linarith [h_az2]
  have h_cert1 :
      (3 / 2 : ℝ) * (79707 / 100000 - (2 - 2949 / 100000) / 3) ^ 2 +
        (2949 / 100000) * (1 / 10000000 - 1) > 0 := by
    norm_num
  have h_cert2 :
      1 - (3 / 2 : ℝ) * (79707 / 100000 + 1 / 10000000) ^ 2 -
        2 * (2949 / 100000) * (79707 / 100000 + 1 / 10000000) > 0 := by
    norm_num
  exact ⟨h_sum, h_pi_pos, h_pi_diff, h_cs_neg, h_w_diff, h_cert1, h_cert2⟩

end F06FormalEconLab.Foundations
