import F06FormalEconLab.Ch2.ThresholdDefs
import F06FormalEconLab.Ch2.ThresholdMain
import F06FormalEconLab.Ch3.ProjectionCertDefs
import F06FormalEconLab.Ch3.ProjectionCertCore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace F06FormalEconLab.Ch3_6
open F06FormalEconLab.Ch2 F06FormalEconLab.Ch3

/-- Computable exact rational Sylvester PSD check for symmetric 2×2 stress/Hessian matrices
`[[a, b], [b, c]]` (`0 ≤ a`, `0 ≤ c`, `b^2 ≤ a * c`). -/
def checkSymm2x2PSDQ (a b c : ℚ) : Bool :=
  decide (0 ≤ a ∧ 0 ≤ c ∧ b * b ≤ a * c)

/-- Soundness of `checkSymm2x2PSDQ`: a passing rational check proves quadratic form nonnegativity
on all `(v₁, v₂) : ℝ × ℝ`. -/
theorem checkSymm2x2PSDQ_sound {a b c : ℚ}
    (h : checkSymm2x2PSDQ a b c = true) (v : ℝ × ℝ) :
    0 ≤ (a : ℝ) * v.1 ^ 2 + 2 * (b : ℝ) * v.1 * v.2 + (c : ℝ) * v.2 ^ 2 := by
  simp only [checkSymm2x2PSDQ, decide_eq_true_eq] at h
  obtain ⟨ha, hc, hdet⟩ := h
  have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hcR : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hdetR : ((b : ℝ) * b) ≤ (a : ℝ) * c := by exact_mod_cast hdet
  rcases eq_or_lt_of_le haR with ha0 | haPos
  · have hb0 : (b : ℝ) = 0 := by nlinarith [sq_nonneg (b : ℝ)]
    rw [← ha0, hb0]
    simp only [zero_mul, mul_zero, zero_add]
    exact mul_nonneg hcR (sq_nonneg _)
  · have hcomp : (a : ℝ) * ((a : ℝ) * v.1 ^ 2 + 2 * (b : ℝ) * v.1 * v.2 + (c : ℝ) * v.2 ^ 2) =
        ((a : ℝ) * v.1 + (b : ℝ) * v.2) ^ 2 + ((a : ℝ) * c - (b : ℝ) * b) * v.2 ^ 2 := by
      ring
    have hrhs : 0 ≤ ((a : ℝ) * v.1 + (b : ℝ) * v.2) ^ 2 +
        ((a : ℝ) * c - (b : ℝ) * b) * v.2 ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdetR) (sq_nonneg _))
    nlinarith

/-- Computable exact rational triangle positive orientation check (`orient > 0`). -/
def checkOrientPosQ (x₀ y₀ x₁ y₁ x₂ y₂ : ℚ) : Bool :=
  decide (0 < (x₁ - x₀) * (y₂ - y₀) - (y₁ - y₀) * (x₂ - x₀))

/-- Soundness of `checkOrientPosQ`: passing check guarantees positive real signed determinant. -/
theorem checkOrientPosQ_sound {x₀ y₀ x₁ y₁ x₂ y₂ : ℚ}
    (h : checkOrientPosQ x₀ y₀ x₁ y₁ x₂ y₂ = true) :
    0 < ((x₁ : ℝ) - x₀) * ((y₂ : ℝ) - y₀) - ((y₁ : ℝ) - y₀) * ((x₂ : ℝ) - x₀) := by
  simp only [checkOrientPosQ, decide_eq_true_eq] at h
  exact_mod_cast h

/-- Computable exact rational P1 edge convexity slope-jump check: for two adjacent triangles
sharing edge `B - A` with orientation-normalized normal jump, ensures `c ≥ 0` and `(lo, hi)` outward enclosure. -/
def checkOutwardEnclosureQ (exactVal lo hi : ℚ) : Bool :=
  decide (lo ≤ exactVal ∧ exactVal ≤ hi)

theorem checkOutwardEnclosureQ_sound {exactVal lo hi : ℚ}
    (h : checkOutwardEnclosureQ exactVal lo hi = true) :
    (lo : ℝ) ≤ (exactVal : ℝ) ∧ (exactVal : ℝ) ≤ (hi : ℝ) := by
  simp only [checkOutwardEnclosureQ, decide_eq_true_eq] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

/-- Computable exact rational Moreau signed-margin check for `(M_lo, R_hi, N_hi)`:
checks `0 < M_lo ∧ 0 ≤ R_hi ∧ 0 ≤ N_hi ∧ R_hi * N_hi < M_lo * M_lo`, eliminating floating-point `sqrt`. -/
def checkSignedMarginPosQ (mLo rHi nHi : ℚ) : Bool :=
  decide (0 < mLo ∧ 0 ≤ rHi ∧ 0 ≤ nHi ∧ rHi * nHi < mLo * mLo)

/-- Soundness of `checkSignedMarginPosQ`: for any real `M ≥ mLo`, `0 ≤ R ≤ rHi`, `0 ≤ N ≤ nHi`,
passing the rational square check proves strict positivity `0 < M - √(R * N)`. -/
theorem checkSignedMarginPosQ_sound {mLo rHi nHi : ℚ}
    (h : checkSignedMarginPosQ mLo rHi nHi = true)
    {M R N : ℝ} (hM : (mLo : ℝ) ≤ M) (hR0 : 0 ≤ R) (hR : R ≤ rHi)
    (hN0 : 0 ≤ N) (hN : N ≤ nHi) :
    0 < M - Real.sqrt (R * N) := by
  simp only [checkSignedMarginPosQ, decide_eq_true_eq] at h
  obtain ⟨hmPos, hr0, hn0, hsq⟩ := h
  have hmPosR : (0 : ℝ) < mLo := by exact_mod_cast hmPos
  have hsqR : (rHi : ℝ) * nHi < (mLo : ℝ) * mLo := by exact_mod_cast hsq
  have hRN : R * N ≤ (rHi : ℝ) * nHi :=
    mul_le_mul hR hN hN0 (le_trans hR0 hR)
  have hlt : R * N < M ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (R * N) < M := by
    rw [← Real.sqrt_sq (lt_of_lt_of_le hmPosR hM).le]
    exact Real.sqrt_lt_sqrt (mul_nonneg hR0 hN0) hlt
  linarith

/-- Paid-Prefix Peeling monotonicity theorem (`F06_STAGE6_PAID_PREFIX_PEELING_20261206` README):
for any `P ≥ 0, Q ≥ 0` with `P ≤ R` and `Q ≤ N`, Cauchy–Schwarz gives
`√(R N) ≥ √(P Q) + √((R - P)(N - Q))` (verified in `ℝ` by squaring), ensuring that subtracting
exact known-prefix energies `(P, Q)` with lower bound `⟨e, u⟩_B ≥ -√(P Q)` cannot weaken
the exact Moreau signed lower score `M - √(R N)`. -/
theorem peeling_cs_radius_monotonicity
    {R N P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPR : P ≤ R) (hQN : Q ≤ N) :
    Real.sqrt (P * Q) + Real.sqrt ((R - P) * (N - Q)) ≤ Real.sqrt (R * N) := by
  have hRP : 0 ≤ R - P := sub_nonneg.mpr hPR
  have hNQ : 0 ≤ N - Q := sub_nonneg.mpr hQN
  have h1 : 0 ≤ Real.sqrt (P * Q) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt ((R - P) * (N - Q)) := Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := le_trans hP hPR
  have hN0 : 0 ≤ N := le_trans hQ hQN
  rw [← Real.sqrt_sq (add_nonneg h1 h2)]
  apply Real.sqrt_le_sqrt
  have hSq1 : Real.sqrt (P * Q) ^ 2 = P * Q := Real.sq_sqrt (mul_nonneg hP hQ)
  have hSq2 : Real.sqrt ((R - P) * (N - Q)) ^ 2 = (R - P) * (N - Q) :=
    Real.sq_sqrt (mul_nonneg hRP hNQ)
  have hProd : 4 * (P * Q) * ((R - P) * (N - Q)) ≤
      (R * N - P * Q - (R - P) * (N - Q)) ^ 2 := by
    have hEq : (R * N - P * Q - (R - P) * (N - Q)) ^ 2 -
        4 * (P * Q) * ((R - P) * (N - Q)) =
        (P * (N - Q) - Q * (R - P)) ^ 2 := by ring
    nlinarith [sq_nonneg (P * (N - Q) - Q * (R - P))]
  have hCross : 2 * Real.sqrt (P * Q) * Real.sqrt ((R - P) * (N - Q)) ≤
      R * N - P * Q - (R - P) * (N - Q) := by
    have hMid : 0 ≤ R * N - P * Q - (R - P) * (N - Q) := by
      have hId : R * N - P * Q - (R - P) * (N - Q) = P * (N - Q) + Q * (R - P) := by ring
      rw [hId]
      exact add_nonneg (mul_nonneg hP hNQ) (mul_nonneg hQ hRP)
    have hMul : (2 * Real.sqrt (P * Q) * Real.sqrt ((R - P) * (N - Q))) ^ 2 ≤
        (R * N - P * Q - (R - P) * (N - Q)) ^ 2 := by
      calc (2 * Real.sqrt (P * Q) * Real.sqrt ((R - P) * (N - Q))) ^ 2
          = 4 * Real.sqrt (P * Q) ^ 2 * Real.sqrt ((R - P) * (N - Q)) ^ 2 := by ring
        _ = 4 * (P * Q) * ((R - P) * (N - Q)) := by rw [hSq1, hSq2]
        _ ≤ _ := hProd
    nlinarith [mul_nonneg h1 h2]
  nlinarith

/-- Computable exact rational bracket transfer verifier: verifies `0 < sLo < sHi`,
`kappa sHi = aLo`, `kappa sLo = aHi`, and `aHi - aLo < wMax` over `ℚ`. -/
def checkBracketTransferQ (sLo sHi aLo aHi wMax : ℚ) : Bool :=
  decide (0 < sLo ∧ sLo < sHi ∧
    1 / (2 * sHi) - 3 * sHi / 4 = aLo ∧
    1 / (2 * sLo) - 3 * sLo / 4 = aHi ∧
    0 < aHi - aLo ∧ aHi - aLo < wMax)

/-- Soundness of `checkBracketTransferQ`: links verified rational interval arithmetic to `Ch2.kappa`
on `ℝ` and any threshold spec `Ch3ThresholdBracketSpec SStar aStar sLo sHi`. -/
theorem checkBracketTransferQ_sound {sLo sHi aLo aHi wMax : ℚ}
    (h : checkBracketTransferQ sLo sHi aLo aHi wMax = true)
    {SStar aStar : ℝ}
    (hSpec : Ch3ThresholdBracketSpec SStar aStar sLo sHi) :
    kappa (sHi : ℝ) = (aLo : ℝ) ∧
    kappa (sLo : ℝ) = (aHi : ℝ) ∧
    (aLo : ℝ) < aStar ∧ aStar < (aHi : ℝ) ∧
    0 < (aHi : ℝ) - (aLo : ℝ) ∧ (aHi : ℝ) - (aLo : ℝ) < (wMax : ℝ) := by
  simp only [checkBracketTransferQ, decide_eq_true_eq] at h
  obtain ⟨hs0, hslt, hkHi, hkLo, hw0, hwlt⟩ := h
  have hkHiR : kappa (sHi : ℝ) = (aLo : ℝ) := by
    unfold kappa
    exact_mod_cast hkHi
  have hkLoR : kappa (sLo : ℝ) = (aHi : ℝ) := by
    unfold kappa
    exact_mod_cast hkLo
  obtain ⟨hLower, hUpper, _⟩ :=
    ch3_bracket_transfer_to_aStar_and_cutTraceMoment_nonneg.1 _ _ _ _ hSpec
  rw [hkHiR] at hLower
  rw [hkLoR] at hUpper
  refine ⟨hkHiR, hkLoR, hLower, hUpper, by exact_mod_cast hw0, by exact_mod_cast hwlt⟩

end F06FormalEconLab.Ch3_6
