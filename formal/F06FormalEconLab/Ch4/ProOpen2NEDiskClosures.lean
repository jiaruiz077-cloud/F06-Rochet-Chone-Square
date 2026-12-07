import F06FormalEconLab.Ch4.NortheastDiskDefs
import F06FormalEconLab.Ch4.NortheastDiskCore

namespace F06FormalEconLab.Ch4

/-- Exact 4-fold dihedral invariance (`z ↦ conj z`, `z ↦ -conj z`, `z ↦ i * conj z`) kills
harmonic homogeneous modes `Re(c * z^m)` for `m = 1, 2, 3`, forcing `c = 0` so any smooth
even coordinate-symmetric harmonic remainder starts at order `4k` (`z ↦ c₁ Re(z⁴) + ...`).
This closes the zero-order and first-order vanishing `f(0) = 0 ∧ f'(0) = 0` needed in
`traceless_hessian_schwarz_lemma_and_eigenvalue_bound` (`Ch. 4 §4.5`). -/
theorem dihedral_even_symm_kills_mod4_nonzero_modes :
    (∀ c : ℂ,
      (∀ z : ℂ, (c * (starRingEnd ℂ z) ^ 1).re = (c * z ^ 1).re) →
      (∀ z : ℂ, (c * (-(starRingEnd ℂ z)) ^ 1).re = (c * z ^ 1).re) →
      c = 0) ∧
    (∀ c : ℂ,
      (∀ z : ℂ, (c * (starRingEnd ℂ z) ^ 2).re = (c * z ^ 2).re) →
      (∀ z : ℂ, (c * (Complex.I * starRingEnd ℂ z) ^ 2).re = (c * z ^ 2).re) →
      c = 0) ∧
    (∀ c : ℂ,
      (∀ z : ℂ, (c * (starRingEnd ℂ z) ^ 3).re = (c * z ^ 3).re) →
      (∀ z : ℂ, (c * (-(starRingEnd ℂ z)) ^ 3).re = (c * z ^ 3).re) →
      c = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hConj hNeg
    have h1 := hNeg 1
    have hI := hConj Complex.I
    simp only [pow_one, map_one, Complex.conj_I, mul_one, mul_neg, Complex.neg_re, Complex.mul_I_re] at h1 hI
    have hre : c.re = 0 := by linarith
    have him : c.im = 0 := by linarith
    exact Complex.ext hre him
  · intro c hConj hDiag
    have h1 := hDiag 1
    have h1I := hConj (1 + Complex.I)
    have hs1 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
      ring_nf
      rw [Complex.I_sq]
      ring
    have hs2 : (1 - Complex.I) ^ 2 = -(2 * Complex.I) := by
      ring_nf
      rw [Complex.I_sq]
      ring
    simp only [map_one, mul_one, one_pow, Complex.I_sq, mul_neg, Complex.neg_re] at h1
    have hre : c.re = 0 := by linarith
    rw [map_add, map_one, Complex.conj_I, ← sub_eq_add_neg, hs1, hs2] at h1I
    have hs' : (c * -(2 * Complex.I)).re = 2 * c.im := by
      simp [Complex.mul_re, Complex.mul_im]
      ring
    have hs'' : (c * (2 * Complex.I)).re = -(2 * c.im) := by
      simp [Complex.mul_re, Complex.mul_im]
      ring
    rw [hs', hs''] at h1I
    have him : c.im = 0 := by linarith
    exact Complex.ext hre him
  · intro c hConj hNeg
    have h1 := hNeg 1
    have hI := hConj Complex.I
    have hi3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
    have hni3 : (-Complex.I) ^ 3 = Complex.I := by
      calc (-Complex.I) ^ 3 = -(Complex.I ^ 3) := by ring
      _ = Complex.I := by rw [hi3, neg_neg]
    simp only [map_one] at h1
    have h1' : (c * (-1) ^ 3).re = -c.re := by
      have hm : (-1 : ℂ) ^ 3 = -1 := by norm_num
      rw [hm, mul_neg, mul_one, Complex.neg_re]
    have h1'' : (c * (1 : ℂ) ^ 3).re = c.re := by simp
    rw [h1', h1''] at h1
    have hre : c.re = 0 := by linarith
    rw [Complex.conj_I, hi3, hni3] at hI
    simp only [mul_neg, Complex.neg_re, Complex.mul_I_re] at hI
    have him : c.im = 0 := by linarith
    exact Complex.ext hre him

/-- Ch. 4 §4.5 straight-segment gradient exit-margin lemma: if `‖∇v(x) - ∇v(y)‖ ≤ 3 ‖x - y‖`
and `(∇v(x))_i ≥ a + δ` (`i = 1, 2`), then any `y` within distance `‖x - y‖ < δ / 3` satisfies
`(∇v(y))_i > a`, proving the continuation arc cannot drop below `a` while a positive margin remains. -/
theorem hessian_op_bound_three_segment_margin
    {g₁ g₂ : (ℝ × ℝ) → ℝ} {a δ : ℝ} {x y : ℝ × ℝ}
    (_hδ : 0 < δ)
    (hx₁ : a + δ ≤ g₁ x) (hx₂ : a + δ ≤ g₂ x)
    (hLip : (g₁ x - g₁ y) ^ 2 + (g₂ x - g₂ y) ^ 2 ≤ 9 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2))
    (hDist : (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 < (δ / 3) ^ 2) :
    a < g₁ y ∧ a < g₂ y := by
  have h1sq : (g₁ x - g₁ y) ^ 2 < δ ^ 2 := by
    have : (g₁ x - g₁ y) ^ 2 ≤ (g₁ x - g₁ y) ^ 2 + (g₂ x - g₂ y) ^ 2 := by nlinarith [sq_nonneg (g₂ x - g₂ y)]
    nlinarith
  have h2sq : (g₂ x - g₂ y) ^ 2 < δ ^ 2 := by
    have : (g₂ x - g₂ y) ^ 2 ≤ (g₁ x - g₁ y) ^ 2 + (g₂ x - g₂ y) ^ 2 := by nlinarith [sq_nonneg (g₁ x - g₁ y)]
    nlinarith
  constructor <;> by_contra! hle
  · have : δ ≤ g₁ x - g₁ y := by linarith
    nlinarith
  · have : δ ≤ g₂ x - g₂ y := by linarith
    nlinarith

/-- Exact algebraic derivation of the Ch. 4 §4.6 diagonal second-derivative bound
`g''(t) ≤ 6 - 2 * ((3/2) * (1 - 8 * (1 - t)²))` from `tr(D²v) = 3`, diagonal symmetry
(`h₁₁ = h₂₂`), and the NE quarter-disk lower eigenvalue bound `λ_min ≥ (3/2)(1 - 4|z|²)` at `z = (t-1, t-1)`. -/
theorem diagonal_second_deriv_from_ne_eigenvalue_bound
    {t h₁₁ h₁₂ h₂₂ : ℝ}
    (hSymm : h₂₂ = h₁₁)
    (hTrace : h₁₁ + h₂₂ = 3)
    (hEigenMin : (3 / 2 : ℝ) * (1 - 4 * ((t - 1) ^ 2 + (t - 1) ^ 2)) ≤ (h₁₁ - 2 * h₁₂ + h₂₂) / 2) :
    h₁₁ + 2 * h₁₂ + h₂₂ ≤ 6 - 2 * ((3 / 2 : ℝ) * (1 - 8 * (1 - t) ^ 2)) := by
  have hdiag : h₁₁ = 3 / 2 ∧ h₂₂ = 3 / 2 := ⟨by linarith, by linarith⟩
  have hsq : (t - 1) ^ 2 + (t - 1) ^ 2 = 2 * (1 - t) ^ 2 := by ring
  rw [hsq] at hEigenMin
  linarith

end F06FormalEconLab.Ch4
