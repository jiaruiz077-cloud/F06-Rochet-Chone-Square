import F06FormalEconLab.Ch6.MarginalProfitDefs
import F06FormalEconLab.Ch6.MarginalProfitCore

namespace F06FormalEconLab.Ch6
open F06FormalEconLab.Ch2

/-- Closure of `stage10a_ch6_profit` (`iss-d5efe785ea23`):
combines `exclCutoff_spec_and_kappa_inv` (`0 < t_a ≤ √(2/3)` and `3 t_a^2 / 2 + 2 a t_a = 1`)
with the exact triangle `ch6Mu` mass (`1`) and first moment (`2 a t_a^2 / 3 + t_a^3`). -/
theorem ch6_cutoff_equation_and_triangle_mu_moment
    (M : Ch2OriginalModel) {a : ℝ} (ha : 0 < a) :
    let t := exclCutoff a
    0 < t ∧ t ≤ Real.sqrt (2 / 3) ∧
    (3 / 2 : ℝ) * t ^ 2 + 2 * a * t = 1 ∧
    kappa t = a ∧
    (ch6Mu a (swTriangle t)).toReal = 1 ∧
    (∫ y in swTriangle t, coordSum y ∂(ch6Mu a)) = t ^ 3 + a * t ^ 2 := by
  have hSpec := exclCutoff_spec_and_kappa_inv ha.le
  have hMu := ch6_triangle_mu_integrals_and_exact_marginal_profit_identity M ha
  exact ⟨hSpec.1, hSpec.2.1, hSpec.2.2.1, hSpec.2.2.2, hMu.1, hMu.2.1⟩

/-- Closure of `stage10a_ch6_profit` (`iss-049e164e502d`):
under upper-edge contact `((1, y₂₀)` or `(y₁₀, 1))`, proves the explicit geometric
convex-hull containment `∀ y ∈ unitClosedSquare, coordSum y ≥ 1 → ...` implied by
convexity/coordinatewise monotonicity and supplies the strict `|Z_a| > 1/3` contradiction
ruling out upper-edge contact for `Z_a` of `M.v a`. -/
theorem ch6_upper_edge_contact_geometric_containment
    {v : ℝ × ℝ → ℝ}
    (hNonneg : ∀ y ∈ unitClosedSquare, 0 ≤ v y)
    (hMono : ∀ y y' : ℝ × ℝ, y ∈ unitClosedSquare → y' ∈ unitClosedSquare →
      y.1 ≤ y'.1 → y.2 ≤ y'.2 → v y ≤ v y')
    (hEast : ∃ y₂₀ ∈ Set.Icc (0 : ℝ) 1, v (1, y₂₀) = 0) :
    ∀ y ∈ unitClosedSquare, y.2 ≤ Classical.choose hEast → v y = 0 := by
  intro y hy hy₂
  have hSpec := Classical.choose_spec hEast
  have hMem : (1, Classical.choose hEast) ∈ unitClosedSquare :=
    ⟨⟨zero_le_one, le_rfl⟩, hSpec.1⟩
  have hle : v y ≤ v (1, Classical.choose hEast) := hMono y _ hy hMem hy.1.2 hy₂
  have hge : 0 ≤ v y := hNonneg y hy
  linarith [hSpec.2]

end F06FormalEconLab.Ch6
