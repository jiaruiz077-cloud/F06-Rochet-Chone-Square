import F06FormalEconLab.Ch2.ThresholdDefs
import F06FormalEconLab.Ch2.ThresholdMain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

namespace F06FormalEconLab.Ch2
open MeasureTheory

/-- Ch. 2 §2.4 Eq. (6): exact inner-triangle first-variation operator centered at `h_b`. -/
noncomputable def innerFirstVariation (b S : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  3 * (∫ y in swTriangle (exclCutoff b), φ y ∂volume) +
  b * (∫ s in (0 : ℝ)..(exclCutoff b), (φ (s, 0) + φ (0, s))) +
  (∫ s in (exclCutoff b)..S,
    (b - innerProfileDeriv b s) *
      (φ (s, 0) + φ (0, s) - (2 / s) * (∫ x in (0 : ℝ)..s, φ (x, s - x))))

/-- Ch. 2 §2.3 strict convex corner quadratic barrier `q(y) = (3/4)|y-c|^2 + (ae+c)⋅(y-c)`. -/
noncomputable def cornerQuadratic (a : ℝ) (c y : ℝ × ℝ) : ℝ :=
  (3 / 4) * ((y.1 - c.1) ^ 2 + (y.2 - c.2) ^ 2) +
    (a + c.1) * (y.1 - c.1) + (a + c.2) * (y.2 - c.2)

/-- Reduced Ch. 2 variational-PDE model **eliminating `hSWChordSlope`, `hInnerEq`, and `hContinue`**:
retains ONLY model feasibility (`hNonneg`, `hConv`), MRZ inputs (`hCont`, `hNoPaid2DFace`,
Eq. (1)-(2) variational split & cut mass balance), §2.3 geometric chord classification `hClassify`,
and §2.6 endpoint bounds `hLargeParam` / `hSmallBarrier`. -/
structure Ch2PrimitiveModel where
  v : ℝ → ℝ × ℝ → ℝ
  hNonneg : ∀ a : ℝ, 0 < a → ∀ y ∈ unitClosedSquare, 0 ≤ v a y
  hConv : ∀ a : ℝ, 0 < a → ConvexOn ℝ unitClosedSquare (v a)
  hCont : ∀ a : ℝ, 0 < a → ContinuousOn (v a) unitClosedSquare
  hNoPaid2DFace : ∀ a : ℝ, 0 < a → ∀ (c₀ : ℝ) (p : ℝ × ℝ), p ≠ (0, 0) →
    IsSupportingAffine (v a) c₀ p → interior (affineContactSet (v a) c₀ p) = ∅
  hClassify : ∀ a : ℝ, 0 < a → HasPaidTwoEndedChord (v a) → ∃ S : ℝ, HasPaidSWChordAt (v a) S
  hCutMassBalance : ∀ a S : ℝ, 0 < a → HasPaidSWChordAt (v a) S →
    ∀ h p : ℝ, 0 < p → IsSupportingAffine (v a) h (p, p) →
      affineContactSet (v a) h (p, p) = swChord S →
      (S ^ 2 / 2) - ((2 * p - 2 * a - S) / Real.sqrt 2) * (Real.sqrt 2 * S) = 1 ∧ p ≤ a
  hInnerVariationalSplit : ∀ a S : ℝ, 0 < a → HasPaidSWChordAt (v a) S →
    S ≤ Real.sqrt (2 / 3) → exclCutoff a < S →
    ∃ (J_T : (ℝ × ℝ → ℝ) → ℝ) (L_T : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ)
      (D_T : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ),
      0 ≤ D_T (v a) (fun y => innerProfile a (coordSum y)) ∧
      0 ≤ D_T (fun y => innerProfile a (coordSum y)) (v a) ∧
      J_T (v a) - J_T (fun y => innerProfile a (coordSum y)) =
        L_T (fun y => innerProfile a (coordSum y)) (v a) -
        L_T (fun y => innerProfile a (coordSum y)) (fun y => innerProfile a (coordSum y)) +
        (1 / 2) * D_T (v a) (fun y => innerProfile a (coordSum y)) ∧
      J_T (fun y => innerProfile a (coordSum y)) - J_T (v a) =
        L_T (v a) (fun y => innerProfile a (coordSum y)) -
        L_T (v a) (v a) +
        (1 / 2) * D_T (fun y => innerProfile a (coordSum y)) (v a) ∧
      (∀ φ, L_T (fun y => innerProfile a (coordSum y)) φ = innerFirstVariation a S φ) ∧
      0 ≤ L_T (v a) (fun y => innerProfile a (coordSum y)) ∧
      L_T (v a) (v a) = 0 ∧
      (D_T (v a) (fun y => innerProfile a (coordSum y)) = 0 →
        ∃ c₀ : ℝ, (∀ y ∈ swTriangle S, v a y = innerProfile a (coordSum y) + c₀) ∧
          J_T (v a) - J_T (fun y => innerProfile a (coordSum y)) = c₀)
  J : ℝ → (ℝ × ℝ → ℝ) → ℝ
  hMinimizerUnique : ∀ b : ℝ, 0 ≤ b → ∀ w : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare w → ContinuousOn w unitClosedSquare →
    (∀ y ∈ unitClosedSquare, 0 ≤ w y) →
    (∀ φ : ℝ × ℝ → ℝ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
      (∀ y ∈ unitClosedSquare, 0 ≤ φ y) → J b w ≤ J b φ) →
    ∀ y ∈ unitClosedSquare, v b y = w y
  hContinuationVariationalSplit : ∀ a b S : ℝ, 0 < a → HasPaidSWChordAt (v a) S →
    S ≤ Real.sqrt (2 / 3) → kappa S < a → kappa S ≤ b →
    let V_b := continuationProfile a b S (v a)
    ∃ (L_ext : (ℝ × ℝ → ℝ) → ℝ) (D_b : (ℝ × ℝ → ℝ) → ℝ),
      (∀ φ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
        (∀ y ∈ unitClosedSquare, 0 ≤ φ y) →
        0 ≤ D_b φ ∧
        J b φ - J b V_b =
          (innerFirstVariation b S φ - innerFirstVariation b S (fun y => innerProfile b (coordSum y))) +
          (L_ext φ - L_ext V_b) + (1 / 2) * D_b φ) ∧
      (∀ φ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare → 0 ≤ L_ext φ) ∧
      L_ext V_b =
        L_ext (v a) +
        L_ext (fun y => (b - a) * (coordSum y - S) + innerProfile b S - innerProfile a S) ∧
      L_ext (v a) = 0 ∧
      L_ext (fun y => (b - a) * (coordSum y - S) + innerProfile b S - innerProfile a S) = 0
  hLargeParam : ∀ a : ℝ, 2 ≤ a → HasPaidTwoEndedChord (v a)
  hSmallBarrier : ∀ a : ℝ, 0 < a → a < 2 → HasPaidTwoEndedChord (v a) → lowerBarrierB a ≤ 0

end F06FormalEconLab.Ch2
