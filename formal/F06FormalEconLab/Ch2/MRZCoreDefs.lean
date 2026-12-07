import F06FormalEconLab.Ch2.VariationalDefs
import F06FormalEconLab.Ch2.ContinuationMinimality
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace F06FormalEconLab.Ch2
open MeasureTheory

/-- Ch. 2 §2.3 corner-triangle cutoff chord: a paid two-ended supporting chord cutting off
a northwest (`c = (0, 1)`), southeast (`c = (1, 0)`), or northeast (`c = (1, 1)`) corner triangle
away from the origin zero neighborhood. -/
def IsCornerCutoffChord (v : ℝ × ℝ → ℝ) (c b₁ b₂ : ℝ × ℝ) : Prop :=
  b₁ ∈ unitBoundary ∧ b₂ ∈ unitBoundary ∧ b₁ ≠ b₂ ∧
  (∀ y ∈ segment ℝ b₁ b₂, 0 < v y) ∧
  (∃ (c₀ : ℝ) (p : ℝ × ℝ), IsSupportingAffine v c₀ p ∧
    affineContactSet v c₀ p = segment ℝ b₁ b₂) ∧
  ((c = (0, 1) ∧ ∃ α β : ℝ, β ∈ Set.Ioo (0 : ℝ) 1 ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧
      b₁ = (0, β) ∧ b₂ = (α, 1)) ∨
   (c = (1, 0) ∧ ∃ α β : ℝ, β ∈ Set.Ioo (0 : ℝ) 1 ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧
      b₁ = (β, 0) ∧ b₂ = (1, α)) ∨
   (c = (1, 1) ∧ ∃ α β : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧
      b₁ = (α, 1) ∧ b₂ = (1, β)))

/-- Unpacked paid two-ended chord predicate for a specific supporting affine plane `(c₀, p)`. -/
def IsPaidTwoEndedChordAt (v : ℝ × ℝ → ℝ) (c₀ : ℝ) (p : ℝ × ℝ) : Prop :=
  p ≠ (0, 0) ∧
  IsSupportingAffine v c₀ p ∧
  (∀ y ∈ affineContactSet v c₀ p, 0 < v y) ∧
  (∃ x₀ d : ℝ × ℝ, d ≠ (0, 0) ∧ ∀ y ∈ affineContactSet v c₀ p, ∃ t : ℝ, y = x₀ + t • d) ∧
  (affineContactSet v c₀ p ∩ unitOpenSquare).Nonempty ∧
  ∃ b₁ ∈ affineContactSet v c₀ p ∩ unitBoundary,
    ∃ b₂ ∈ affineContactSet v c₀ p ∩ unitBoundary, b₁ ≠ b₂

/-- Ch. 2 §2.6 small-parameter explicit lower barrier `H(y) = (3/2)(y₁ - (2-a)/3)_+^2 + a(y₂ - 1)`. -/
noncomputable def smallBarrierH (a : ℝ) (y : ℝ × ℝ) : ℝ :=
  (3 / 2) * (max (y.1 - (2 - a) / 3) 0) ^ 2 + a * (y.2 - 1)

/-- Ch. 2 §2.6 northeast corner perturbation `P_ε(y) = h + p(y₁ + y₂) + (3/4)(y₁ + y₂ - (2-ε))_+^2`. -/
noncomputable def nePerturb (h p ε : ℝ) (y : ℝ × ℝ) : ℝ :=
  h + p * (y.1 + y.2) + (3 / 4) * (max (y.1 + y.2 - (2 - ε)) 0) ^ 2

/-- MRZ-core + variational-calculus Ch. 2 interface **eliminating ALL 6 F06 original proof obligations**
(`hSWChordSlope`, `hInnerEq`, `hContinue`, `hClassify`, `hSmallBarrier`, and `hLargeParam`):
retains ONLY model feasibility & structural symmetry/monotonicity (`hNonneg`, `hConv`, `hSymm`, `hMono`),
MRZ inputs (`hZeroDiagNbhd`, `hCont`, `hNoPaid2DFace`, `hDiagDiff`, `hDiagSecondDerivBound`,
and cut/corner/interior/continuation/boundary variational splits of `J`). -/
structure Ch2MRZCoreModel where
  v : ℝ → ℝ × ℝ → ℝ
  hNonneg : ∀ a : ℝ, 0 < a → ∀ y ∈ unitClosedSquare, 0 ≤ v a y
  hConv : ∀ a : ℝ, 0 < a → ConvexOn ℝ unitClosedSquare (v a)
  hSymm : ∀ a : ℝ, 0 < a → ∀ y ∈ unitClosedSquare, v a (y.2, y.1) = v a y
  hMono : ∀ a : ℝ, 0 < a → ∀ y y' : ℝ × ℝ, y ∈ unitClosedSquare → y' ∈ unitClosedSquare →
    y.1 ≤ y'.1 → y.2 ≤ y'.2 → v a y ≤ v a y'
  hZeroDiagNbhd : ∀ a : ℝ, 0 < a → ∃ d ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) d, v a (t, t) = 0
  hCont : ∀ a : ℝ, 0 < a → ContinuousOn (v a) unitClosedSquare
  hNoPaid2DFace : ∀ a : ℝ, 0 < a → ∀ (c₀ : ℝ) (p : ℝ × ℝ), p ≠ (0, 0) →
    IsSupportingAffine (v a) c₀ p → interior (affineContactSet (v a) c₀ p) = ∅
  hDiagDiff : ∀ a : ℝ, 0 < a → ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (v a) (t, t)
  J : ℝ → (ℝ × ℝ → ℝ) → ℝ
  hMinimizer : ∀ a : ℝ, 0 < a → ∀ φ : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
    (∀ y ∈ unitClosedSquare, 0 ≤ φ y) → J a (v a) ≤ J a φ
  hMinimizerUnique : ∀ b : ℝ, 0 ≤ b → ∀ w : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare w → ContinuousOn w unitClosedSquare →
    (∀ y ∈ unitClosedSquare, 0 ≤ w y) →
    (∀ φ : ℝ × ℝ → ℝ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
      (∀ y ∈ unitClosedSquare, 0 ≤ φ y) → J b w ≤ J b φ) →
    ∀ y ∈ unitClosedSquare, v b y = w y
  hCutMassBalance : ∀ a S : ℝ, 0 < a → HasPaidSWChordAt (v a) S →
    ∀ h p : ℝ, 0 < p → IsSupportingAffine (v a) h (p, p) →
      affineContactSet (v a) h (p, p) = swChord S →
      (S ^ 2 / 2) - ((2 * p - 2 * a - S) / Real.sqrt 2) * (Real.sqrt 2 * S) = 1 ∧ p ≤ a
  hCornerVariationalSplit : ∀ a : ℝ, 0 < a → ∀ c b₁ b₂ : ℝ × ℝ,
    IsCornerCutoffChord (v a) c b₁ b₂ →
    ∃ (L_D : (ℝ × ℝ → ℝ) → ℝ) (D_D : ℝ),
      0 ≤ L_D (cornerQuadratic a c) ∧
      L_D (v a) = 0 ∧
      0 ≤ D_D ∧
      L_D (cornerQuadratic a c) - L_D (v a) = -D_D ∧
      (D_D = 0 → ∃ k : ℝ, ∀ y ∈ segment ℝ b₁ b₂, v a y = cornerQuadratic a c y + k)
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
  hDiagSecondDerivBound : ∀ a : ℝ, 0 < a → ¬ HasPaidTwoEndedChord (v a) →
    ∀ s t : ℝ, 0 < s → s ≤ t → t < 1 →
      fderiv ℝ (v a) (t, t) (1, 1) - fderiv ℝ (v a) (s, s) (1, 1) ≤ 6 * (t - s)
  hNEVariationalSplit : ∀ a h p ε : ℝ, 0 < a →
    IsSupportingAffine (v a) h (p, p) →
    v a (1, 1) = h + 2 * p →
    0 < ε → ε ≤ 1 →
    let P_ε := nePerturb h p ε
    let w_ε := fun y => max (P_ε y - v a y) 0
    let v_ε := fun y => max (v a y) (P_ε y)
    ∃ D_ε : ℝ, 0 ≤ D_ε ∧
      J a v_ε - J a (v a) =
        (∫ y₂ in (1 - ε)..1, (p + (3 / 2) * (y₂ + ε - 1) - (a + 1)) * w_ε (1, y₂)) +
        (∫ y₁ in (1 - ε)..1, (p + (3 / 2) * (y₁ + ε - 1) - (a + 1)) * w_ε (y₁, 1)) -
        (1 / 2) * D_ε ∧
      (D_ε = 0 → ∀ y ∈ unitClosedSquare, w_ε y = 0)
  hSmallBarrierVariational : ∀ a : ℝ, 0 < a → a < 2 →
    let w := fun y => max (smallBarrierH a y - v a y) 0
    let v_max := fun y => max (v a y) (smallBarrierH a y)
    ∃ D_H : ℝ, 0 ≤ D_H ∧
      J a v_max - J a (v a) =
        -(∫ x in (0 : ℝ)..1, w (x, 1)) - (1 / 2) * D_H ∧
      (D_H = 0 → ∀ y ∈ unitClosedSquare, w y = 0)

end F06FormalEconLab.Ch2
