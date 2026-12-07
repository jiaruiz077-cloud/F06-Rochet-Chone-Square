import F06FormalEconLab.Ch4_4.Defs
import F06FormalEconLab.Ch4_4.Reflection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.QuadraticDiscriminant

namespace F06FormalEconLab.Ch4_4
open MeasureTheory

/-- Squared Euclidean norm `x₁² + x₂²` on `ℝ × ℝ`. -/
def sqNorm2D (x : ℝ × ℝ) : ℝ :=
  x.1 ^ 2 + x.2 ^ 2

/-- Euclidean norm `√(x₁² + x₂²)` on `ℝ × ℝ`. -/
noncomputable def euclidNorm2D (x : ℝ × ℝ) : ℝ :=
  Real.sqrt (sqNorm2D x)

/-- Supporting subgradient `p ∈ ∂_D W(x)` on `D ⊆ ℝ × ℝ`. -/
def IsSubgrad2D (D : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) (x p : ℝ × ℝ) : Prop :=
  x ∈ D ∧ ∀ y ∈ D, W x + p.1 * (y.1 - x.1) + p.2 * (y.2 - x.2) ≤ W y

/-- Uniform local quadratic support error bound `W(y) - (W(x) + p⋅(y-x)) ≤ C‖y-x‖²` on `B_δ(x) ⊆ D`. -/
def HasQuadraticSupportAt (D : Set (ℝ × ℝ)) (W : ℝ × ℝ → ℝ) (C δ : ℝ) (x p : ℝ × ℝ) : Prop :=
  0 ≤ C ∧
  0 < δ ∧
  (∀ y : ℝ × ℝ, sqNorm2D (y.1 - x.1, y.2 - x.2) < δ ^ 2 → y ∈ D) ∧
  ∀ y ∈ D, sqNorm2D (y.1 - x.1, y.2 - x.2) < δ ^ 2 →
    W y - (W x + p.1 * (y.1 - x.1) + p.2 * (y.2 - x.2)) ≤ C * sqNorm2D (y.1 - x.1, y.2 - x.2)

/-- Ch. 4.4 §3.4 affine lift linear tilt `ℓ(x) = (h / (2r))(x₁ + r)`. -/
noncomputable def reflLiftL (h r : ℝ) (x : ℝ × ℝ) : ℝ :=
  (h / (2 * r)) * (x.1 + r)

end F06FormalEconLab.Ch4_4
