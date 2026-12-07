import F06FormalEconLab.Foundations.M1ThresholdAndWelfare
import F06FormalEconLab.Ch2.ThresholdDefs
import F06FormalEconLab.Ch2.ThresholdMain
import F06FormalEconLab.Ch4_4.Defs
import F06FormalEconLab.Ch4_4.Reflection
import F06FormalEconLab.Ch4_4.LocalC11Defs
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Sqrt

namespace F06FormalEconLab.Ch4
open MeasureTheory

/-- Open product square `(a, a + 1)^2` bought by unique interior types (Ch. 4 §4.2). -/
def openProductSquare (a : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo a (a + 1) ×ˢ Set.Ioo a (a + 1)

/-- Open northeast quarter disk `Q ∩ B_R(1, 1)` of radius `R`. -/
def neQuarterDisk (R : ℝ) : Set (ℝ × ℝ) :=
  {y ∈ F06FormalEconLab.Ch2.unitOpenSquare | (y.1 - 1) ^ 2 + (y.2 - 1) ^ 2 < R ^ 2}

/-- Ch. 4 §4.6 diagonal quarter-disk length `L = 1 / (2√2)`. -/
noncomputable def ch4UpperBoundL : ℝ :=
  1 / (2 * Real.sqrt 2)

/-- Ch. 4 §4.6 upper onset bound `√((2 - L)² - 3/2)` (`≈ 1.10035741358`). -/
noncomputable def ch4UpperBoundA : ℝ :=
  Real.sqrt ((2 - ch4UpperBoundL) ^ 2 - 3 / 2)

/-- Ch. 4 §4.6 dual lower chord bound `(2(2 - L) - √(4(2 - L)² - 6)) / 3` (`≈ 0.3640594638`). -/
noncomputable def ch4LowerBoundS : ℝ :=
  (2 * (2 - ch4UpperBoundL) - Real.sqrt (4 * (2 - ch4UpperBoundL) ^ 2 - 6)) / 3

/-- Determinant `h₁₁ h₂₂ - h₁₂²` of a symmetric `2×2` Hessian matrix. -/
def hessianDet2D (h₁₁ h₁₂ h₂₂ : ℝ) : ℝ :=
  h₁₁ * h₂₂ - h₁₂ ^ 2

/-- Squared modulus `(h₁₁ - 3/2)² + h₁₂²` of the holomorphic traceless Hessian `h₁₁ - 3/2 - i h₁₂`. -/
noncomputable def tracelessModSq (h₁₁ h₁₂ : ℝ) : ℝ :=
  (h₁₁ - 3 / 2) ^ 2 + h₁₂ ^ 2

end F06FormalEconLab.Ch4
