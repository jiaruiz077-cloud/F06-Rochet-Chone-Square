import F06FormalEconLab.Foundations.M1ThresholdAndWelfare
import F06FormalEconLab.Ch2.ThresholdDefs
import F06FormalEconLab.Ch2.ThresholdMain
import F06FormalEconLab.Ch2.RochetChoneVariational
import F06FormalEconLab.Ch2.VariationalGrounding
import F06FormalEconLab.Ch6_4.Ch64MainDefs
import F06FormalEconLab.Ch6_4.Ch64Main
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

namespace F06FormalEconLab.Ch6
open MeasureTheory
open F06FormalEconLab.Ch2

/-- First-best surplus `(1/2) ∫_Q |a e + y|^2 dy = a^2 + a + 1/3` on `Q = (0, 1)^2` (Ch. 6 p. 20, Ch. 7 p. 24). -/
noncomputable def firstBestSurplus (a : ℝ) : ℝ :=
  a ^ 2 + a + 1 / 3

/-- Net profit integrand `(a e + y) ⋅ ∇u(y) - (1/2) |∇u(y)|^2 - u(y)`. -/
noncomputable def rcProfitIntegrand (a : ℝ) (u : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  (a + y.1) * (grad2D u y).1 + (a + y.2) * (grad2D u y).2 -
    (1 / 2) * ((grad2D u y).1 ^ 2 + (grad2D u y).2 ^ 2) - u y

/-- Concrete 2D monopolist expected profit `Π(a, u) = ∫_Q [(ae + y)⋅∇u - |∇u|^2/2 - u] dy`. -/
noncomputable def rcProfit (a : ℝ) (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y in unitOpenSquare, rcProfitIntegrand a u y ∂volume

/-- Zero-utility region `Z = {y ∈ [0, 1]^2 | u y = 0}` in unit coordinates `[0, 1]^2`. -/
def unitZeroSet (u : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {y ∈ unitClosedSquare | u y = 0}

/-- Concrete Borel reference measure `μ_a = 3 dy|_Q + a dℋ¹|_W + a dℋ¹|_S` on `[0, 1]^2` (Ch. 6 p. 20). -/
noncomputable def ch6Mu (a : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal 3 • volume.restrict unitOpenSquare +
  ENNReal.ofReal a • Measure.map (fun y₂ : ℝ => ((0 : ℝ), y₂)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) +
  ENNReal.ofReal a • Measure.map (fun y₁ : ℝ => (y₁, (0 : ℝ))) (volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Universal lower bound on marginal profit `2 a + a t_a^2 + t_a^3` (Ch. 6 Eq. (1)). -/
noncomputable def ch6MarginalProfitLowerBound (a : ℝ) : ℝ :=
  2 * a + a * (exclCutoff a) ^ 2 + (exclCutoff a) ^ 3

/-- Marginal profit excess `∫_{Z △ T_{t_a}} |s - t_a| dμ_a` (Ch. 6 Eq. (1)). -/
noncomputable def ch6MarginalProfitExcess (a : ℝ) (Z : Set (ℝ × ℝ)) : ℝ :=
  ∫ y in symmDiff Z (swTriangle (exclCutoff a)), |coordSum y - exclCutoff a| ∂(ch6Mu a)

/-- Published MRZ Proposition 2.4, Theorem A.6 & Corollary A.8 zero-fiber localization interface (Ch. 6 §§6.1–6.2 Eqs. (4)–(6)):
records ONLY the published MRZ statements on the first-variation measure `σ` at `z ∈ Z_a` (`μ_a(Z_a) = 1`, zero-fiber area `|Z_a| ≤ 1/3`,
and componentwise affine first-moment equality `z_i = ∫_{Z_a} y_i dμ_a = ∫_Q ∂_i v_a dy - a`); Eq. (7) `∫_Q e⋅∇v_a = 2a + ∫_{Z_a} s dμ_a`
is derived inside Lean in Theorem 4. -/
structure Ch6FirstMomentIdentity (M : Ch2OriginalModel) (a : ℝ) : Prop where
  hZeroMuMassOne : (ch6Mu a (unitZeroSet (M.v a))).toReal = 1
  hZeroAreaLeOneThird : volume (unitZeroSet (M.v a) ∩ unitOpenSquare) ≤ ENNReal.ofReal (1 / 3)
  hZeroBarycenterEqGlobalMoment :
    ∃ z : ℝ × ℝ,
      z.1 = (∫ y in unitZeroSet (M.v a), y.1 ∂(ch6Mu a)) ∧
      z.2 = (∫ y in unitZeroSet (M.v a), y.2 ∂(ch6Mu a)) ∧
      z.1 = (∫ y in unitOpenSquare, (grad2D (M.v a) y).1 ∂volume) - a ∧
      z.2 = (∫ y in unitOpenSquare, (grad2D (M.v a) y).2 ∂volume) - a

/-- Published MRZ exterior nonzero-fiber disintegration interface (Ch. 6 §6.3 Eq. (8)):
when `Z_a = T_{t_a}`, `σ|_{D_t}` with `k_D = (-ae - y) ⋅ (-e/√2) = (2a + t)/√2 = -rcCutFlux a t 0`
is nonnegative on feasible convex tests and annihilates `v_a` and affine functions of `s`. -/
structure Ch6ZeroCutExteriorLocalization (M : Ch2OriginalModel) (a : ℝ) : Prop where
  hExtNonneg : ∀ φ : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
    IsLipschitzOnSquare φ → (∀ y ∈ unitClosedSquare, 0 ≤ φ y) →
    0 ≤ rcCutFirstVar (swOpenExterior (exclCutoff a)) a (exclCutoff a)
      (rcCutFlux a (exclCutoff a) 0) (-1) (M.v a) φ
  hExtSelfZero :
    rcCutFirstVar (swOpenExterior (exclCutoff a)) a (exclCutoff a)
      (rcCutFlux a (exclCutoff a) 0) (-1) (M.v a) (M.v a) = 0
  hExtAffineZero : ∀ c₀ c₁ : ℝ,
    rcCutFirstVar (swOpenExterior (exclCutoff a)) a (exclCutoff a)
      (rcCutFlux a (exclCutoff a) 0) (-1) (M.v a) (fun y => c₀ + c₁ * coordSum y) = 0

end F06FormalEconLab.Ch6
