import F06FormalEconLab.Foundations.M1ThresholdAndWelfare
import F06FormalEconLab.Ch2.ThresholdDefs
import F06FormalEconLab.Ch2.ThresholdMain
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Sqrt

namespace F06FormalEconLab.Ch3
open MeasureTheory

/-- Fixed exterior pentagon `D_r = {y ∈ (0, 1)^2 | r < y₁ + y₂}` (for `r = 1/8`). -/
def pentagonDomain (r : ℝ) : Set (ℝ × ℝ) :=
  {y ∈ F06FormalEconLab.Ch2.unitOpenSquare | r < y.1 + y.2}

/-- Cross-sectional Lebesgue slice length `L(s) = min(s, 2 - s)` on `(0, 2)`. -/
noncomputable def ch3ChordLength (s : ℝ) : ℝ :=
  if s < 1 then s else 2 - s

/-- Integrated exterior area `A(s) = ∫_s^2 L(t) dt` (`1 - s²/2` below `1`, `(2 - s)²/2` above `1`). -/
noncomputable def ch3AreaWeight (s : ℝ) : ℝ :=
  if s < 1 then 1 - s ^ 2 / 2 else (2 - s) ^ 2 / 2

/-- Universal Ch. 3 parameter-free vector field `F(y)` on `D_r`. -/
noncomputable def ch3FieldF (y : ℝ × ℝ) : ℝ × ℝ :=
  if y.1 + y.2 < 1 then
    ((3 / 2 - 1 / (y.1 + y.2) ^ 2) * y.1, (3 / 2 - 1 / (y.1 + y.2) ^ 2) * y.2)
  else
    ((3 * y.1 - 1) / 2, (3 * y.2 - 1) / 2)

/-- Band diagonal gradient slope `h(s) = 3s/4 - 1/(2s) = -κ(s)`. -/
noncomputable def ch3BandSlope (s : ℝ) : ℝ :=
  3 * s / 4 - 1 / (2 * s)

/-- Parameter-free band potential `H(s) = 3s²/8 - (1/2) log s`. -/
noncomputable def ch3BandPotential (s : ℝ) : ℝ :=
  3 * s ^ 2 / 8 - (1 / 2) * Real.log s

/-- Cut-shifted Ch. 3 exterior vector field `f_b(y) = F(y) - h(b) e`. -/
noncomputable def ch3ShiftedField (b : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  ((ch3FieldF y).1 - ch3BandSlope b, (ch3FieldF y).2 - ch3BandSlope b)

/-- Convex cone predicate on a real inner product space. -/
def IsConvexCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Set E) : Prop :=
  Convex ℝ K ∧ ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 ≤ t → t • x ∈ K

/-- Dual polar cone `C^∘ = {z | ∀ q ∈ C, ⟨z, q⟩ ≤ 0}`. -/
def polarCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E) : Set E :=
  {z : E | ∀ q ∈ C, inner ℝ z q ≤ 0}

/-- Variational characterization of Hilbert projection `p = P_K f` onto a convex cone `K`. -/
def IsConeProjection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Set E) (f p : E) : Prop :=
  p ∈ K ∧ ∀ q ∈ K, inner ℝ (f - p) (q - p) ≤ 0

/-- Paired primal–polar score `M(g, z) = 2⟨g, z⟩ - (1/2)‖f - g - z‖²` (Stage 2 Eq. (1)). -/
noncomputable def pairedCertScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g z : E) : ℝ :=
  2 * inner ℝ g z - (1 / 2) * ‖f - g - z‖ ^ 2

/-- Moreau primal–polar gap square `‖g + ξ - f‖² - 2⟨g, ξ⟩` (Ch. 3 Eq. (10)). -/
noncomputable def moreauGapSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g ξ : E) : ℝ :=
  ‖g + ξ - f‖ ^ 2 - 2 * inner ℝ g ξ

/-- Scalar cut-trace curvature observable `ℓ_b(u) = ∫_{-b}^b (d² - b²/3) U(b, d) dd`. -/
noncomputable def ch3CutTraceMoment (b : ℝ) (U_cut : ℝ → ℝ) : ℝ :=
  ∫ d in (-b)..b, (d ^ 2 - b ^ 2 / 3) * U_cut d

/-- Reference northeast barycentric bubble energy coefficient `a_T^3 / (5 L_T)`. -/
noncomputable def ch3RefBubbleEnergy (aT LT : ℝ) : ℝ :=
  aT ^ 3 / (5 * LT)

/-- Certified bracket specification `(l, u)` around `S_*` mapped to `a_* = κ(S_*)`. -/
def Ch3ThresholdBracketSpec (SStar aStar l u : ℝ) : Prop :=
  0 < l ∧ l < SStar ∧ SStar < u ∧ aStar = F06FormalEconLab.Ch2.kappa SStar

end F06FormalEconLab.Ch3
