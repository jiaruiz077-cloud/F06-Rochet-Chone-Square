import F06FormalEconLab.Foundations.M1ThresholdAndWelfare
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

namespace F06FormalEconLab.Ch2

/-- Open unit square `Q = (0, 1)^2`. -/
def unitOpenSquare : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

/-- Closed unit square `Qbar = [0, 1]^2`. -/
def unitClosedSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Topological boundary `∂Q = [0, 1]^2 \ (0, 1)^2`. -/
def unitBoundary : Set (ℝ × ℝ) :=
  unitClosedSquare \ unitOpenSquare

/-- Anti-diagonal coordinate `s = y.1 + y.2`. -/
def coordSum (y : ℝ × ℝ) : ℝ :=
  y.1 + y.2

/-- Closed southwest triangle `Tbar_S = {y ∈ [0, 1]^2 | y.1 + y.2 ≤ S}`. -/
def swTriangle (S : ℝ) : Set (ℝ × ℝ) :=
  {y ∈ unitClosedSquare | coordSum y ≤ S}

/-- Closed southwest anti-diagonal chord `Cbar_S = {y ∈ [0, 1]^2 | y.1 + y.2 = S}`. -/
def swChord (S : ℝ) : Set (ℝ × ℝ) :=
  {y ∈ unitClosedSquare | coordSum y = S}

/-- Continuation threshold map `κ(S) = 1 / (2 S) - 3 S / 4`. -/
noncomputable def kappa (S : ℝ) : ℝ :=
  1 / (2 * S) - 3 * S / 4

/-- Exclusion cutoff `t_a = (sqrt(4 a^2 + 6) - 2 a) / 3`. -/
noncomputable def exclCutoff (a : ℝ) : ℝ :=
  (Real.sqrt (4 * a ^ 2 + 6) - 2 * a) / 3

/-- Exact 1D inner-triangle profile `h_b(s)`. -/
noncomputable def innerProfile (b s : ℝ) : ℝ :=
  if s ≤ exclCutoff b then 0
  else b * (s - exclCutoff b) + (3 / 8) * (s ^ 2 - (exclCutoff b) ^ 2) -
    (1 / 2) * Real.log (s / exclCutoff b)

/-- Derivative `h_b'(s)` matching zero smoothly at `s = t_b`. -/
noncomputable def innerProfileDeriv (b s : ℝ) : ℝ :=
  if s ≤ exclCutoff b then 0 else b + (3 / 4) * s - 1 / (2 * s)

/-- Exact continuation gluing `V_b` of an outer utility `v_a` across `coordSum y = S`. -/
noncomputable def continuationProfile (a b S : ℝ) (v_a : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  if coordSum y ≤ S then innerProfile b (coordSum y)
  else v_a y + (b - a) * (coordSum y - S) + innerProfile b S - innerProfile a S

/-- Small-parameter lower barrier test function `B(a) = (3/2) * (t_a - (2-a)/3)_+^2 - a`. -/
noncomputable def lowerBarrierB (a : ℝ) : ℝ :=
  (3 / 2) * (max (exclCutoff a - (2 - a) / 3) 0) ^ 2 - a

/-- Supporting affine lower bound `c₀ + p ⋅ y ≤ v y` on `[0, 1]^2`. -/
def IsSupportingAffine (v : ℝ × ℝ → ℝ) (c₀ : ℝ) (p : ℝ × ℝ) : Prop :=
  ∀ y ∈ unitClosedSquare, c₀ + p.1 * y.1 + p.2 * y.2 ≤ v y

/-- Contact face `{y ∈ [0, 1]^2 | v y = c₀ + p ⋅ y}`. -/
def affineContactSet (v : ℝ × ℝ → ℝ) (c₀ : ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {y ∈ unitClosedSquare | v y = c₀ + p.1 * y.1 + p.2 * y.2}

/-- Symmetric paid southwest chord `C_S` (`0 < S < 1`) with slope `(p, p)` (`p > 0`) and positive utility. -/
def HasPaidSWChordAt (v : ℝ × ℝ → ℝ) (S : ℝ) : Prop :=
  S ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ (h p : ℝ), 0 < p ∧ 0 < h + p * S ∧
      IsSupportingAffine v h (p, p) ∧ affineContactSet v h (p, p) = swChord S

/-- General paid two-ended chord: collinear supporting contact set (`p ≠ 0`, `v > 0`) entering `(0, 1)^2`
with two distinct endpoints on `∂Q`. -/
def HasPaidTwoEndedChord (v : ℝ × ℝ → ℝ) : Prop :=
  ∃ (c₀ : ℝ) (p : ℝ × ℝ),
    p ≠ (0, 0) ∧
    IsSupportingAffine v c₀ p ∧
    (∀ y ∈ affineContactSet v c₀ p, 0 < v y) ∧
    (∃ x₀ d : ℝ × ℝ, d ≠ (0, 0) ∧ ∀ y ∈ affineContactSet v c₀ p, ∃ t : ℝ, y = x₀ + t • d) ∧
    (affineContactSet v c₀ p ∩ unitOpenSquare).Nonempty ∧
    ∃ b₁ ∈ affineContactSet v c₀ p ∩ unitBoundary,
      ∃ b₂ ∈ affineContactSet v c₀ p ∩ unitBoundary, b₁ ≠ b₂

/-- Set `ℬ` of positive shift parameters `a > 0` admitting a paid two-ended chord. -/
def paidChordParams (v : ℝ → ℝ × ℝ → ℝ) : Set ℝ :=
  {a : ℝ | 0 < a ∧ HasPaidTwoEndedChord (v a)}

/-- Set of all southwest chord sums `S` realized at some parameter `a > 0`. -/
def paidSWChordSums (v : ℝ → ℝ × ℝ → ℝ) : Set ℝ :=
  {S : ℝ | ∃ a : ℝ, 0 < a ∧ HasPaidSWChordAt (v a) S}

/-- Explicit variational-PDE & MRZ interface for the Ch. 2 threshold theorem (zero hidden axioms):
records convexity, continuity, MRZ Thm 1.1 no-paid-2D-face, corner-triangle classification,
Eq. (4) slope/cutoff identity, inner-triangle profile uniqueness, exact continuation equality `V_b = v_b`,
and the large/small parameter endpoint bounds. -/
structure Ch2VariationalModel where
  v : ℝ → ℝ × ℝ → ℝ
  hConv : ∀ a : ℝ, 0 < a → ConvexOn ℝ unitClosedSquare (v a)
  hCont : ∀ a : ℝ, 0 < a → ContinuousOn (v a) unitClosedSquare
  hNoPaid2DFace : ∀ a : ℝ, 0 < a → ∀ (c₀ : ℝ) (p : ℝ × ℝ), p ≠ (0, 0) →
    IsSupportingAffine (v a) c₀ p → interior (affineContactSet (v a) c₀ p) = ∅
  hClassify : ∀ a : ℝ, 0 < a → HasPaidTwoEndedChord (v a) → ∃ S : ℝ, HasPaidSWChordAt (v a) S
  hSWChordSlope : ∀ a S : ℝ, 0 < a → HasPaidSWChordAt (v a) S →
    S ≤ Real.sqrt (2 / 3) ∧ kappa S < a
  hInnerEq : ∀ a S : ℝ, 0 < a → HasPaidSWChordAt (v a) S → S ≤ Real.sqrt (2 / 3) →
    (∀ y ∈ swTriangle S, v a y = innerProfile a (coordSum y)) ∧
    (∀ y ∈ unitClosedSquare, S < coordSum y →
      innerProfile a S + innerProfileDeriv a S * (coordSum y - S) < v a y)
  hContinue : ∀ a b S : ℝ, 0 < a → HasPaidSWChordAt (v a) S → S ≤ Real.sqrt (2 / 3) →
    kappa S ≤ b → ∀ y ∈ unitClosedSquare, v b y = continuationProfile a b S (v a) y
  hLargeParam : ∀ a : ℝ, 2 ≤ a → HasPaidTwoEndedChord (v a)
  hSmallBarrier : ∀ a : ℝ, 0 < a → a < 2 → HasPaidTwoEndedChord (v a) → lowerBarrierB a ≤ 0

end F06FormalEconLab.Ch2
