import F06FormalEconLab.Ch6_4.OpenEdgeDefs
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace F06FormalEconLab.Ch6_4
open MeasureTheory

/-- Open interior `(a, a+1) × (a, a+1)` of the translated square. -/
def openSquare (a : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo a (a + 1) ×ˢ Set.Ioo a (a + 1)

/-- Topological boundary `∂([a, a+1]^2) = closedSquare a \ openSquare a`. -/
def squareBoundary (a : ℝ) : Set (ℝ × ℝ) :=
  closedSquare a \ openSquare a

/-- Supporting subgradient `p ∈ ∂_S u(x)` on `S`. -/
def IsSupportingSubgradOn (S : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (x p : ℝ × ℝ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, u x + p.1 * (y.1 - x.1) + p.2 * (y.2 - x.2) ≤ u y

/-- Subdifferential contact fiber `L_p(u) = {x ∈ [a, a+1]^2 | p ∈ ∂u(x)}`. -/
def subgradFiber (a : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | IsSupportingSubgradOn (closedSquare a) u x p}

/-- A subset `L ⊆ ℝ × ℝ` lies on a single affine line (1-dimensional ambient hull). -/
def IsCollinearSet (L : Set (ℝ × ℝ)) : Prop :=
  ∃ x₀ v : ℝ × ℝ, v ≠ (0, 0) ∧ ∀ y ∈ L, ∃ t : ℝ, y = x₀ + t • v

/-- Concrete geometric one-ended paid bunching region `B₁ ⊆ Ω_a`:
interior points `x ∈ openSquare a` lying on a non-singleton, 1-dimensional (collinear),
paid (`p ≠ 0`) subdifferential contact fiber with a unique boundary endpoint in `∂Ω_a`. -/
def oneEndedBunchingRegion (a : ℝ) (u : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {x ∈ openSquare a |
    ∃ p : ℝ × ℝ, p ≠ (0, 0) ∧
      x ∈ subgradFiber a u p ∧
      (subgradFiber a u p).Nontrivial ∧
      IsCollinearSet (subgradFiber a u p) ∧
      ∃! b : ℝ × ℝ, b ∈ subgradFiber a u p ∩ squareBoundary a}

/-- Closed west edge `{x | x.1 = a ∧ x.2 ∈ [a, a+1]}`. -/
def westClosedEdge (a : ℝ) : Set (ℝ × ℝ) :=
  {x | x.1 = a ∧ x.2 ∈ Set.Icc a (a + 1)}

/-- Lower-left right triangle `{x | a ≤ x.1 ∧ a ≤ x.2 ∧ (x.1 - a) + (x.2 - a) ≤ 1}`. -/
def lowerLeftTriangle (a : ℝ) : Set (ℝ × ℝ) :=
  {x | a ≤ x.1 ∧ a ≤ x.2 ∧ (x.1 - a) + (x.2 - a) ≤ 1}

/-- Diagonal involution across the center `(a + 1/2, a + 1/2)` of `closedSquare a`. -/
def reflectDiag (a : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (2 * a + 1 - x.1, 2 * a + 1 - x.2)

/-- Zero-utility contact set `Z = {x ∈ [a, a+1]^2 | u x = 0}`. -/
def zeroSet (a : ℝ) (u : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {x ∈ closedSquare a | u x = 0}

/-- Coordinate-swap invariance `(x₁, x₂) ∈ S → (x₂, x₁) ∈ S`. -/
def CoordinateSwapInvariant (S : Set (ℝ × ℝ)) : Prop :=
  ∀ x : ℝ × ℝ, x ∈ S → (x.2, x.1) ∈ S

/-- Coordinatewise monotonicity `x₁ ≤ y₁ → x₂ ≤ y₂ → u x ≤ u y` on `S`. -/
def CoordinatewiseMonoOn (S : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x.1 ≤ y.1 → x.2 ≤ y.2 → u x ≤ u y

/-- West-edge zero-set height `c = sup {s ∈ [0, 1] | (a, a + s) ∈ Z}`. -/
noncomputable def westIntercept (a : ℝ) (Z : Set (ℝ × ℝ)) : ℝ :=
  sSup {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧ (a, a + s) ∈ Z}

/-- Explicit external contradiction-branch package triggered when `volume oneEndedBunchingRegion = 0`.
Models MRZ Theorem 1.1 + Local C^{1,1} (Lemma 6.4.2 global Lipschitz gradient extension `F`),
NoPaidTwoEndedChord (threshold theorem), and Lemmas 6.4.3-6.4.4 boundary pushforward off `Z`. -/
structure Ch64NoOneEndedContradictionBranch (a : ℝ) (u : ℝ × ℝ → ℝ) where
  F : ℝ × ℝ → ℝ × ℝ
  hContF : ContinuousOn F (closedSquare a)
  hMeasF : Measurable F
  hSubgrad : ∀ x ∈ closedSquare a, IsSupportingSubgradOn (closedSquare a) u x (F x)
  hZeroOnInterior : ∀ x ∈ interior (zeroSet a u), F x = (0, 0)
  hNoTwoEdge : NoPaidTwoEdgeOverlap a F
  boundaryOffZMeasure : Measure (ℝ × ℝ)
  instFiniteBoundary : IsFiniteMeasure boundaryOffZMeasure
  b : ℝ × ℝ → ℝ
  hBoundaryOffZ : ∀ᵐ x ∂boundaryOffZMeasure,
    ∃ e : SquareEdge, x ∈ openEdge a e ∧ x ∉ zeroSet a u ∧ b x = edgeFluxDensity a e F x
  hIntegrableG : Integrable (singleEdgeFluxFactor a F) (Measure.map F boundaryOffZMeasure)
  hBoundaryPushforwardZero : ∀ s, MeasurableSet s →
    ∫ x in F ⁻¹' s, b x ∂boundaryOffZMeasure = 0
  hWestPushforwardAC :
    Measure.AbsolutelyContinuous
      (Measure.map (fun s : ℝ => (a, a + s)) (volume.restrict (Set.Ioo (westIntercept a (zeroSet a u)) 1)))
      boundaryOffZMeasure

/-- Explicit external-theorem bundle for Chapter 6.4 (no hidden axioms):
records model convexity/symmetry/monotonicity, MRZ Corollary A.7 dichotomy,
MRZ Prop 2.4 + Cor A.8 area bound `|Z| ≤ 1/3`, and the contradiction branch. -/
structure Ch64ExternalHypotheses (a : ℝ) where
  u : ℝ × ℝ → ℝ
  hNonneg : ∀ x ∈ closedSquare a, 0 ≤ u x
  hMono : CoordinatewiseMonoOn (closedSquare a) u
  hConvZ : Convex ℝ (zeroSet a u)
  hClosedZ : IsClosed (zeroSet a u)
  hSymmZ : CoordinateSwapInvariant (zeroSet a u)
  hMRZ_CorA7_Dichotomy :
    0 < volume (interior (zeroSet a u)) ∨
    (zeroSet a u ⊆ squareBoundary a ∧ ∃ e : SquareEdge, (zeroSet a u ∩ openEdge a e).Nonempty)
  hMRZ_Prop24_CorA8_ZeroAreaBound :
    0 < volume (interior (zeroSet a u)) → volume (zeroSet a u) ≤ ENNReal.ofReal (1 / 3)
  hNoOneEndedBranch :
    volume (oneEndedBunchingRegion a u) = 0 → Ch64NoOneEndedContradictionBranch a u

end F06FormalEconLab.Ch6_4
