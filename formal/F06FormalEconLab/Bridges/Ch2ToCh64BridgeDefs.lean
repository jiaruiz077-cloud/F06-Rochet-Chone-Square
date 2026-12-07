import F06FormalEconLab.Ch2.ThresholdDefs
import F06FormalEconLab.Ch2.RochetChoneVariational
import F06FormalEconLab.Ch2.VariationalGrounding
import F06FormalEconLab.Ch6_4.OpenEdgeDefs
import F06FormalEconLab.Ch6_4.Ch64MainDefs
import F06FormalEconLab.Ch6_4.Ch64Main
import Mathlib.Analysis.Convex.Segment

namespace F06FormalEconLab.Bridges
open MeasureTheory
open F06FormalEconLab.Ch6_4

/-- Shifted Ch. 2 utility on `[a, a+1]^2`: `u_a(x₁, x₂) = v_a(x₁ - a, x₂ - a)`. -/
def shiftedUtility (v : ℝ → ℝ × ℝ → ℝ) (a : ℝ) (x : ℝ × ℝ) : ℝ :=
  v a (x.1 - a, x.2 - a)

/-- Coordinate translation `x ↦ (x₁ - a, x₂ - a)` sends `closedSquare a` into `Ch2.unitClosedSquare`. -/
lemma sub_mem_unitClosedSquare {a : ℝ} {x : ℝ × ℝ} (hx : x ∈ closedSquare a) :
    (x.1 - a, x.2 - a) ∈ F06FormalEconLab.Ch2.unitClosedSquare := by
  rcases hx with ⟨⟨hx0, hx1⟩, hy0, hy1⟩
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Reverse coordinate translation `y ↦ (a + y₁, a + y₂)` sends `Ch2.unitClosedSquare` into `closedSquare a`. -/
lemma add_mem_closedSquare {a : ℝ} {y : ℝ × ℝ} (hy : y ∈ F06FormalEconLab.Ch2.unitClosedSquare) :
    (a + y.1, a + y.2) ∈ closedSquare a := by
  rcases hy with ⟨⟨hy0, hy1⟩, hy20, hy21⟩
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Reduced contradiction-branch input package for `Ch2 → Ch6_4`: omits `hNoTwoEdge` because
`NoPaidTwoEdgeOverlap a F` is derived inside Lean from `¬ Ch2.HasPaidTwoEndedChord (M.v a)`. -/
structure Ch64BridgeBranchInputs
    (M : F06FormalEconLab.Ch2.Ch2OriginalModel) (a : ℝ) where
  F : ℝ × ℝ → ℝ × ℝ
  hContF : ContinuousOn F (closedSquare a)
  hMeasF : Measurable F
  hSubgrad : ∀ x ∈ closedSquare a,
    IsSupportingSubgradOn (closedSquare a) (shiftedUtility M.v a) x (F x)
  hZeroOnInterior :
    ∀ x ∈ interior (zeroSet a (shiftedUtility M.v a)), F x = (0, 0)
  boundaryOffZMeasure : Measure (ℝ × ℝ)
  instFiniteBoundary : IsFiniteMeasure boundaryOffZMeasure
  b : ℝ × ℝ → ℝ
  hBoundaryOffZ : ∀ᵐ x ∂boundaryOffZMeasure,
    ∃ e : SquareEdge, x ∈ openEdge a e ∧
      x ∉ zeroSet a (shiftedUtility M.v a) ∧
      b x = edgeFluxDensity a e F x
  hIntegrableG :
    Integrable (singleEdgeFluxFactor a F) (Measure.map F boundaryOffZMeasure)
  hBoundaryPushforwardZero :
    ∀ s : Set (ℝ × ℝ), MeasurableSet s →
      ∫ x in F ⁻¹' s, b x ∂boundaryOffZMeasure = 0
  hWestPushforwardAC :
    Measure.map (fun s : ℝ => (a, a + s))
        (volume.restrict (Set.Ioo (westIntercept a (zeroSet a (shiftedUtility M.v a))) 1)) ≪
      boundaryOffZMeasure

/-- Minimal `Ch2 → Ch6_4` bridge hypothesis bundle grounded on `M : Ch2OriginalModel`:
eliminates 8 fields (`u`, `hNonneg`, `hMono`, `hConvZ`, `hClosedZ`, `hSymmZ`,
`hMRZ_CorA7_Dichotomy`, and `hNoTwoEdge`), leaving only `hMRZ_Prop24_CorA8_ZeroAreaBound`
and the reduced contradiction branch `hNoOneEndedBranch`. -/
structure Ch64BridgeInputs
    (M : F06FormalEconLab.Ch2.Ch2OriginalModel) (a : ℝ) (ha : 0 < a) where
  hMRZ_Prop24_CorA8_ZeroAreaBound :
    0 < volume (interior (zeroSet a (shiftedUtility M.v a))) →
      volume (zeroSet a (shiftedUtility M.v a)) ≤ ENNReal.ofReal (1 / 3)
  hNoOneEndedBranch :
    volume (oneEndedBunchingRegion a (shiftedUtility M.v a)) = 0 →
      Ch64BridgeBranchInputs M a

end F06FormalEconLab.Bridges
