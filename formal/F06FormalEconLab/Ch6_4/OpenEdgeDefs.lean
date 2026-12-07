import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace F06FormalEconLab.Ch6_4

/-- Closed translated square `[a, a+1] × [a, a+1]`. -/
def closedSquare (a : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc a (a + 1) ×ˢ Set.Icc a (a + 1)

/-- The four boundary edges of the translated square. -/
inductive SquareEdge where
  | west | south | east | north
  deriving DecidableEq

/-- Open relative interior of each boundary edge of `[a, a+1]^2`. -/
def openEdge (a : ℝ) : SquareEdge → Set (ℝ × ℝ)
  | .west  => {x | x.1 = a ∧ x.2 ∈ Set.Ioo a (a + 1)}
  | .south => {x | x.2 = a ∧ x.1 ∈ Set.Ioo a (a + 1)}
  | .east  => {x | x.1 = a + 1 ∧ x.2 ∈ Set.Ioo a (a + 1)}
  | .north => {x | x.2 = a + 1 ∧ x.1 ∈ Set.Ioo a (a + 1)}

/-- Boundary flux density `(F(x) - x) · n(e)` on each fixed edge of `[a, a+1]^2`. -/
def edgeFluxDensity (a : ℝ) (e : SquareEdge) (F : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ :=
  match e with
  | .west  => a - (F x).1
  | .south => a - (F x).2
  | .east  => (F x).1 - (a + 1)
  | .north => (F x).2 - (a + 1)

/-- Nonzero (paid) fiber labels attained on an open edge. -/
def paidEdgeImage (a : ℝ) (F : ℝ × ℝ → ℝ × ℝ) (e : SquareEdge) : Set (ℝ × ℝ) :=
  (F '' openEdge a e) ∩ {p : ℝ × ℝ | p ≠ (0, 0)}

/-- No paid contact fiber (`p ≠ 0`) meets two distinct open boundary edges. -/
def NoPaidTwoEdgeOverlap (a : ℝ) (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ e₁ e₂ : SquareEdge, e₁ ≠ e₂ → Disjoint (paidEdgeImage a F e₁) (paidEdgeImage a F e₂)

/-- Explicit piecewise-Borel edge-flux factor `g(p)` on product labels `p ∈ ℝ × ℝ`. -/
noncomputable def singleEdgeFluxFactor (a : ℝ) (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact
    if p ∈ paidEdgeImage a F .west then a - p.1
    else if p ∈ paidEdgeImage a F .south then a - p.2
    else if p ∈ paidEdgeImage a F .east then p.1 - (a + 1)
    else if p ∈ paidEdgeImage a F .north then p.2 - (a + 1)
    else 0

end F06FormalEconLab.Ch6_4
