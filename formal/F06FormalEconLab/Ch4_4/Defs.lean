import Mathlib.Analysis.Convex.Function
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace F06FormalEconLab.Ch4_4

/-- Closed unit quadrant `[0, 1] × [0, 1]`. -/
def quadrant : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Open unit quadrant `(0, 1) × (0, 1)`. -/
def openQuadrant : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1

/-- Open reflected square `(-1, 1) × (-1, 1)`. -/
def reflectedSquare : Set (ℝ × ℝ) :=
  Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1

/-- Coordinatewise absolute-value reflection. -/
def absReflect (x : ℝ × ℝ) : ℝ × ℝ :=
  (|x.1|, |x.2|)

/-- Coordinatewise even reflection of `U` onto `ℝ × ℝ`. -/
def evenReflect (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  U (absReflect x)

/-- Four coordinate sign reflections `{-1, 1}^2`. -/
inductive SignPair where
  | pp | pm | mp | mm
  deriving DecidableEq

/-- Coordinate sign-reflection action on `ℝ × ℝ`. -/
def signAction (ε : SignPair) (x : ℝ × ℝ) : ℝ × ℝ :=
  match ε with
  | .pp => (x.1, x.2)
  | .pm => (x.1, -x.2)
  | .mp => (-x.1, x.2)
  | .mm => (-x.1, -x.2)

/-- Quadrant pullback `V_ε(t) = V(R_ε t)`. -/
def pullback (V : ℝ × ℝ → ℝ) (ε : SignPair) (t : ℝ × ℝ) : ℝ :=
  V (signAction ε t)

end F06FormalEconLab.Ch4_4
