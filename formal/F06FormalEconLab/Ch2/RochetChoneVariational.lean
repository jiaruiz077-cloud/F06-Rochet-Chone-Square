import F06FormalEconLab.Ch2.MRZCoreDefs
import F06FormalEconLab.Ch2.MRZCoreClosure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace F06FormalEconLab.Ch2
open MeasureTheory

/-- Global Lipschitz regularity on `[0, 1]²` (MRZ Lemma A.1 & finite-energy Lipschitz test class). -/
def IsLipschitzOnSquare (φ : ℝ × ℝ → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ unitClosedSquare, ∀ y ∈ unitClosedSquare,
    |φ x - φ y| ≤ L * (|x.1 - y.1| + |x.2 - y.2|)

/-- Concrete 2D gradient vector `(∂₁v(y), ∂₂v(y))` via Fréchet derivative along coordinate unit vectors. -/
noncomputable def grad2D (v : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ v y (1, 0), fderiv ℝ v y (0, 1))

/-- Squared Euclidean distance `‖p - q‖²` in `ℝ × ℝ`. -/
def sqDist2D (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Original 2D Rochet–Choné energy integrand `(1/2)|∇v(y) - (a e + y)|² + v(y)`. -/
noncomputable def rcIntegrand (a : ℝ) (v : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  (1 / 2) * sqDist2D (grad2D v y) (a + y.1, a + y.2) + v y

/-- Rochet–Choné integral energy over a Borel subset `D ⊆ Q`. -/
noncomputable def rcEnergyOn (D : Set (ℝ × ℝ)) (a : ℝ) (v : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y in D, rcIntegrand a v y ∂volume

/-- Full 2D Rochet–Choné objective `J_a(v) = ∫_Q {(1/2)|∇v - a e - y|² + v} dy`. -/
noncomputable def rochetChoneJ (a : ℝ) (v : ℝ × ℝ → ℝ) : ℝ :=
  rcEnergyOn unitOpenSquare a v

/-- Integrand `(∇u(y) - (a e + y)) ⋅ ∇φ(y) + φ(y)` of the 2D first variation on `D`. -/
noncomputable def rcFirstVarIntegrand (a : ℝ) (u φ : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  ((grad2D u y).1 - (a + y.1)) * (grad2D φ y).1 +
  ((grad2D u y).2 - (a + y.2)) * (grad2D φ y).2 +
  φ y

/-- Concrete 2D first variation functional on `D`. -/
noncomputable def rcFirstVarOn (D : Set (ℝ × ℝ)) (a : ℝ) (u φ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y in D, rcFirstVarIntegrand a u φ y ∂volume

/-- Integrated squared gradient difference `∫_D |∇φ - ∇u|² dy`. -/
noncomputable def dirichletDiffOn (D : Set (ℝ × ℝ)) (u φ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ y in D, sqDist2D (grad2D φ y) (grad2D u y) ∂volume

/-- Open inner southwest triangle `T_S = {(y₁, y₂) ∈ (0, 1)² | y₁ + y₂ < S}`. -/
def swOpenTriangle (S : ℝ) : Set (ℝ × ℝ) :=
  {y ∈ unitOpenSquare | coordSum y < S}

/-- Open exterior region `E_S = {(y₁, y₂) ∈ (0, 1)² | S < y₁ + y₂}`. -/
def swOpenExterior (S : ℝ) : Set (ℝ × ℝ) :=
  {y ∈ unitOpenSquare | S < coordSum y}

/-- Outward normal residual flux `k = (p e - a e - y) ⋅ (e / √2) = (2p - 2a - S)/√2` on `C_S`. -/
noncomputable def rcCutFlux (a S p : ℝ) : ℝ :=
  (2 * p - 2 * a - S) / Real.sqrt 2

/-- Chord line integral `∫_{C_S} φ dℋ¹ = √2 ∫_0^S φ(x, S - x) dx` for `S ∈ (0, 1)`. -/
noncomputable def chordIntegral (S : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt 2 * (∫ x in (0 : ℝ)..S, φ (x, S - x))

/-- Cut first variation `L_D(φ) = ∫_D [(∇u - ae - y)⋅∇φ + φ] dy - sign * k * ∫_{C_S} φ dℋ¹`. -/
noncomputable def rcCutFirstVar (D : Set (ℝ × ℝ)) (a S k sign : ℝ) (u φ : ℝ × ℝ → ℝ) : ℝ :=
  rcFirstVarOn D a u φ - sign * k * chordIntegral S φ

/-- Cut variational functional `J_D(v) = ∫_D rcIntegrand a v dy - k * ∫_{C_S} v dℋ¹`. -/
noncomputable def rcCutEnergy (D : Set (ℝ × ℝ)) (a S k : ℝ) (v : ℝ × ℝ → ℝ) : ℝ :=
  rcEnergyOn D a v - k * chordIntegral S v

/-- West-edge corner perturbation `P_ε(y) = h + p(y₁ + y₂) + (3/2)(ε - y₁)_+²` for `p ≤ a`. -/
noncomputable def westPerturb (h p ε : ℝ) (y : ℝ × ℝ) : ℝ :=
  h + p * (y.1 + y.2) + (3 / 2) * (max (ε - y.1) 0) ^ 2

/-- Open corner triangle cut off by a NW `(0, 1)`, SE `(1, 0)`, or NE `(1, 1)` chord `[b₁, b₂]`. -/
noncomputable def cornerOpenTriangle (c b₁ b₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  if c = (0, 1) then
    {y ∈ unitOpenSquare | (b₂.2 - b₁.2) * (y.1 - b₁.1) < (b₂.1 - b₁.1) * (y.2 - b₁.2)}
  else if c = (1, 0) then
    {y ∈ unitOpenSquare | (b₂.1 - b₁.1) * (y.2 - b₁.2) < (b₂.2 - b₁.2) * (y.1 - b₁.1)}
  else
    {y ∈ unitOpenSquare | 0 < (1 - b₂.2) * (y.1 - b₁.1) + (1 - b₁.1) * (y.2 - b₁.2)}

/-- Concrete geometric corner-chord normal-flux functional `k_D * ∫_{[b₁,b₂]} φ dℋ¹`:
since `k_D = H_c / 2` (half the altitude of corner `c` to `[b₁, b₂]`) and `|C| * H_c / 2 = |D_c|`
(triangle area `|(b₂.1 - b₁.1)*(c.2 - b₁.2) - (b₂.2 - b₁.2)*(c.1 - b₁.1)| / 2`), the chord length cancels
to `|D_c| * ∫_0^1 φ((1-t) b₁ + t b₂) dt`. -/
noncomputable def cornerChordFlux (c b₁ b₂ : ℝ × ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  (|(b₂.1 - b₁.1) * (c.2 - b₁.2) - (b₂.2 - b₁.2) * (c.1 - b₁.1)| / 2) *
    (∫ t in (0 : ℝ)..1, φ ((1 - t) • b₁ + t • b₂))

/-- Standard Bochner `IntegrableOn` bundle on `D ⊆ Q` for all energy, first-variation, and Bregman terms. -/
def RCIntegrablePair (D : Set (ℝ × ℝ)) (a : ℝ) (u φ : ℝ × ℝ → ℝ) : Prop :=
  IntegrableOn (rcIntegrand a u) D volume ∧
  IntegrableOn (rcIntegrand a φ) D volume ∧
  IntegrableOn (rcFirstVarIntegrand a u φ) D volume ∧
  IntegrableOn (rcFirstVarIntegrand a u u) D volume ∧
  IntegrableOn (rcFirstVarIntegrand a φ φ) D volume ∧
  IntegrableOn (rcFirstVarIntegrand a φ u) D volume ∧
  IntegrableOn (fun y => sqDist2D (grad2D φ y) (grad2D u y)) D volume

/-- Original 2D Rochet–Choné variational model: binds `J := rochetChoneJ` directly on the
globally Lipschitz convex test class (`IsLipschitzOnSquare`) and separates:
(A) original minimizer feasibility & uniqueness (`hLip` from MRZ Lemma A.1),
(B) generic 2D Lipschitz/Sobolev/Gauss–Green/Rademacher analysis tools (no F06 conclusions),
(C) published MRZ external structure/disintegration theorems (arXiv:2412.15505v4).
Eliminates `J`, `hCutMassBalance`, `hDiagSecondDerivBound`, and all 5 variational-split fields. -/
structure Ch2OriginalModel where
  -- (A) Original 2D variational problem & unique minimizer of `rochetChoneJ`
  v : ℝ → ℝ × ℝ → ℝ
  hNonneg : ∀ a : ℝ, 0 < a → ∀ y ∈ unitClosedSquare, 0 ≤ v a y
  hConv : ∀ a : ℝ, 0 < a → ConvexOn ℝ unitClosedSquare (v a)
  hSymm : ∀ a : ℝ, 0 < a → ∀ y ∈ unitClosedSquare, v a (y.2, y.1) = v a y
  hMono : ∀ a : ℝ, 0 < a → ∀ y y' : ℝ × ℝ, y ∈ unitClosedSquare → y' ∈ unitClosedSquare →
    y.1 ≤ y'.1 → y.2 ≤ y'.2 → v a y ≤ v a y'
  hCont : ∀ a : ℝ, 0 < a → ContinuousOn (v a) unitClosedSquare
  hLip : ∀ a : ℝ, 0 < a → IsLipschitzOnSquare (v a)
  hRCMinimizer : ∀ a : ℝ, 0 < a → ∀ φ : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare → IsLipschitzOnSquare φ →
    (∀ y ∈ unitClosedSquare, 0 ≤ φ y) → rochetChoneJ a (v a) ≤ rochetChoneJ a φ
  hRCMinimizerUnique : ∀ b : ℝ, 0 ≤ b → ∀ w : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare w → ContinuousOn w unitClosedSquare → IsLipschitzOnSquare w →
    (∀ y ∈ unitClosedSquare, 0 ≤ w y) →
    (∀ φ : ℝ × ℝ → ℝ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
      IsLipschitzOnSquare φ → (∀ y ∈ unitClosedSquare, 0 ≤ φ y) → rochetChoneJ b w ≤ rochetChoneJ b φ) →
    ∀ y ∈ unitClosedSquare, v b y = w y
  -- (B) Generic Lipschitz / Sobolev / Gauss–Green / Rademacher analysis infrastructure
  hRademacher : ∀ φ : ℝ × ℝ → ℝ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
    IsLipschitzOnSquare φ → ∀ᵐ y ∂(volume.restrict unitOpenSquare), DifferentiableAt ℝ φ y
  hRCIntegrable : ∀ D : Set (ℝ × ℝ), D ⊆ unitOpenSquare → MeasurableSet D →
    ∀ a : ℝ, 0 ≤ a → ∀ u φ : ℝ × ℝ → ℝ,
    ConvexOn ℝ unitClosedSquare u → ContinuousOn u unitClosedSquare → IsLipschitzOnSquare u →
    ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare → IsLipschitzOnSquare φ →
    RCIntegrablePair D a u φ
  hZeroGradRigidity : ∀ D : Set (ℝ × ℝ), IsOpen D → IsPreconnected D → D ⊆ unitOpenSquare →
    ∀ u φ : ℝ × ℝ → ℝ, IsLipschitzOnSquare u → IsLipschitzOnSquare φ →
    dirichletDiffOn D u φ = 0 → ∃ c₀ : ℝ, ∀ y ∈ closure D, φ y = u y + c₀
  hIBP_MaxPerturb : ∀ (a : ℝ) (P : ℝ × ℝ → ℝ) (g₁ g₂ : ℝ × ℝ → ℝ), 0 < a →
    ConvexOn ℝ unitClosedSquare P → ContinuousOn P unitClosedSquare → IsLipschitzOnSquare P →
    ContinuousOn g₁ unitClosedSquare → ContinuousOn g₂ unitClosedSquare →
    (∀ y ∈ unitOpenSquare, v a y < P y →
      HasFDerivAt P (g₁ y • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂ y • ContinuousLinearMap.snd ℝ ℝ ℝ) y ∧
      ∃ d₁ d₂ : ℝ, HasDerivAt (fun t => g₁ (t, y.2)) d₁ y.1 ∧
        HasDerivAt (fun t => g₂ (y.1, t)) d₂ y.2 ∧ d₁ + d₂ = 3) →
    let v_max := fun y => max (v a y) (P y)
    rcFirstVarOn unitOpenSquare a v_max v_max - rcFirstVarOn unitOpenSquare a v_max (v a) =
      (∫ y₂ in (0 : ℝ)..1, (g₁ (1, y₂) - (a + 1)) * max (P (1, y₂) - v a (1, y₂)) 0) +
      (∫ y₂ in (0 : ℝ)..1, (a - g₁ (0, y₂)) * max (P (0, y₂) - v a (0, y₂)) 0) +
      (∫ y₁ in (0 : ℝ)..1, (g₂ (y₁, 1) - (a + 1)) * max (P (y₁, 1) - v a (y₁, 1)) 0) +
      (∫ y₁ in (0 : ℝ)..1, (a - g₂ (y₁, 0)) * max (P (y₁, 0) - v a (y₁, 0)) 0)
  hIBP_InnerProfile : ∀ (b S : ℝ) (φ : ℝ × ℝ → ℝ),
    0 ≤ b → exclCutoff b ≤ S → S ≤ Real.sqrt (2 / 3) →
    ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare → IsLipschitzOnSquare φ →
    rcCutFirstVar (swOpenTriangle S) b S (rcCutFlux b S (innerProfileDeriv b S)) 1
      (fun y => innerProfile b (coordSum y)) φ = innerFirstVariation b S φ
  hIBP_CornerQuadratic : ∀ (a : ℝ) (c b₁ b₂ : ℝ × ℝ),
    0 < a → IsCornerCutoffChord (v a) c b₁ b₂ →
    rcFirstVarOn (cornerOpenTriangle c b₁ b₂) a (cornerQuadratic a c) (cornerQuadratic a c) -
      rcFirstVarOn (cornerOpenTriangle c b₁ b₂) a (cornerQuadratic a c) (v a) -
      (cornerChordFlux c b₁ b₂ (cornerQuadratic a c) - cornerChordFlux c b₁ b₂ (v a)) = 0
  -- (C) Published MRZ External Theorems (arXiv:2412.15505v4)
  hZeroDiagNbhd : ∀ a : ℝ, 0 < a → ∃ d ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) d, v a (t, t) = 0
  hNoPaid2DFace : ∀ a : ℝ, 0 < a → ∀ (c₀ : ℝ) (p : ℝ × ℝ), p ≠ (0, 0) →
    IsSupportingAffine (v a) c₀ p → interior (affineContactSet (v a) c₀ p) = ∅
  hDiagDiff : ∀ a : ℝ, 0 < a → ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (v a) (t, t)
  hMRZ_Eq1_SWCut : ∀ a S : ℝ, 0 < a → HasPaidSWChordAt (v a) S →
    ∀ h p : ℝ, 0 < p → IsSupportingAffine (v a) h (p, p) →
      affineContactSet (v a) h (p, p) = swChord S →
      let k := rcCutFlux a S p
      rcCutFirstVar (swOpenTriangle S) a S k 1 (v a) (fun _ => 1) = 1 ∧
      0 ≤ rcCutFirstVar (swOpenTriangle S) a S k 1 (v a) (fun y => innerProfile a (coordSum y)) ∧
      rcCutFirstVar (swOpenTriangle S) a S k 1 (v a) (v a) = 0 ∧
      (∀ φ : ℝ × ℝ → ℝ, ConvexOn ℝ unitClosedSquare φ → ContinuousOn φ unitClosedSquare →
        IsLipschitzOnSquare φ → 0 ≤ rcCutFirstVar (swOpenExterior S) a S k (-1) (v a) φ) ∧
      rcCutFirstVar (swOpenExterior S) a S k (-1) (v a) (v a) = 0 ∧
      (∀ c₀ c₁ : ℝ, rcCutFirstVar (swOpenExterior S) a S k (-1) (v a) (fun y => c₀ + c₁ * (y.1 + y.2)) = 0)
  hMRZ_Eq1_CornerCut : ∀ (a : ℝ) (c b₁ b₂ : ℝ × ℝ),
    0 < a → IsCornerCutoffChord (v a) c b₁ b₂ →
    0 ≤ rcFirstVarOn (cornerOpenTriangle c b₁ b₂) a (v a) (cornerQuadratic a c) -
      cornerChordFlux c b₁ b₂ (cornerQuadratic a c) ∧
    rcFirstVarOn (cornerOpenTriangle c b₁ b₂) a (v a) (v a) -
      cornerChordFlux c b₁ b₂ (v a) = 0
  hMRZ_DiagLeafStructure : ∀ a : ℝ, 0 < a →
    ContinuousOn (fun t : ℝ => fderiv ℝ (v a) (t, t) (1, 1)) (Set.Ioo 0 1) ∧
    ∃ E : Set ℝ, E.Finite ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ E,
      (v a (t, t) = 0 ∧ HasDerivAt (fun s => fderiv ℝ (v a) (s, s) (1, 1)) 0 t) ∨
      (∃ α β : ℝ, 2 * α = 3 ∧ 0 ≤ α ^ 2 - β ^ 2 ∧
        HasDerivAt (fun s => fderiv ℝ (v a) (s, s) (1, 1)) (2 * (α + β)) t) ∨
      (∃ (c₀ : ℝ) (p : ℝ × ℝ), p ≠ (0, 0) ∧ IsSupportingAffine (v a) c₀ p ∧
        (t, t) ∈ affineContactSet (v a) c₀ p ∧ 0 < v a (t, t) ∧
        (∃ x₀ d : ℝ × ℝ, d ≠ (0, 0) ∧ ∀ y ∈ affineContactSet (v a) c₀ p, ∃ r : ℝ, y = x₀ + r • d) ∧
        (∃ b ∈ affineContactSet (v a) c₀ p ∩ unitBoundary, b ≠ (t, t)) ∧
        ((∀ b ∈ affineContactSet (v a) c₀ p ∩ unitBoundary, b.1 = b.2) →
          HasDerivAt (fun s => fderiv ℝ (v a) (s, s) (1, 1)) 0 t))

end F06FormalEconLab.Ch2
